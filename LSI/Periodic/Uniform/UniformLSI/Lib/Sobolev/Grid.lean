module

public import Mathlib
public import UniformLSI.Lib.Poincare.Plumbing
public import UniformLSI.Lib.Poincare.TorusFourier
public import UniformLSI.Lib.LSI.Entropy
public import UniformLSI.Lib.Sobolev.Slice

/-!
# Sobolev inequality on the torus via the grid-lines lemma

Combines `sq_le_slice` with Mathlib's grid-lines (Loomis-Whitney) lemma
`MeasureTheory.lintegral_prod_lintegral_pow_le` on `Measure.pi (fun _ : ι => haarAddCircle)`.
For `φ = u² + ∑_c 2|u||v c|` and `m = #ι ≥ 2`:
`∫ |u|^(2m/(m-1)) ≤ (∫ φ)^(m/(m-1))`.  Namespace `UniformLSI.Lib.Sobolev`.
-/

@[expose] public section

open MeasureTheory Function
open scoped ENNReal

namespace UniformLSI.Lib.Sobolev

open UniformLSI.Lib.Poincare UniformLSI.Lib.LSI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The integrand `φ = u² + ∑_c 2|u||v c|`. -/
noncomputable def phiFn (u : (ι → UnitAddCircle) → ℝ) (v : ι → (ι → UnitAddCircle) → ℝ)
    (x : ι → UnitAddCircle) : ℝ := u x ^ 2 + ∑ c, 2 * |u x| * |v c x|

omit [DecidableEq ι] in
theorem phiFn_nonneg (u : (ι → UnitAddCircle) → ℝ) (v : ι → (ι → UnitAddCircle) → ℝ) (x) :
    0 ≤ phiFn u v x :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun c _ => by positivity)

omit [DecidableEq ι] in
theorem measurable_phiFn {u : (ι → UnitAddCircle) → ℝ} {v : ι → (ι → UnitAddCircle) → ℝ}
    (hum : Measurable u) (hvm : ∀ c, Measurable (v c)) : Measurable (phiFn u v) := by
  unfold phiFn
  exact (hum.pow_const 2).add (Finset.measurable_sum _ fun c _ =>
    (measurable_const.mul hum.abs).mul (hvm c).abs)

omit [DecidableEq ι] in
theorem bdd_phiFn {u : (ι → UnitAddCircle) → ℝ} {v : ι → (ι → UnitAddCircle) → ℝ}
    (hub : ∃ B, ∀ x, |u x| ≤ B) (hvb : ∀ c, ∃ B, ∀ x, |v c x| ≤ B) :
    ∃ M, ∀ x, |phiFn u v x| ≤ M := by
  obtain ⟨K, hK⟩ := hub
  choose B hB using hvb
  refine ⟨K ^ 2 + ∑ c, 2 * K * B c, fun x => ?_⟩
  rw [abs_of_nonneg (phiFn_nonneg u v x)]
  unfold phiFn
  refine add_le_add ?_ (Finset.sum_le_sum fun c _ => ?_)
  · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK x) 2
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (hK x) (by norm_num)) (hB c x) (abs_nonneg _)
      (by have := (abs_nonneg (u x)).trans (hK x); positivity)

theorem sq_le_slice_phi (u : (ι → UnitAddCircle) → ℝ) (v : ι → (ι → UnitAddCircle) → ℝ)
    (hum : Measurable u) (hvm : ∀ c, Measurable (v c))
    (hub : ∃ B, ∀ x, |u x| ≤ B) (hvb : ∀ c, ∃ B, ∀ x, |v c x| ≤ B)
    (hd : ∀ c x t, HasDerivAt (fun τ : ℝ => u (x + shift c τ)) (v c (x + shift c t)) t)
    (c : ι) (x : ι → UnitAddCircle) :
    u x ^ 2 ≤ ∫ t, phiFn u v (update x c t)
      ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  refine (sq_le_slice u v hum hvm hub hvb hd c x).trans ?_
  obtain ⟨M, hM⟩ := bdd_phiFn hub hvb
  obtain ⟨K, hK⟩ := hub
  have hum' : Measurable fun t => u (update x c t) := hum.comp (measurable_update x)
  have hvm' : Measurable fun t => v c (update x c t) := (hvm c).comp (measurable_update x)
  have hphim : Measurable fun t => phiFn u v (update x c t) :=
    (measurable_phiFn hum hvm).comp (measurable_update x)
  refine integral_mono ?_ (integrable_of_bdd_meas hphim (C := M) fun t => hM _) fun t => ?_
  · obtain ⟨Bc, hBc⟩ := hvb c
    refine integrable_of_bdd_meas ((hum'.pow_const 2).add ((measurable_const.mul hum'.abs).mul
      hvm'.abs)) (C := K ^ 2 + 2 * K * Bc) fun t => ?_
    have h0 : 0 ≤ u (update x c t) ^ 2 + 2 * |u (update x c t)| * |v c (update x c t)| := by
      positivity
    rw [abs_of_nonneg h0]
    refine add_le_add ?_ (mul_le_mul (mul_le_mul_of_nonneg_left (hK _) (by norm_num)) (hBc _)
      (abs_nonneg _) (by have := (abs_nonneg (u x)).trans (hK x); positivity))
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK _) 2
  · show u (update x c t) ^ 2 + 2 * |u (update x c t)| * |v c (update x c t)| ≤
      u (update x c t) ^ 2 + ∑ c', 2 * |u (update x c t)| * |v c' (update x c t)|
    refine add_le_add_right ?_ _
    exact Finset.single_le_sum (f := fun c' => 2 * |u (update x c t)| * |v c' (update x c t)|)
      (fun c' _ => by positivity) (Finset.mem_univ c)

theorem integral_rpow_le_grid (hm : 2 ≤ Fintype.card ι)
    (u : (ι → UnitAddCircle) → ℝ) (v : ι → (ι → UnitAddCircle) → ℝ)
    (hum : Measurable u) (hvm : ∀ c, Measurable (v c))
    (hub : ∃ B, ∀ x, |u x| ≤ B) (hvb : ∀ c, ∃ B, ∀ x, |v c x| ≤ B)
    (hd : ∀ c x t, HasDerivAt (fun τ : ℝ => u (x + shift c τ)) (v c (x + shift c t)) t) :
    ∫ x, |u x| ^ (2 * Real.conjExponent (Fintype.card ι : ℝ)) ∂torusMeasure ι ≤
      (∫ x, phiFn u v x ∂torusMeasure ι) ^ Real.conjExponent (Fintype.card ι : ℝ) := by
  have hm1 : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hm
  have hp : Real.HolderConjugate (Fintype.card ι : ℝ) (Real.conjExponent (Fintype.card ι : ℝ)) :=
    Real.HolderConjugate.conjExponent hm1
  have hpnn : 0 ≤ Real.conjExponent (Fintype.card ι : ℝ) := hp.symm.nonneg
  set pH := Real.conjExponent (Fintype.card ι : ℝ) with hpH
  set ν : Measure UnitAddCircle := AddCircle.haarAddCircle with hν
  obtain ⟨K, hK⟩ := hub
  obtain ⟨M, hM⟩ := bdd_phiFn ⟨K, hK⟩ hvb
  have hφm := measurable_phiFn hum hvm
  have hFm : Measurable fun x => ENNReal.ofReal (phiFn u v x) := ENNReal.measurable_ofReal.comp hφm
  -- slice bound in `ℝ≥0∞`
  have hslice_E : ∀ x c, ENNReal.ofReal (u x ^ 2) ≤
      ∫⁻ t, ENNReal.ofReal (phiFn u v (update x c t)) ∂ν := by
    intro x c
    have h1 := ENNReal.ofReal_le_ofReal (sq_le_slice_phi u v hum hvm ⟨K, hK⟩ hvb hd c x)
    have hint : Integrable (fun t => phiFn u v (update x c t)) ν :=
      integrable_of_bdd_meas ((measurable_phiFn hum hvm).comp (measurable_update x)) (C := M)
        fun t => hM _
    rwa [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun t => phiFn_nonneg u v _)] at h1
  have ha : (0 : ℝ) ≤ 1 / ((Fintype.card ι : ℝ) - 1) := by
    have : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
    positivity
  have hpt : ∀ x, ENNReal.ofReal (u x ^ 2) ^ pH ≤
      ∏ c : ι, (∫⁻ t, ENNReal.ofReal (phiFn u v (update x c t)) ∂ν) ^
        ((1 : ℝ) / ((Fintype.card ι : ℝ) - 1)) := by
    intro x
    calc ENNReal.ofReal (u x ^ 2) ^ pH
        = ∏ _c : ι, ENNReal.ofReal (u x ^ 2) ^ ((1 : ℝ) / ((Fintype.card ι : ℝ) - 1)) := by
          rw [Finset.prod_const, Finset.card_univ, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          congr 1
          have : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
          rw [hpH, Real.conjExponent]
          field_simp
      _ ≤ _ := Finset.prod_le_prod fun c _ => ENNReal.rpow_le_rpow (hslice_E x c) ha
  have hgrid := lintegral_prod_lintegral_pow_le (fun _ : ι => ν) hp hFm
  have hleft : ∫⁻ x, ENNReal.ofReal (u x ^ 2) ^ pH ∂torusMeasure ι =
      ENNReal.ofReal (∫ x, |u x| ^ (2 * pH) ∂torusMeasure ι) := by
    have hint : Integrable (fun x => |u x| ^ (2 * pH)) (torusMeasure ι) := by
      refine integrable_of_bdd_meas ((hum.abs).pow_const _) (C := K ^ (2 * pH)) fun x => ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hK x) (by positivity)
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hpnn, Real.rpow_mul (abs_nonneg _),
      Real.rpow_two, sq_abs]
  have hright : (∫⁻ x, ENNReal.ofReal (phiFn u v x) ∂torusMeasure ι) ^ pH =
      ENNReal.ofReal ((∫ x, phiFn u v x ∂torusMeasure ι) ^ pH) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_bdd_meas hφm (C := M) hM)
      (Filter.Eventually.of_forall fun x => phiFn_nonneg u v x),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => phiFn_nonneg u v x) hpnn]
  have hmain : ENNReal.ofReal (∫ x, |u x| ^ (2 * pH) ∂torusMeasure ι) ≤
      ENNReal.ofReal ((∫ x, phiFn u v x ∂torusMeasure ι) ^ pH) := by
    rw [← hleft, ← hright]
    exact (lintegral_mono hpt).trans hgrid
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
    (integral_nonneg fun x => phiFn_nonneg u v x) _)).1 hmain

end UniformLSI.Lib.Sobolev
