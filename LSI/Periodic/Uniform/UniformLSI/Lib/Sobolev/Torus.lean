module

public import Mathlib
public import UniformLSI.Lib.Poincare.Plumbing
public import UniformLSI.Lib.Poincare.TorusFourier
public import UniformLSI.Lib.LSI.Entropy
public import UniformLSI.Lib.Sobolev.Grid

/-!
# Sobolev inequality on the torus `(ι → 𝕋, torusMeasure ι)`

`sobolev_torus`: for each finite `ι` there are `p > 2` and `C ≥ 0` with
`(∫ |u|^p)^{2/p} ≤ C (∫ u² + ∑_c ∫ (v c)²)` for bounded measurable `u` with bounded measurable
coordinate derivatives `v c` (hypotheses as in `poincare_torus`).
For `#ι ≥ 2`, `p = 2m/(m-1)`, `C = 1 + m`; for `#ι ≤ 1`, `p = 4`, `C = 1 + m`.
Namespace `UniformLSI.Lib.Sobolev`.
-/

@[expose] public section

open MeasureTheory Function

namespace UniformLSI.Lib.Sobolev

open UniformLSI.Lib.Poincare UniformLSI.Lib.LSI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem integral_phi_le (u : (ι → UnitAddCircle) → ℝ) (v : ι → (ι → UnitAddCircle) → ℝ)
    (hum : Measurable u) (hvm : ∀ c, Measurable (v c))
    (hub : ∃ B, ∀ x, |u x| ≤ B) (hvb : ∀ c, ∃ B, ∀ x, |v c x| ≤ B) :
    ∫ x, phiFn u v x ∂torusMeasure ι ≤
      (1 + Fintype.card ι) * (∫ x, u x ^ 2 ∂torusMeasure ι +
        ∑ c, ∫ x, v c x ^ 2 ∂torusMeasure ι) := by
  obtain ⟨M, hM⟩ := bdd_phiFn hub hvb
  obtain ⟨K, hK⟩ := hub
  have hu2 : Integrable (fun x => u x ^ 2) (torusMeasure ι) :=
    integrable_of_bdd_meas (hum.pow_const 2) (C := K ^ 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK x) 2
  have hv2 : ∀ c, Integrable (fun x => v c x ^ 2) (torusMeasure ι) := fun c => by
    obtain ⟨B, hB⟩ := hvb c
    exact integrable_of_bdd_meas ((hvm c).pow_const 2) (C := B ^ 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  have hpt : ∀ x, phiFn u v x ≤ (1 + Fintype.card ι) * u x ^ 2 + ∑ c, v c x ^ 2 := by
    intro x
    unfold phiFn
    have h1 : ∑ c, 2 * |u x| * |v c x| ≤ ∑ c : ι, (u x ^ 2 + v c x ^ 2) :=
      Finset.sum_le_sum fun c _ => by
        nlinarith [sq_nonneg (|u x| - |v c x|), sq_abs (u x), sq_abs (v c x)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    nlinarith
  have hrhs : Integrable (fun x => (1 + (Fintype.card ι : ℝ)) * u x ^ 2 + ∑ c, v c x ^ 2)
      (torusMeasure ι) :=
    (hu2.const_mul _).add (integrable_finsetSum _ fun c _ => hv2 c)
  have h1 := integral_mono (integrable_of_bdd_meas (measurable_phiFn hum hvm) (C := M) hM) hrhs hpt
  rw [integral_add (hu2.const_mul _) (integrable_finsetSum _ fun c _ => hv2 c),
    integral_const_mul, integral_finsetSum _ fun c _ => hv2 c] at h1
  have hnn : 0 ≤ ∑ c, ∫ x, v c x ^ 2 ∂torusMeasure ι :=
    Finset.sum_nonneg fun c _ => integral_nonneg fun x => sq_nonneg _
  have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith

/-- For `#ι ≤ 1`: `u(x)² ≤ ∫ φ` for every `x`. -/
theorem sq_le_integral_phi_of_card_le_one (hm : Fintype.card ι ≤ 1)
    (u : (ι → UnitAddCircle) → ℝ) (v : ι → (ι → UnitAddCircle) → ℝ)
    (hum : Measurable u) (hvm : ∀ c, Measurable (v c))
    (hub : ∃ B, ∀ x, |u x| ≤ B) (hvb : ∀ c, ∃ B, ∀ x, |v c x| ≤ B)
    (hd : ∀ c x t, HasDerivAt (fun τ : ℝ => u (x + shift c τ)) (v c (x + shift c t)) t)
    (x : ι → UnitAddCircle) :
    u x ^ 2 ≤ ∫ y, phiFn u v y ∂torusMeasure ι := by
  rcases Nat.lt_or_ge (Fintype.card ι) 1 with h0 | h1
  · have hem : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by omega)
    have : torusMeasure ι = MeasureTheory.Measure.dirac x :=
      Measure.pi_of_empty (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle)) x
    rw [this, integral_dirac]
    simp [phiFn]
  · have h1' : Fintype.card ι = 1 := le_antisymm hm h1
    obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h1'
    let _ : Unique ι := hU
    have hc := sq_le_slice_phi u v hum hvm hub hvb hd default x
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique ι UnitAddCircle).symm
        (AddCircle.haarAddCircle : Measure UnitAddCircle) (torusMeasure ι) :=
      by
        have := (measurePreserving_funUnique (AddCircle.haarAddCircle : Measure UnitAddCircle) ι).symm
        convert this using 2
    have this' : ∫ t, phiFn u v ((MeasurableEquiv.funUnique ι UnitAddCircle).symm t)
        ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) =
        ∫ y, phiFn u v y ∂torusMeasure ι := hmp.integral_comp' (phiFn u v)
    refine hc.trans (le_of_eq (Eq.trans ?_ this'))
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show phiFn u v (update x default t) =
      phiFn u v ((MeasurableEquiv.funUnique ι UnitAddCircle).symm t)
    congr 1
    funext i
    simp [Subsingleton.elim i default, MeasurableEquiv.funUnique]

theorem sobolev_torus (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ p : ℝ, 2 < p ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : (ι → UnitAddCircle) → ℝ) (v : ι → (ι → UnitAddCircle) → ℝ)
        (_ : Measurable u) (_ : ∀ c, Measurable (v c))
        (_ : ∃ B, ∀ x, |u x| ≤ B) (_ : ∀ c, ∃ B, ∀ x, |v c x| ≤ B)
        (_ : ∀ c x t, HasDerivAt (fun τ : ℝ => u (x + shift c τ)) (v c (x + shift c t)) t),
      (∫ x, |u x| ^ p ∂torusMeasure ι) ^ (2 / p) ≤
        C * (∫ x, u x ^ 2 ∂torusMeasure ι + ∑ c, ∫ x, v c x ^ 2 ∂torusMeasure ι) := by
  by_cases hm : 2 ≤ Fintype.card ι
  · have hm1 : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hm
    have hp : Real.HolderConjugate (Fintype.card ι : ℝ)
        (Real.conjExponent (Fintype.card ι : ℝ)) := Real.HolderConjugate.conjExponent hm1
    have hpH1 : 1 < Real.conjExponent (Fintype.card ι : ℝ) := hp.symm.lt
    refine ⟨2 * Real.conjExponent (Fintype.card ι : ℝ), by linarith, 1 + Fintype.card ι,
      by positivity, fun u v hum hvm hub hvb hd => ?_⟩
    have hgrid := integral_rpow_le_grid hm u v hum hvm hub hvb hd
    set pH := Real.conjExponent (Fintype.card ι : ℝ)
    set A := ∫ x, phiFn u v x ∂torusMeasure ι
    have hA : 0 ≤ A := integral_nonneg fun x => phiFn_nonneg u v x
    have h2 : (∫ x, |u x| ^ (2 * pH) ∂torusMeasure ι) ^ (2 / (2 * pH)) ≤ A := by
      calc (∫ x, |u x| ^ (2 * pH) ∂torusMeasure ι) ^ (2 / (2 * pH))
          ≤ (A ^ pH) ^ (2 / (2 * pH)) :=
            Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) hgrid
              (by positivity)
        _ = A := by
            rw [← Real.rpow_mul hA]
            have : pH * (2 / (2 * pH)) = 1 := by field_simp
            rw [this, Real.rpow_one]
    exact h2.trans (integral_phi_le u v hum hvm hub hvb)
  · have hm' : Fintype.card ι ≤ 1 := by omega
    refine ⟨4, by norm_num, 1 + Fintype.card ι, by positivity, fun u v hum hvm hub hvb hd => ?_⟩
    obtain ⟨M, hM⟩ := bdd_phiFn hub hvb
    obtain ⟨K, hK⟩ := hub
    have hsq := sq_le_integral_phi_of_card_le_one hm' u v hum hvm ⟨K, hK⟩ hvb hd
    set A := ∫ x, phiFn u v x ∂torusMeasure ι
    have hA : 0 ≤ A := integral_nonneg fun x => phiFn_nonneg u v x
    have hu2 : Integrable (fun x => u x ^ 2) (torusMeasure ι) :=
      integrable_of_bdd_meas (hum.pow_const 2) (C := K ^ 2) fun x => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hK x) 2
    have hu4 : Integrable (fun x => (u x ^ 2) ^ 2) (torusMeasure ι) :=
      integrable_of_bdd_meas ((hum.pow_const 2).pow_const 2) (C := (K ^ 2) ^ 2) fun x => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (sq_nonneg _) (by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK x) 2) 2
    have hu2A : ∫ x, u x ^ 2 ∂torusMeasure ι ≤ A :=
      integral_mono hu2 (integrable_of_bdd_meas (measurable_phiFn hum hvm) (C := M) hM)
        fun x => by
          unfold phiFn
          have : 0 ≤ ∑ c, 2 * |u x| * |v c x| := Finset.sum_nonneg fun c _ => by positivity
          linarith
    have h4 : ∫ x, |u x| ^ (4 : ℝ) ∂torusMeasure ι ≤ A ^ 2 := by
      have e : ∀ x, |u x| ^ (4 : ℝ) = (u x ^ 2) ^ 2 := fun x => by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← sq_abs (u x)]
        ring
      simp_rw [e]
      calc ∫ x, (u x ^ 2) ^ 2 ∂torusMeasure ι ≤ ∫ x, A * u x ^ 2 ∂torusMeasure ι :=
            integral_mono hu4 (hu2.const_mul A) fun x => by
              have := hsq x
              nlinarith [sq_nonneg (u x)]
        _ = A * ∫ x, u x ^ 2 ∂torusMeasure ι := integral_const_mul _ _
        _ ≤ A * A := mul_le_mul_of_nonneg_left hu2A hA
        _ = A ^ 2 := by ring
    have h5 : (∫ x, |u x| ^ (4 : ℝ) ∂torusMeasure ι) ^ ((2 : ℝ) / 4) ≤ A := by
      calc (∫ x, |u x| ^ (4 : ℝ) ∂torusMeasure ι) ^ ((2 : ℝ) / 4)
          ≤ (A ^ 2) ^ ((2 : ℝ) / 4) :=
            Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) h4
              (by norm_num)
        _ = A := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hA]
            norm_num
    exact h5.trans (integral_phi_le u v hum hvm ⟨K, hK⟩ hvb)

end UniformLSI.Lib.Sobolev
