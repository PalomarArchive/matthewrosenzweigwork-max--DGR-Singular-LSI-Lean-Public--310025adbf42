module

public import RieszPoincare.Providers.SmoothCase.Micro.DiluteEnergy

@[expose] public section

set_option autoImplicit false

/-!
# `lem:dilute#contraction-flow`: change of variables, Jacobian, speed

INTERNAL PROVIDER STATEMENTS (no frozen counterpart), source `lem:dilute`, L1362–L1366.

* `flowT_mem_chamberJ` — `T_v` maps the chamber into itself (`0 ≤ v < 1`).
* `map_flowT` — `T_v` is affine with Jacobian `(1-v)^n`: `(T_v)_# Leb = (1-v)^{-n} Leb`.
* `setIntegral_comp_flowT_le` — `∫_{ch} g ∘ T_v ≤ (1-v)^{-n} ∫_{ch} g` for `g ≥ 0`.
* `hasDerivAt_flowT` and `sum_dirT_sq_le` — the velocity `∂_v T_v X` has squared speed `≤ n`.
-/

open MeasureTheory Set
open RieszPoincare.Providers.Chamber

namespace RieszPoincare.Providers.SmoothCase.Micro

variable {n d : ℕ} (j0 : Fin d)

/-- The velocity of the flow: `∂_v T_v x = ((j + 1/2)/n - t_j)` on first coordinates. -/
noncomputable def dirT (x : Fin n × Fin d → ℝ) : Fin n × Fin d → ℝ :=
  fun p => if p.2 = j0 then (((p.1 : ℕ) : ℝ) + 1 / 2) / n - x p else 0

/-- The diagonal of the linear part of `T_v`. -/
noncomputable def diagT (v : ℝ) : Fin n × Fin d → ℝ := fun p => if p.2 = j0 then 1 - v else 1

/-- The translation part of `T_v`. -/
noncomputable def shiftT (v : ℝ) : Fin n × Fin d → ℝ :=
  fun p => if p.2 = j0 then v * ((((p.1 : ℕ) : ℝ) + 1 / 2) / n) else 0

lemma flowT_eq_add (v : ℝ) (x : Fin n × Fin d → ℝ) : flowT j0 v x = x + v • dirT j0 x := by
  funext p
  simp only [flowT, dirT, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma flowT_eq_affine (v : ℝ) (x : Fin n × Fin d → ℝ) :
    flowT j0 v x = Matrix.toLin' (Matrix.diagonal (diagT j0 v)) x + shiftT j0 v := by
  funext p
  simp only [flowT, diagT, shiftT, Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.add_apply]
  split_ifs <;> ring

lemma det_diagT (v : ℝ) : (Matrix.diagonal (diagT (n := n) j0 v)).det = (1 - v) ^ n := by
  rw [Matrix.det_diagonal, Fintype.prod_prod_type]
  simp only [diagT]
  rw [Finset.prod_congr rfl fun i _ => Fintype.prod_ite_eq' j0 (fun _ => 1 - v)]
  simp

lemma center_mem (hn : 1 ≤ n) (i : Fin n) : (((i : ℕ) : ℝ) + 1 / 2) / n ∈ Icc (0 : ℝ) 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hn0]; linarith

/-- `T_v` maps the cube into itself, `0 ≤ v ≤ 1`. -/
lemma flowT_mem_Icc (hn : 1 ≤ n) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {x : Fin n × Fin d → ℝ}
    (hx : ∀ p, x p ∈ Icc (0 : ℝ) 1) (p : Fin n × Fin d) : flowT j0 v x p ∈ Icc (0 : ℝ) 1 := by
  unfold flowT
  split_ifs
  · obtain ⟨h1, h2⟩ := hx p
    obtain ⟨h3, h4⟩ := center_mem hn p.1
    constructor <;> nlinarith
  · exact hx p

/-- **`T_v` maps the chamber into itself** (`0 ≤ v < 1`). -/
lemma flowT_mem_chamberJ (hn : 1 ≤ n) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1)
    {x : Fin n × Fin d → ℝ} (hx : x ∈ chamberJ j0) : flowT j0 v x ∈ chamberJ j0 := by
  refine ⟨flowT_mem_Icc j0 hn hv0 hv1.le hx.1, fun i j hij => ?_⟩
  simp only [firstCoords]
  have h := flowT_gap j0 v x i j
  have hΔ : x (i, j0) < x (j, j0) := hx.2 hij
  have hk := rank_gap_ge hn hij
  have : 0 < (1 - v) * (x (j, j0) - x (i, j0)) := mul_pos (by linarith) (by linarith)
  have : 0 ≤ v * ((((j : ℕ) : ℝ) - (i : ℕ)) / n) :=
    mul_nonneg hv0 (le_trans (by positivity) hk)
  linarith

lemma measurable_flowT (v : ℝ) : Measurable (flowT (n := n) j0 v) := by
  refine Measurable.of_eval fun p => ?_
  unfold flowT
  split_ifs
  · exact (measurable_const.mul (measurable_pi_apply p)).add measurable_const
  · exact measurable_pi_apply p

/-- **Jacobian of `T_v`** (L1363–L1364): `(T_v)_# Leb = (1-v)^{-n} Leb`. -/
theorem map_flowT {v : ℝ} (hv : v < 1) :
    Measure.map (flowT (n := n) j0 v) volume = ENNReal.ofReal (((1 - v) ^ n)⁻¹) • volume := by
  have hdet : (Matrix.diagonal (diagT (n := n) j0 v)).det ≠ 0 := by
    rw [det_diagT]; exact pow_ne_zero _ (by linarith)
  have hL : Measurable (Matrix.toLin' (Matrix.diagonal (diagT (n := n) j0 v))) :=
    (LinearMap.continuous_on_pi _).measurable
  have hfun : flowT (n := n) j0 v =
      (fun y => y + shiftT j0 v) ∘ Matrix.toLin' (Matrix.diagonal (diagT (n := n) j0 v)) := by
    funext x; exact flowT_eq_affine j0 v x
  rw [hfun, ← Measure.map_map (measurable_add_const _) hL,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, Measure.map_smul _ (measurable_add_const _).aemeasurable,
    map_add_right_eq_self volume (shiftT j0 v), det_diagT, abs_of_pos (by positivity)]

lemma ofReal_inv_pow_ne_top {v : ℝ} :
    ENNReal.ofReal (((1 - v) ^ n)⁻¹) ≠ ⊤ := ENNReal.ofReal_ne_top

/-- Change of variables along `T_v`. -/
theorem integral_comp_flowT {v : ℝ} (hv : v < 1) {φ : (Fin n × Fin d → ℝ) → ℝ}
    (hφ : Measurable φ) : ∫ x, φ (flowT j0 v x) = ((1 - v) ^ n)⁻¹ * ∫ y, φ y := by
  have hpos : 0 ≤ ((1 - v) ^ n)⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
  rw [← integral_map (measurable_flowT j0 v).aemeasurable hφ.aestronglyMeasurable,
    map_flowT j0 hv, integral_smul_measure, ENNReal.toReal_ofReal hpos, smul_eq_mul]

theorem integrable_comp_flowT {v : ℝ} (hv : v < 1) {φ : (Fin n × Fin d → ℝ) → ℝ}
    (hφ : Measurable φ) (hi : Integrable φ) : Integrable (fun x => φ (flowT j0 v x)) := by
  have h : Integrable φ (Measure.map (flowT (n := n) j0 v) volume) := by
    rw [map_flowT j0 hv]; exact hi.smul_measure ofReal_inv_pow_ne_top
  exact (integrable_map_measure hφ.aestronglyMeasurable
    (measurable_flowT j0 v).aemeasurable).1 h

/-- **Change of variables on the chamber** (L1374–L1376): for `g ≥ 0` integrable on the
chamber, `∫_{ch} g ∘ T_v ≤ (1-v)^{-n} ∫_{ch} g`, `0 ≤ v < 1`. -/
theorem setIntegral_comp_flowT_le (hn : 1 ≤ n) {v : ℝ} (hv0 : 0 ≤ v) (hv : v < 1)
    {g : (Fin n × Fin d → ℝ) → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : IntegrableOn g (chamberJ j0)) :
    ∫ x in chamberJ j0, g (flowT j0 v x) ≤ ((1 - v) ^ n)⁻¹ * ∫ x in chamberJ j0, g x := by
  have hch := measurableSet_chamberJ (n := n) j0
  set φ := (chamberJ j0).indicator g
  have hφ : Measurable φ := hg.indicator hch
  have hφi : Integrable φ := (integrable_indicator_iff hch).2 hgi
  rw [← integral_indicator hch, ← integral_indicator hch]
  calc ∫ x, (chamberJ j0).indicator (fun x => g (flowT j0 v x)) x
      ≤ ∫ x, φ (flowT j0 v x) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
          (integrable_comp_flowT j0 hv hφ hφi) (ae_of_all _ fun x => ?_)
        · exact indicator_nonneg (fun y _ => hg0 _) x
        · by_cases hx : x ∈ chamberJ j0
          · rw [indicator_of_mem hx]
            simp only [φ, indicator_of_mem (flowT_mem_chamberJ j0 hn hv0 hv hx), le_refl]
          · rw [indicator_of_notMem hx]
            exact indicator_nonneg (fun y _ => hg0 y) _
    _ = ((1 - v) ^ n)⁻¹ * ∫ y, φ y := integral_comp_flowT j0 hv hφ

/-! ### The velocity -/

lemma hasDerivAt_flowT {f : (Fin n × Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (x : Fin n × Fin d → ℝ) (v : ℝ) :
    HasDerivAt (fun v => f (flowT j0 v x)) (fderiv ℝ f (flowT j0 v x) (dirT j0 x)) v := by
  have h1 : HasDerivAt (fun v : ℝ => x + v • dirT j0 x) (dirT j0 x) v := by
    simpa using ((hasDerivAt_id v).smul_const (dirT j0 x)).const_add x
  have e : (fun v => f (flowT j0 v x)) = fun v => f (x + v • dirT j0 x) := by
    funext v; rw [flowT_eq_add]
  rw [e, flowT_eq_add]
  exact (hf _).hasFDerivAt.comp_hasDerivAt v h1

/-- `f'(y) w = ∑_p w_p ∂_p f(y)`, hence `|f'(y) w|² ≤ |∇f(y)|² |w|²`. -/
lemma fderiv_apply_sq_le (f : (Fin n × Fin d → ℝ) → ℝ) (y w : Fin n × Fin d → ℝ) :
    (fderiv ℝ f y w) ^ 2 ≤ gradSq f y * ∑ p, (w p) ^ 2 := by
  have hw : w = ∑ p, w p • (Pi.single p 1 : Fin n × Fin d → ℝ) := by
    funext q; simp [Finset.sum_apply, Pi.single_apply]
  have : fderiv ℝ f y w = ∑ p, fderiv ℝ f y (Pi.single p 1) * w p := by
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [this]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Squared speed at most `n` (L1364). -/
lemma sum_dirT_sq_le (hn : 1 ≤ n) {x : Fin n × Fin d → ℝ} (hx : ∀ p, x p ∈ Icc (0 : ℝ) 1) :
    ∑ p, (dirT j0 x p) ^ 2 ≤ n := by
  have h : ∀ p : Fin n × Fin d, (dirT j0 x p) ^ 2 ≤ if p.2 = j0 then 1 else 0 := by
    intro p
    unfold dirT
    split_ifs
    · obtain ⟨h1, h2⟩ := hx p
      obtain ⟨h3, h4⟩ := center_mem hn p.1
      rw [sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith
    · simp
  calc ∑ p, (dirT j0 x p) ^ 2 ≤ ∑ p : Fin n × Fin d, (if p.2 = j0 then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun p _ => h p
    _ = n := by
        rw [Fintype.sum_prod_type]
        simp

end RieszPoincare.Providers.SmoothCase.Micro
