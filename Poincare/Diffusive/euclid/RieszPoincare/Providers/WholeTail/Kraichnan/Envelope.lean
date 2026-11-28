import RieszPoincare.Providers.WholeTail.OutwardDriftBounds
import RieszPoincare.Providers.WholeTail.Kraichnan.PairSecond
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The envelope `h = e^{aR/2}` (source L2048, L2068–L2075, `eq:whole-weighted-cov`)

Pointwise facts on `h = e^{aR/2}`, `φ = h² = e^{aR}`, `R = ⟨x⟩`, for `a ≥ 0`:
* `h ∈ C^∞`, `h > 0`, `∇h = (a/2) h R⁻¹ x`;
* `Δh ≥ 0` (so the divergence term `c_M h Δh` of the second-order identity is `≥ 0`);
* `(h(x) − h(y))² ≤ (a²/2)|x−y|²(φ(x)+φ(y))`;
* `|h∇h(x)·g − h∇h(y)·g| ≤ (a/2)(1+a)|x−y|(φ(x)+φ(y))|g|` (the `|∇B_w| ≤ Caφ` bound, in
  difference form);
* `e^{−a|x−y|/2}(φ(x)+φ(y)) ≤ 2h(x)h(y) ≤ φ(x)+φ(y)`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- The envelope `h(x) = e^{aR(x)/2}`. -/
noncomputable def envH (n : ℕ) (a : ℝ) (x : E n) : ℝ := Real.exp (a * bracket x / 2)

lemma envH_pos (a : ℝ) (x : E n) : 0 < envH n a x := Real.exp_pos _

lemma envH_sq (a : ℝ) (x : E n) : envH n a x ^ 2 = Real.exp (a * bracket x) := by
  unfold envH; rw [sq, ← Real.exp_add]; ring_nf

lemma contDiff_envH (a : ℝ) : ContDiff ℝ ∞ (envH n a) := by
  unfold envH
  exact ((contDiff_const.mul contDiff_bracket).div_const 2).exp

lemma hasFDerivAt_bracket' (x : E n) :
    HasFDerivAt (bracket (d := n + 1)) ((bracket x)⁻¹ • innerSL ℝ x) x := by
  have h := (hasGradientAt_bracket x).hasFDerivAt
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [real_inner_smul_left]

lemma hasFDerivAt_envH (a : ℝ) (x : E n) :
    HasFDerivAt (envH n a) ((a / 2 * envH n a x * (bracket x)⁻¹) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y => a * bracket y / 2) ((a / 2) • ((bracket x)⁻¹ • innerSL ℝ x)) x := by
    have e : (fun y : E n => a * bracket y / 2) = fun y => a / 2 * bracket y := by funext y; ring
    rw [e]; exact (hasFDerivAt_bracket' x).const_mul (a / 2)
  have h2 := (Real.hasDerivAt_exp (a * bracket x / 2)).comp_hasFDerivAt x h1
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, envH]
  ring

lemma fderiv_envH_apply (a : ℝ) (x v : E n) :
    fderiv ℝ (envH n a) x v = a / 2 * envH n a x * (bracket x)⁻¹ * ⟪x, v⟫ := by
  rw [(hasFDerivAt_envH a x).fderiv]; simp

/-- Second derivative of the envelope along `u`. -/
lemma fderiv_fderiv_envH_apply (a : ℝ) (x u : E n) :
    fderiv ℝ (fderiv ℝ (envH n a)) x u u =
      a / 2 * envH n a x * (a / 2 * (bracket x)⁻¹ ^ 2 * ⟪x, u⟫ ^ 2 -
        (bracket x)⁻¹ ^ 3 * ⟪x, u⟫ ^ 2 + (bracket x)⁻¹ * ‖u‖ ^ 2) := by
  have hR := bracket_pos x
  have hfd : fderiv ℝ (envH n a) = fun y =>
      (a / 2 * envH n a y * (bracket y)⁻¹) • innerSL ℝ y :=
    funext fun y => (hasFDerivAt_envH a y).fderiv
  have hinv : HasFDerivAt (fun y : E n => (bracket y)⁻¹)
      ((-(bracket x ^ 2)⁻¹) • ((bracket x)⁻¹ • innerSL ℝ x)) x :=
    (hasDerivAt_inv hR.ne').comp_hasFDerivAt x (hasFDerivAt_bracket' x)
  have hc := (((hasFDerivAt_envH a x).const_mul (a / 2)).mul hinv)
  have hS : HasFDerivAt (fun y => (a / 2 * envH n a y * (bracket y)⁻¹) • innerSL ℝ y) _ x :=
    hc.smul (innerSL ℝ : (E n) →L[ℝ] (E n) →L[ℝ] ℝ).hasFDerivAt
  rw [hfd, hS.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq]
  have : (innerSL ℝ u : (E n) →L[ℝ] ℝ) u = ‖u‖ ^ 2 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  simp only [ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_comp', Pi.smul_apply,
    Function.comp_apply, innerSL_apply_apply, smul_eq_mul, this, Pi.mul_apply]
  field_simp
  ring

/-- **`Δh ≥ 0`** for `a ≥ 0`. -/
theorem laplacian_envH_nonneg {a : ℝ} (ha : 0 ≤ a) (x : E n) :
    0 ≤ ∑ j, fderiv ℝ (fderiv ℝ (envH n a)) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) := by
  simp_rw [fderiv_fderiv_envH_apply]
  rw [← Finset.mul_sum]
  refine mul_nonneg (mul_nonneg (by positivity) (envH_pos a x).le) ?_
  have hR := bracket_pos x
  have hx2 : ∑ j : Fin (n + 1), ⟪x, (EuclideanSpace.single j (1 : ℝ) : E n)⟫ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_single_right']; ring
  have hn : ∑ j : Fin (n + 1), ‖(EuclideanSpace.single j (1 : ℝ) : E n)‖ ^ 2 = n + 1 := by
    simp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hx2, hn]
  have hxR : ‖x‖ ^ 2 ≤ bracket x ^ 2 := by rw [bracket_sq]; linarith
  have hRi : 0 < (bracket x)⁻¹ := inv_pos.mpr hR
  have h3 : (bracket x)⁻¹ ^ 3 * ‖x‖ ^ 2 ≤ (bracket x)⁻¹ := by
    calc (bracket x)⁻¹ ^ 3 * ‖x‖ ^ 2 ≤ (bracket x)⁻¹ ^ 3 * bracket x ^ 2 :=
          mul_le_mul_of_nonneg_left hxR (by positivity)
      _ = (bracket x)⁻¹ := by field_simp
  have : (bracket x)⁻¹ ≤ (bracket x)⁻¹ * ((n : ℝ) + 1) := by
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  nlinarith [sq_nonneg ‖x‖, mul_nonneg (mul_nonneg ha hRi.le) (sq_nonneg (bracket x)⁻¹),
    mul_nonneg (mul_nonneg ha (sq_nonneg (bracket x)⁻¹)) (sq_nonneg ‖x‖)]

/-- `(h(x) − h(y))² ≤ (a²/2)|x−y|²(φ(x)+φ(y))` for `a ≥ 0`. -/
theorem sq_envH_sub_le {a : ℝ} (ha : 0 ≤ a) (x y : E n) :
    (envH n a x - envH n a y) ^ 2 ≤
      a ^ 2 / 2 * ‖x - y‖ ^ 2 * (Real.exp (a * bracket x) + Real.exp (a * bracket y)) := by
  have h1 := abs_exp_sub_exp_le (a * bracket x / 2) (a * bracket y / 2)
  have h2 : |a * bracket x / 2 - a * bracket y / 2| ≤ a / 2 * ‖x - y‖ := by
    rw [show a * bracket x / 2 - a * bracket y / 2 = a / 2 * (bracket x - bracket y) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ a / 2)]
    exact mul_le_mul_of_nonneg_left (abs_bracket_sub_le x y) (by positivity)
  have hp : 0 ≤ envH n a x + envH n a y := (add_pos (envH_pos a x) (envH_pos a y)).le
  have h3 : |envH n a x - envH n a y| ≤ a / 2 * ‖x - y‖ * (envH n a x + envH n a y) :=
    h1.trans (mul_le_mul_of_nonneg_right h2 hp)
  have h4 : (envH n a x + envH n a y) ^ 2 ≤ 2 * (Real.exp (a * bracket x) + Real.exp (a * bracket y)) := by
    rw [← envH_sq, ← envH_sq]; nlinarith [sq_nonneg (envH n a x - envH n a y)]
  calc (envH n a x - envH n a y) ^ 2 = |envH n a x - envH n a y| ^ 2 := (sq_abs _).symm
    _ ≤ (a / 2 * ‖x - y‖ * (envH n a x + envH n a y)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ = a ^ 2 / 4 * ‖x - y‖ ^ 2 * (envH n a x + envH n a y) ^ 2 := by ring
    _ ≤ a ^ 2 / 4 * ‖x - y‖ ^ 2 * (2 * (Real.exp (a * bracket x) + Real.exp (a * bracket y))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- `h ∇h · g = (a/2) φ ⟪∇R, g⟫`. -/
lemma envH_mul_fderiv (a : ℝ) (x g : E n) :
    envH n a x * fderiv ℝ (envH n a) x g =
      a / 2 * Real.exp (a * bracket x) * ⟪(bracket x)⁻¹ • x, g⟫ := by
  rw [fderiv_envH_apply, ← envH_sq, real_inner_smul_left]; ring

/-- `|h∇h(x)·g| ≤ (a/2) φ(x) |g|` for `a ≥ 0`. -/
lemma abs_envH_mul_fderiv_le {a : ℝ} (ha : 0 ≤ a) (x g : E n) :
    |envH n a x * fderiv ℝ (envH n a) x g| ≤ a / 2 * Real.exp (a * bracket x) * ‖g‖ := by
  rw [envH_mul_fderiv, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |⟪(bracket x)⁻¹ • x, g⟫| ≤ ‖(bracket x)⁻¹ • x‖ * ‖g‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right (norm_inv_bracket_smul_le x) (norm_nonneg _)
    _ = ‖g‖ := one_mul _

/-- **Difference form of `|∇B_w| ≤ Caφ`**:
`|h∇h(x)·g − h∇h(y)·g| ≤ (a/2)(1+a)|x−y|(φ(x)+φ(y))|g|` for `a ≥ 0`. -/
theorem abs_envH_accel_sub_le {a : ℝ} (ha : 0 ≤ a) (x y g : E n) :
    |envH n a x * fderiv ℝ (envH n a) x g - envH n a y * fderiv ℝ (envH n a) y g| ≤
      a / 2 * (1 + a) * ‖x - y‖ *
        (Real.exp (a * bracket x) + Real.exp (a * bracket y)) * ‖g‖ := by
  rw [envH_mul_fderiv, envH_mul_fderiv]
  set φx := Real.exp (a * bracket x)
  set φy := Real.exp (a * bracket y)
  set ux := (bracket x)⁻¹ • x
  set uy := (bracket y)⁻¹ • y
  have hφ : |φx - φy| ≤ a * ‖x - y‖ * (φx + φy) := by
    have := abs_exp_sub_exp_le (a * bracket x) (a * bracket y)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [← mul_sub, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (abs_bracket_sub_le x y) ha
  have hu : ‖ux - uy‖ ≤ ‖x - y‖ := norm_gradBracket_sub_le x y
  have hux : ‖ux‖ ≤ 1 := norm_inv_bracket_smul_le x
  have e : a / 2 * φx * ⟪ux, g⟫ - a / 2 * φy * ⟪uy, g⟫ =
      a / 2 * ((φx - φy) * ⟪ux, g⟫ + φy * ⟪ux - uy, g⟫) := by
    rw [inner_sub_left]; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  have hpx : 0 ≤ φx := (Real.exp_pos _).le
  have hpy : 0 ≤ φy := (Real.exp_pos _).le
  have i1 : |⟪ux, g⟫| ≤ ‖g‖ := (abs_real_inner_le_norm _ _).trans
    (by nlinarith [norm_nonneg g])
  have i2 : |⟪ux - uy, g⟫| ≤ ‖x - y‖ * ‖g‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hu (norm_nonneg g))
  have t1 : |(φx - φy) * ⟪ux, g⟫| ≤ a * ‖x - y‖ * (φx + φy) * ‖g‖ := by
    rw [abs_mul]; exact mul_le_mul hφ i1 (abs_nonneg _) (by positivity)
  have t2 : |φy * ⟪ux - uy, g⟫| ≤ ‖x - y‖ * (φx + φy) * ‖g‖ := by
    rw [abs_mul, abs_of_nonneg hpy]
    calc φy * |⟪ux - uy, g⟫| ≤ φy * (‖x - y‖ * ‖g‖) := mul_le_mul_of_nonneg_left i2 hpy
      _ ≤ (φx + φy) * (‖x - y‖ * ‖g‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  calc a / 2 * |(φx - φy) * ⟪ux, g⟫ + φy * ⟪ux - uy, g⟫|
      ≤ a / 2 * (a * ‖x - y‖ * (φx + φy) * ‖g‖ + ‖x - y‖ * (φx + φy) * ‖g‖) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add t1 t2)) (by positivity)
    _ = _ := by ring

/-- `2h(x)h(y) ≤ φ(x) + φ(y)`. -/
lemma two_envH_mul_le (a : ℝ) (x y : E n) :
    2 * envH n a x * envH n a y ≤ Real.exp (a * bracket x) + Real.exp (a * bracket y) := by
  rw [← envH_sq, ← envH_sq]; nlinarith [sq_nonneg (envH n a x - envH n a y)]

/-- `e^{−a|x−y|/2}(φ(x)+φ(y)) ≤ 2h(x)h(y)` for `a ≥ 0`. -/
lemma exp_mul_le_two_envH_mul {a : ℝ} (ha : 0 ≤ a) (x y : E n) :
    Real.exp (-(a * ‖x - y‖ / 2)) * (Real.exp (a * bracket x) + Real.exp (a * bracket y)) ≤
      2 * envH n a x * envH n a y := by
  wlog hxy : bracket y ≤ bracket x generalizing x y
  · have := this y x (le_of_not_ge hxy)
    rw [norm_sub_rev] at this; linarith
  have hd : bracket x - bracket y ≤ ‖x - y‖ := (le_abs_self _).trans (abs_bracket_sub_le x y)
  have hsum : Real.exp (a * bracket x) + Real.exp (a * bracket y) ≤ 2 * envH n a x ^ 2 := by
    rw [envH_sq]
    have : Real.exp (a * bracket y) ≤ Real.exp (a * bracket x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy ha)
    linarith
  have hratio : Real.exp (-(a * ‖x - y‖ / 2)) * envH n a x ≤ envH n a y := by
    unfold envH
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hx := envH_pos a x
  calc Real.exp (-(a * ‖x - y‖ / 2)) * (Real.exp (a * bracket x) + Real.exp (a * bracket y))
      ≤ Real.exp (-(a * ‖x - y‖ / 2)) * (2 * envH n a x ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = 2 * envH n a x * (Real.exp (-(a * ‖x - y‖ / 2)) * envH n a x) := by ring
    _ ≤ 2 * envH n a x * envH n a y := mul_le_mul_of_nonneg_left hratio (by positivity)

end RieszPoincare.WholeTail.Kraichnan
