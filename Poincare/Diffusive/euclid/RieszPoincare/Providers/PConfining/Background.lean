import RieszPoincare.Providers.WholeTail.Kraichnan.FiniteBound
import RieszPoincare.Providers.Rperturb.Interfaces

set_option autoImplicit false

/-!
# The background field `Z = γ∇b` of `eq:eu-background-ibp` (one-particle lemmas)

Source L3401–L3431.  With the plain weighted fields of `prop:whole-tail` the covariance is
`S = c_M φ I`, `φ = h² = e^{aR}`, and the acceleration is `c_M h∇h = ½ c_M ∇φ`; so the `b`-part
of `∑_w D_w² ∑ᵢ b(xᵢ)` is `c_M ∑ᵢ wellPt b (xᵢ)` with
`wellPt b = φ Δb + h∇h·∇b = div(φ∇b) − h∇h·∇b` (`wellPt_eq_odiv`): the second identity of
`eq:eu-background-ibp` with `Z = φ∇b` (the scalar `c_M` is factored out).  No bound on `D²b` is
used anywhere: only `‖∇b‖ ≤ L` and the Hölder modulus (`norm_bgField_sub_le`, the
`#confining-pair-bound` `|Zᵢ − Zⱼ| ≤ C(φᵢ+φⱼ)(|z|^α + a|z|)`).
-/

open MeasureTheory Set Filter Topology
open RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.PConfining

open RieszPoincare.WholeTail RieszPoincare.WholeTail.Kraichnan RieszPoincare.Providers.Rperturb

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- The one-particle well integrand `h²ΔV + h∇h·∇V` of `∑_w D_w² ∑ V` (without `c_M`). -/
noncomputable def wellPt (n : ℕ) (a : ℝ) (V : (E n) → ℝ) (x : E n) : ℝ :=
  envH n a x ^ 2 * ∑ j, fderiv ℝ (fderiv ℝ V) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) +
    envH n a x * fderiv ℝ (envH n a) x (gradient V x)

/-- The background field `Z = φ∇b`, `φ = h²`. -/
noncomputable def bgField (n : ℕ) (a : ℝ) (w : (E n) → ℝ) (x : E n) : E n :=
  envH n a x ^ 2 • gradient w x

lemma gradient_apply_single (w : (E n) → ℝ) (x : E n) (j : Fin (n + 1)) :
    (gradient w x) j = fderiv ℝ w x (EuclideanSpace.single j 1) := by
  rw [← inner_single_right', inner_gradient_eq_fderiv]

lemma gradient_eq_sum (w : (E n) → ℝ) (x : E n) :
    gradient w x = ∑ j, fderiv ℝ w x (EuclideanSpace.single j 1) •
      (EuclideanSpace.single j (1 : ℝ) : E n) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr (gradient w x)]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, gradient_apply_single]

lemma bgField_eq_sum (a : ℝ) (w : (E n) → ℝ) :
    bgField n a w = fun x => ∑ j, (envH n a x ^ 2 * fderiv ℝ w x (EuclideanSpace.single j 1)) •
      (EuclideanSpace.single j (1 : ℝ) : E n) := by
  funext x
  rw [bgField, gradient_eq_sum, Finset.smul_sum]
  simp_rw [smul_smul]

lemma bgField_apply (a : ℝ) (w : (E n) → ℝ) (x : E n) (k : Fin (n + 1)) :
    (bgField n a w x) k = envH n a x ^ 2 * fderiv ℝ w x (EuclideanSpace.single k 1) := by
  rw [bgField, PiLp.smul_apply, gradient_apply_single, smul_eq_mul]

lemma contDiff_bgField (a : ℝ) {w : (E n) → ℝ} (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (bgField n a w) := by
  rw [bgField_eq_sum]
  refine ContDiff.sum fun j _ => ?_
  have hc : ContDiff ℝ 1 (fun x => envH n a x ^ 2 * fderiv ℝ w x (EuclideanSpace.single j 1)) :=
    (((contDiff_envH (n := n) a).of_le (by norm_cast)).pow 2).mul
      ((hw.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)
  exact hc.smul contDiff_const

/-- `div(φ∇b) = φΔb + 2h∇h·∇b`. -/
lemma odiv_bgField (a : ℝ) {w : (E n) → ℝ} (hw : ContDiff ℝ 2 w) (x : E n) :
    odiv (bgField n a w) x = envH n a x ^ 2 * ∑ j, fderiv ℝ (fderiv ℝ w) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) +
      2 * (envH n a x * fderiv ℝ (envH n a) x (gradient w x)) := by
  unfold odiv
  have hZ : DifferentiableAt ℝ (bgField n a w) x :=
    (contDiff_bgField a hw).differentiable one_ne_zero x
  have hcomp : ∀ (k : Fin (n + 1)) (v : E n), (fderiv ℝ (bgField n a w) x v) k =
      fderiv ℝ (fun y => envH n a y ^ 2 * fderiv ℝ w y (EuclideanSpace.single k 1)) x v := by
    intro k v
    have h1 := (EuclideanSpace.proj k : (E n) →L[ℝ] ℝ).hasFDerivAt.comp x hZ.hasFDerivAt
    have e : (fun y => envH n a y ^ 2 * fderiv ℝ w y (EuclideanSpace.single k 1)) =
        (EuclideanSpace.proj k : (E n) →L[ℝ] ℝ) ∘ bgField n a w := by
      funext y; simp [bgField_apply]
    rw [e, h1.fderiv]; simp
  simp_rw [hcomp]
  have hh : HasFDerivAt (envH n a) (fderiv ℝ (envH n a) x) x :=
    ((contDiff_envH (n := n) a).differentiable (by simp) x).hasFDerivAt
  have hD : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) x :=
    ((hw.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  have hd : ∀ k : Fin (n + 1), fderiv ℝ (fun y => envH n a y ^ 2 *
      fderiv ℝ w y (EuclideanSpace.single k 1)) x (EuclideanSpace.single k 1) =
      2 * envH n a x * fderiv ℝ (envH n a) x (EuclideanSpace.single k 1) *
          fderiv ℝ w x (EuclideanSpace.single k 1) +
        envH n a x ^ 2 * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single k 1)
          (EuclideanSpace.single k 1) := by
    intro k
    have h : HasFDerivAt (fun y => envH n a y ^ 2 * fderiv ℝ w y (EuclideanSpace.single k 1)) _ x :=
      (hh.pow 2).mul (hD.clm_apply (hasFDerivAt_const (EuclideanSpace.single k 1) x))
    rw [h.fderiv]
    simp
    ring
  simp_rw [hd]
  rw [clm_apply_eq_sum (fderiv ℝ (envH n a) x) (gradient w x), Finset.sum_add_distrib,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  simp_rw [gradient_apply_single]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma wellPt_eq_odiv (a : ℝ) {w : (E n) → ℝ} (hw : ContDiff ℝ 2 w) (x : E n) :
    wellPt n a w x = odiv (bgField n a w) x -
      envH n a x * fderiv ℝ (envH n a) x (gradient w x) := by
  rw [odiv_bgField a hw]; unfold wellPt; ring

lemma wellPt_sub (a : ℝ) {V₀ w : (E n) → ℝ} (hV₀ : ContDiff ℝ 2 V₀) (hw : ContDiff ℝ 2 w)
    (x : E n) :
    wellPt n a (fun x => V₀ x - w x) x = wellPt n a V₀ x - wellPt n a w x := by
  have hV₀d : Differentiable ℝ V₀ := hV₀.differentiable two_ne_zero
  have hwd : Differentiable ℝ w := hw.differentiable two_ne_zero
  have h1 : fderiv ℝ (fun x => V₀ x - w x) = fun y => fderiv ℝ V₀ y - fderiv ℝ w y := by
    funext y; exact fderiv_fun_sub (hV₀d y) (hwd y)
  have hD₀ : Differentiable ℝ (fderiv ℝ V₀) :=
    (hV₀.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hDw : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h2 : fderiv ℝ (fderiv ℝ (fun x => V₀ x - w x)) x =
      fderiv ℝ (fderiv ℝ V₀) x - fderiv ℝ (fderiv ℝ w) x := by
    rw [h1]; exact fderiv_fun_sub (hD₀ x) (hDw x)
  have hg : gradient (fun x => V₀ x - w x) x = gradient V₀ x - gradient w x := by
    simp only [gradient, h1, map_sub]
  unfold wellPt
  rw [h2, hg]
  simp only [sub_apply, Finset.sum_sub_distrib, map_sub]
  ring

lemma norm_gradient_eq' (w : (E n) → ℝ) (x : E n) : ‖gradient w x‖ = ‖fderiv ℝ w x‖ := by
  simp [gradient]

lemma norm_gradient_sub_eq (w : (E n) → ℝ) (x y : E n) :
    ‖gradient w x - gradient w y‖ = ‖fderiv ℝ w x - fderiv ℝ w y‖ := by
  simp only [gradient]
  rw [← map_sub, LinearIsometryEquiv.norm_map]

lemma norm_bgField_le {L α : ℝ} (a : ℝ) {w : (E n) → ℝ} (hw : SmoothBackground (n + 1) L α w)
    (x : E n) : ‖bgField n a w x‖ ≤ L * Real.exp (a * bracket x) := by
  rw [bgField, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), envH_sq,
    norm_gradient_eq', mul_comm]
  exact mul_le_mul_of_nonneg_right (hw.2.1 x) (Real.exp_pos _).le

/-- Far pairs: `|Zₓ − Z_y| ≤ L(φ(x) + φ(y))`. -/
lemma norm_bgField_sub_le_far {L α : ℝ} (a : ℝ) {w : (E n) → ℝ}
    (hw : SmoothBackground (n + 1) L α w) (x y : E n) :
    ‖bgField n a w x - bgField n a w y‖ ≤
      L * (Real.exp (a * bracket x) + Real.exp (a * bracket y)) := by
  refine (norm_sub_le _ _).trans ?_
  have := norm_bgField_le a hw x
  have := norm_bgField_le a hw y
  linarith

/-- **`#confining-pair-bound`** (L3446–L3449): for `|x − y| < 1`, `0 ≤ a ≤ 1`,
`|Zₓ − Z_y| ≤ 3L(φ(x) + φ(y))|x − y|^α`. -/
lemma norm_bgField_sub_le {L α : ℝ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {w : (E n) → ℝ} (hw : SmoothBackground (n + 1) L α w) (x y : E n)
    (hxy : ‖x - y‖ < 1) :
    ‖bgField n a w x - bgField n a w y‖ ≤
      3 * L * (Real.exp (a * bracket x) + Real.exp (a * bracket y)) * ‖x - y‖ ^ α := by
  set r := ‖x - y‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hL : 0 ≤ L := (norm_nonneg _).trans (hw.2.1 0)
  set φx := Real.exp (a * bracket x)
  set φy := Real.exp (a * bracket y)
  have hφx : 0 < φx := Real.exp_pos _
  have hφy : 0 < φy := Real.exp_pos _
  have hrα : r ≤ r ^ α := by
    have := Real.rpow_le_rpow_of_exponent_ge' hr0 hxy.le hα0 hα1
    rwa [Real.rpow_one] at this
  have hrα0 : 0 ≤ r ^ α := Real.rpow_nonneg hr0 _
  -- `|φx − φy| ≤ r (φx + φy)`
  have hφ : |φx - φy| ≤ r * (φx + φy) := by
    refine (abs_exp_sub_exp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [← mul_sub, abs_mul, abs_of_nonneg ha0]
    calc a * |bracket x - bracket y| ≤ 1 * r :=
          mul_le_mul ha1 (abs_bracket_sub_le x y) (abs_nonneg _) zero_le_one
      _ = r := one_mul r
  -- `‖∇b(x) − ∇b(y)‖ ≤ 2L r^α`
  have hg : ‖gradient w x - gradient w y‖ ≤ 2 * L * r ^ α := by
    rw [norm_gradient_sub_eq]
    rcases hα0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.rpow_zero, mul_one]
      refine (norm_sub_le _ _).trans ?_
      linarith [hw.2.1 x, hw.2.1 y]
    · have := hw.2.2 hpos x y (by rw [dist_eq_norm]; exact hxy)
      nlinarith
  have hdec : bgField n a w x - bgField n a w y =
      (φx - φy) • gradient w x + φy • (gradient w x - gradient w y) := by
    simp only [bgField, envH_sq, smul_sub, sub_smul, φx, φy]; abel
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hφy,
    norm_gradient_eq']
  have t1 : |φx - φy| * ‖fderiv ℝ w x‖ ≤ r ^ α * (φx + φy) * L :=
    mul_le_mul (hφ.trans (mul_le_mul_of_nonneg_right hrα (by positivity))) (hw.2.1 x)
      (norm_nonneg _) (by positivity)
  have t2 : φy * ‖gradient w x - gradient w y‖ ≤ φy * (2 * L * r ^ α) :=
    mul_le_mul_of_nonneg_left hg hφy.le
  have t3 : φy * (2 * L * r ^ α) ≤ (φx + φy) * (2 * L * r ^ α) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

/-- Scalar form of the pair source split (L3450–L3460): with `ρ ≤ c₁`, `ρ < 1`,
`t = s + 1 − α + θ`, `r^{-s-1}D ≤ 3LΦ(ρ^θ 1_{r≤c₁} r^{-t} + ρ^{α−s−1} + 1)`. -/
lemma pair_source_le {r D Φ L s α t θ ρ c₁ : ℝ} (hr : 0 < r) (hΦ : 0 ≤ Φ) (hL : 0 ≤ L)
    (hs : 0 < s) (hα1 : α ≤ 1) (hθ : 0 < θ) (ht : t = s + 1 - α + θ) (hρ : 0 < ρ)
    (hρc : ρ ≤ c₁) (hρ1 : ρ < 1)
    (hnear : r < 1 → D ≤ 3 * L * Φ * r ^ α) (hfar : D ≤ L * Φ) :
    r ^ (-s - 1) * D ≤ 3 * L * Φ * (ρ ^ θ * (if r ≤ c₁ then r ^ (-t) else 0) +
      ρ ^ (α - s - 1) + 1) := by
  have hK : 0 ≤ 3 * L * Φ := by positivity
  have hρθ : 0 < ρ ^ θ := Real.rpow_pos_of_pos hρ _
  have hρα : 0 < ρ ^ (α - s - 1) := Real.rpow_pos_of_pos hρ _
  have hrs : 0 < r ^ (-s - 1) := Real.rpow_pos_of_pos hr _
  have hrt : 0 < r ^ (-t) := Real.rpow_pos_of_pos hr _
  have hind : 0 ≤ (if r ≤ c₁ then r ^ (-t) else 0) := by split_ifs <;> positivity
  by_cases h1 : r < 1
  · have hD := mul_le_mul_of_nonneg_left (hnear h1) hrs.le
    have e : r ^ (-s - 1) * (3 * L * Φ * r ^ α) = 3 * L * Φ * r ^ (α - s - 1) := by
      rw [show α - s - 1 = (-s - 1) + α by ring, Real.rpow_add hr]; ring
    rw [e] at hD
    refine hD.trans (mul_le_mul_of_nonneg_left ?_ hK)
    by_cases h2 : r ≤ ρ
    · have hrc : r ≤ c₁ := h2.trans hρc
      rw [if_pos hrc]
      have e2 : r ^ (α - s - 1) = r ^ θ * r ^ (-t) := by
        rw [← Real.rpow_add hr, ht]; ring_nf
      rw [e2]
      have : r ^ θ ≤ ρ ^ θ := Real.rpow_le_rpow hr.le h2 hθ.le
      nlinarith
    · have : r ^ (α - s - 1) ≤ ρ ^ (α - s - 1) :=
        Real.rpow_le_rpow_of_nonpos hρ (le_of_not_ge h2) (by linarith)
      nlinarith
  · have hr1 : 1 ≤ r := le_of_not_gt h1
    have : r ^ (-s - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
    have hD0 : 0 ≤ D ∨ D < 0 := le_or_gt 0 D
    rcases hD0 with hD0 | hD0
    · calc r ^ (-s - 1) * D ≤ 1 * (L * Φ) := mul_le_mul this hfar hD0 zero_le_one
        _ ≤ 3 * L * Φ * 1 := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hK
    · have : r ^ (-s - 1) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hrs.le hD0.le
      have : 0 ≤ 3 * L * Φ * (ρ ^ θ * (if r ≤ c₁ then r ^ (-t) else 0) +
        ρ ^ (α - s - 1) + 1) := by positivity
      linarith

end RieszPoincare.Providers.PConfining
