import RieszPoincare.Providers.WholeTail.WholeTailStatement
import RieszPoincare.Providers.WholeTail.OutwardDriftBounds

/-!
# `eq:wellbounds` for smooth wells (source L1931–L1993)

For a smooth `V` with `V(0) = 0`, `D²V ≤ ΛI` and `x·∇V(x) ≥ λ|x|² − C₀` (the hypotheses of
`th:whole`, `eq:wellassumptions`, centred at the origin) we prove

* `V(x) ≥ λ|x|²/2 − (C₀+Λ)|x|` (Gaussian lower bound),
* `|∇V(x)| ≤ L ⟨x⟩` with `L` depending only on `λ, Λ, C₀`,
* `∇V·∇⟨x⟩ ≥ λ⟨x⟩ − (λ + C₀)`,

hence the standing hypotheses `SmoothWell` of `prop:whole-tail` (§4.2) with constants
depending only on `λ, Λ, C₀` (`smoothWell_of_wellAssumptions`).

Proof-route note: for smooth `V` the semiconcavity used at L1946–L1964 is Taylor's

the gradient bound is obtained from the one-step descent inequality
`|∇V(x)|²/(2Λ) ≤ V(x) − inf V` rather than from the source's ray integration.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.EuclidMacro

open RieszPoincare.WholeTail

variable {d : ℕ} {V : OneParticle d → ℝ}

lemma fderiv_apply_eq_inner_gradient (V : OneParticle d → ℝ) (x h : OneParticle d) :
    fderiv ℝ V x h = ⟪gradient V x, h⟫ := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

lemma hasDerivAt_line (hV : ContDiff ℝ ∞ V) (x h : OneParticle d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => V (x + t • h)) (fderiv ℝ V (x + t • h) h) t := by
  have hl : HasDerivAt (fun t : ℝ => x + t • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  exact ((hV.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hl

lemma hasDerivAt_line_fderiv (hV : ContDiff ℝ ∞ V) (x h : OneParticle d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ V (x + t • h) h)
      (fderiv ℝ (fderiv ℝ V) (x + t • h) h h) t := by
  have hl : HasDerivAt (fun t : ℝ => x + t • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hV1 : ContDiff ℝ ∞ (fderiv ℝ V) := hV.fderiv_right (by simp)
  have hc : HasDerivAt (fun t : ℝ => fderiv ℝ V (x + t • h))
      (fderiv ℝ (fderiv ℝ V) (x + t • h) h) t :=
    ((hV1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hl
  simpa using hc.clm_apply (hasDerivAt_const t h)

/-- Derivative form of semiconcavity along a line. -/
lemma fderiv_line_sub_le (hV : ContDiff ℝ ∞ V) {Lam : ℝ}
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2) (x h : OneParticle d)
    {t u : ℝ} (htu : t ≤ u) :
    fderiv ℝ V (x + u • h) h - fderiv ℝ V (x + t • h) h ≤ Lam * ‖h‖ ^ 2 * (u - t) := by
  have hd : ∀ τ, HasDerivAt (fun t : ℝ => fderiv ℝ V (x + t • h) h)
      (fderiv ℝ (fderiv ℝ V) (x + τ • h) h h) τ := hasDerivAt_line_fderiv hV x h
  exact image_sub_le_mul_sub_of_deriv_le (fun τ => (hd τ).differentiableAt)
    (fun τ => (hd τ).deriv ▸ hH _ _) htu

/-- Value form of semiconcavity: `V(x+h) ≤ V(x) + ∇V(x)·h + Λ|h|²/2`. -/
lemma le_add_fderiv_add_sq (hV : ContDiff ℝ ∞ V) {Lam : ℝ}
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2) (x h : OneParticle d) :
    V (x + h) ≤ V x + fderiv ℝ V x h + Lam / 2 * ‖h‖ ^ 2 := by
  set ψ : ℝ → ℝ := fun t => V (x + t • h) - t * fderiv ℝ V x h - Lam / 2 * ‖h‖ ^ 2 * t ^ 2
  have hψ : ∀ t, HasDerivAt ψ
      (fderiv ℝ V (x + t • h) h - fderiv ℝ V x h - Lam / 2 * ‖h‖ ^ 2 * (2 * t)) t := by
    intro t
    have h1 := hasDerivAt_line hV x h t
    have h2 := (hasDerivAt_id t).mul_const (fderiv ℝ V x h)
    have h3 := ((hasDerivAt_pow 2 t).const_mul (Lam / 2 * ‖h‖ ^ 2))
    exact ((h1.sub h2).sub h3).congr_deriv (by norm_num)
  have hanti : AntitoneOn ψ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (hψ t).continuousAt.continuousWithinAt)
      (fun t _ => (hψ t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hψ t).deriv]
    have := fderiv_line_sub_le hV hH x h (le_of_lt ht.1)
    simp only [zero_smul, add_zero, sub_zero] at this
    nlinarith
  have := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [ψ, zero_smul, add_zero, one_smul, zero_mul, sub_zero, one_mul, one_pow,
    mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  linarith

/-- Gaussian lower bound along rays (source L1935–L1960, smooth case):
`V(y) ≥ V(0) + λ|y|²/2 − (C₀+Λ)|y|`. -/
lemma ray_lower_bound (hV : ContDiff ℝ ∞ V) {lam Lam C₀ : ℝ} (hlam : 0 ≤ lam)
    (hLam : 0 ≤ Lam) (hC₀ : 0 ≤ C₀)
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2)
    (hrad : ∀ x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient V x⟫) (y : OneParticle d) :
    V 0 + lam / 2 * ‖y‖ ^ 2 - (C₀ + Lam) * ‖y‖ ≤ V y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  have key : ∀ τ, 0 < τ → lam * τ ^ 2 * ‖y‖ ^ 2 - C₀ ≤
      τ * fderiv ℝ V ((0 : OneParticle d) + τ • y) y := by
    intro τ hτ
    have := hrad (τ • y)
    rw [zero_add, fderiv_apply_eq_inner_gradient]
    rw [norm_smul, Real.norm_of_nonneg hτ.le, mul_pow, real_inner_smul_left] at this
    nlinarith [real_inner_comm y (gradient V (τ • y))]
  -- the radial derivative bound
  have hrd : ∀ t, 0 < t →
      lam * t * ‖y‖ ^ 2 - (C₀ + Lam) * ‖y‖ ≤ fderiv ℝ V ((0 : OneParticle d) + t • y) y := by
    intro t ht
    set D := fderiv ℝ V ((0 : OneParticle d) + t • y) y
    by_cases hty : 1 ≤ t * ‖y‖
    · have h1 := key t ht
      -- `t D ≥ λ t² |y|² − C₀ ≥ t (λ t |y|² − C₀ |y|)`
      have h3 : C₀ ≤ t * (C₀ * ‖y‖) := by nlinarith
      have h4 : t * (lam * t * ‖y‖ ^ 2 - C₀ * ‖y‖) ≤ t * D := by nlinarith
      have h5 := le_of_mul_le_mul_left h4 ht
      nlinarith [norm_nonneg y]
    · push Not at hty
      set u := ‖y‖⁻¹ with hu
      have hu0 : 0 < u := inv_pos.2 hr
      have hur : u * ‖y‖ = 1 := inv_mul_cancel₀ hr.ne'
      have htu : t ≤ u := by
        rw [hu, ← one_div, le_div_iff₀ hr]; exact hty.le
      have h1 := key u hu0
      have h2 := fderiv_line_sub_le hV hH 0 y htu
      have hDu : (lam - C₀) * ‖y‖ ≤ fderiv ℝ V ((0 : OneParticle d) + u • y) y := by
        have e : lam * u ^ 2 * ‖y‖ ^ 2 = lam := by
          rw [show lam * u ^ 2 * ‖y‖ ^ 2 = lam * (u * ‖y‖) ^ 2 by ring, hur]; ring
        rw [e] at h1
        have : (lam - C₀) * ‖y‖ ≤ u * fderiv ℝ V ((0 : OneParticle d) + u • y) y * ‖y‖ :=
          mul_le_mul_of_nonneg_right h1 hr.le
        calc (lam - C₀) * ‖y‖ ≤ u * fderiv ℝ V ((0 : OneParticle d) + u • y) y * ‖y‖ := this
          _ = fderiv ℝ V ((0 : OneParticle d) + u • y) y := by
            rw [mul_right_comm, hur, one_mul]
      have h4 : ‖y‖ ^ 2 * u = ‖y‖ := by
        rw [sq, mul_assoc, mul_comm ‖y‖ u, hur, mul_one]
      have h5 : lam * t * ‖y‖ ^ 2 ≤ lam * ‖y‖ := by
        have : t * ‖y‖ ^ 2 ≤ ‖y‖ := by nlinarith
        nlinarith
      have h6 : 0 ≤ Lam * ‖y‖ ^ 2 * t := by positivity
      nlinarith
  set χ : ℝ → ℝ := fun t => V ((0 : OneParticle d) + t • y) - lam / 2 * ‖y‖ ^ 2 * t ^ 2
    + (C₀ + Lam) * ‖y‖ * t
  have hχ : ∀ t, HasDerivAt χ (fderiv ℝ V ((0 : OneParticle d) + t • y) y
      - lam / 2 * ‖y‖ ^ 2 * (2 * t) + (C₀ + Lam) * ‖y‖) t := by
    intro t
    have h1 := hasDerivAt_line hV 0 y t
    have h3 := (hasDerivAt_pow 2 t).const_mul (lam / 2 * ‖y‖ ^ 2)
    have h4 := (hasDerivAt_id t).const_mul ((C₀ + Lam) * ‖y‖)
    exact ((h1.sub h3).add h4).congr_deriv (by norm_num)
  have hmono : MonotoneOn χ (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hχ t).continuousAt.continuousWithinAt)
      (fun t _ => (hχ t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hχ t).deriv]
    have := hrd t ht.1
    nlinarith
  have := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [χ, zero_smul, add_zero, one_smul, zero_add, mul_zero, mul_one, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  linarith

/-- The uniform lower bound `inf V ≥ −A₁`, `A₁ = (C₀+Λ)²/(2λ)`, when `V(0) = 0`. -/
noncomputable def wellA1 (lam Lam C₀ : ℝ) : ℝ := (C₀ + Lam) ^ 2 / (2 * lam)

lemma neg_wellA1_le (hV : ContDiff ℝ ∞ V) {lam Lam C₀ : ℝ} (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) (hC₀ : 0 ≤ C₀)
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2)
    (hrad : ∀ x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient V x⟫) (h0 : V 0 = 0) (y : OneParticle d) :
    -wellA1 lam Lam C₀ ≤ V y := by
  have h := ray_lower_bound hV hlam.le hLam hC₀ hH hrad y
  rw [h0] at h
  have hsq : 0 ≤ (lam * ‖y‖ - (C₀ + Lam)) ^ 2 := sq_nonneg _
  have : -wellA1 lam Lam C₀ ≤ lam / 2 * ‖y‖ ^ 2 - (C₀ + Lam) * ‖y‖ := by
    unfold wellA1
    rw [neg_le_iff_add_nonneg]
    have e : lam / 2 * ‖y‖ ^ 2 - (C₀ + Lam) * ‖y‖ + (C₀ + Lam) ^ 2 / (2 * lam)
        = (lam * ‖y‖ - (C₀ + Lam)) ^ 2 / (2 * lam) := by
      field_simp; ring
    rw [e]; positivity
  linarith

/-- One-step descent: `|∇V(x)|² ≤ 2Λ (V(x) − V(x − Λ⁻¹∇V(x)))`. -/
lemma sq_norm_gradient_le (hV : ContDiff ℝ ∞ V) {Lam : ℝ} (hLam : 0 < Lam)
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2) (x : OneParticle d) :
    ‖gradient V x‖ ^ 2 ≤ 2 * Lam * (V x - V (x + (-Lam⁻¹) • gradient V x)) := by
  have h := le_add_fderiv_add_sq hV hH x ((-Lam⁻¹) • gradient V x)
  rw [fderiv_apply_eq_inner_gradient, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  have e : Lam / 2 * ((-Lam⁻¹) ^ 2 * ‖gradient V x‖ ^ 2) = Lam⁻¹ / 2 * ‖gradient V x‖ ^ 2 := by
    field_simp
  rw [e] at h
  have h2 : Lam⁻¹ / 2 * ‖gradient V x‖ ^ 2 ≤ V x - V (x + (-Lam⁻¹) • gradient V x) := by
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * Lam)
  have e2 : 2 * Lam * (Lam⁻¹ / 2 * ‖gradient V x‖ ^ 2) = ‖gradient V x‖ ^ 2 := by
    field_simp
  linarith

/-- `eq:wellbounds`, upper part: `V(x) ≤ G|x| + Λ|x|²/2` with `G = (2ΛA₁)^{1/2}`. -/
lemma le_quadratic (hV : ContDiff ℝ ∞ V) {lam Lam C₀ : ℝ} (hlam : 0 < lam)
    (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2)
    (hrad : ∀ x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient V x⟫) (h0 : V 0 = 0) (x : OneParticle d) :
    V x ≤ Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * ‖x‖ + Lam / 2 * ‖x‖ ^ 2 := by
  have hlow := neg_wellA1_le hV hlam hLam.le hC₀ hH hrad h0
  have hg0 : ‖gradient V 0‖ ≤ Real.sqrt (2 * Lam * wellA1 lam Lam C₀) := by
    have h := sq_norm_gradient_le hV hLam hH 0
    have h' := hlow ((0 : OneParticle d) + (-Lam⁻¹) • gradient V 0)
    rw [h0] at h
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have h := le_add_fderiv_add_sq hV hH 0 x
  rw [zero_add, h0, fderiv_apply_eq_inner_gradient] at h
  have hi : ⟪gradient V 0, x⟫ ≤ Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * ‖x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg0 (norm_nonneg _))
  linarith

/-- The linear gradient constant `L` of `eq:wellbounds`, depending only on `λ, Λ, C₀`. -/
noncomputable def wellGradConst (lam Lam C₀ : ℝ) : ℝ :=
  Real.sqrt (2 * Lam * (Real.sqrt (2 * Lam * wellA1 lam Lam C₀) + Lam + wellA1 lam Lam C₀))

/-- `eq:wellbounds`, gradient part: `|∇V(x)| ≤ L⟨x⟩`. -/
lemma norm_gradient_le (hV : ContDiff ℝ ∞ V) {lam Lam C₀ : ℝ} (hlam : 0 < lam)
    (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2)
    (hrad : ∀ x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient V x⟫) (h0 : V 0 = 0) (x : OneParticle d) :
    ‖gradient V x‖ ≤ wellGradConst lam Lam C₀ * bracket x := by
  set A := wellA1 lam Lam C₀
  have hA : 0 ≤ A := by unfold A wellA1; positivity
  have hlow := neg_wellA1_le hV hlam hLam.le hC₀ hH hrad h0
  -- gradient at the origin
  have hg0 : ‖gradient V 0‖ ≤ Real.sqrt (2 * Lam * A) := by
    have h := sq_norm_gradient_le hV hLam hH 0
    have h' := hlow ((0 : OneParticle d) + (-Lam⁻¹) • gradient V 0)
    rw [h0] at h
    apply Real.le_sqrt_of_sq_le
    nlinarith
  -- quadratic upper bound for `V`
  have hup : V x ≤ Real.sqrt (2 * Lam * A) * ‖x‖ + Lam / 2 * ‖x‖ ^ 2 := by
    have h := le_add_fderiv_add_sq hV hH 0 x
    rw [zero_add, h0, fderiv_apply_eq_inner_gradient] at h
    have hi : ⟪gradient V 0, x⟫ ≤ Real.sqrt (2 * Lam * A) * ‖x‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg0 (norm_nonneg _))
    linarith
  have hgx := sq_norm_gradient_le hV hLam hH x
  have hlx := hlow (x + (-Lam⁻¹) • gradient V x)
  set G := Real.sqrt (2 * Lam * A)
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hxle : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  have hsq : ‖gradient V x‖ ^ 2 ≤ (2 * Lam * (G + Lam + A)) * (1 + ‖x‖ ^ 2) := by
    have h1 : ‖gradient V x‖ ^ 2 ≤ 2 * Lam * (G * ‖x‖ + Lam / 2 * ‖x‖ ^ 2 + A) := by
      nlinarith
    have h2 : G * ‖x‖ + Lam / 2 * ‖x‖ ^ 2 + A ≤ (G + Lam + A) * (1 + ‖x‖ ^ 2) := by
      nlinarith [sq_nonneg ‖x‖, mul_le_mul_of_nonneg_left hxle hG]
    nlinarith
  have hbr : bracket x ^ 2 = 1 + ‖x‖ ^ 2 := by
    unfold bracket; rw [Real.sq_sqrt (by positivity)]
  have hL : wellGradConst lam Lam C₀ ^ 2 = 2 * Lam * (G + Lam + A) := by
    unfold wellGradConst; rw [Real.sq_sqrt (by positivity)]
  have hM : 0 ≤ wellGradConst lam Lam C₀ * bracket x :=
    mul_nonneg (Real.sqrt_nonneg _) (bracket_pos x).le
  have hfin : ‖gradient V x‖ ^ 2 ≤ (wellGradConst lam Lam C₀ * bracket x) ^ 2 := by
    rw [mul_pow, hL, hbr]; exact hsq
  nlinarith [norm_nonneg (gradient V x)]

/-- `eq:wellbounds`, outward-drift part: `∇V·∇⟨x⟩ ≥ λ⟨x⟩ − (λ + C₀)`. -/
lemma drift_lower (V : OneParticle d → ℝ) {lam C₀ : ℝ} (hlam : 0 ≤ lam) (hC₀ : 0 ≤ C₀)
    (hrad : ∀ x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient V x⟫) (x : OneParticle d) :
    lam * bracket x - (lam + C₀) ≤ ⟪gradient V x, gradient (bracket (d := d)) x⟫ := by
  rw [gradient_bracket, real_inner_smul_right, real_inner_comm]
  have hb := bracket_pos x
  have hb1 := one_le_bracket x
  have hbr : bracket x ^ 2 = 1 + ‖x‖ ^ 2 := by
    unfold bracket; rw [Real.sq_sqrt (by positivity)]
  have h := hrad x
  rw [le_inv_mul_iff₀ hb]
  nlinarith

/-- **Smooth `eq:wellbounds`**: the hypotheses of `th:whole` (centred, smooth, `V(0)=0`) give
the standing hypotheses `SmoothWell` of `prop:whole-tail`, with constants
`(λ, λ + C₀, max Λ L)` depending only on `λ, Λ, C₀`. -/
theorem smoothWell_of_wellAssumptions (hV : ContDiff ℝ ∞ V) {lam Lam C₀ : ℝ} (hlam : 0 < lam)
    (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    (hH : ∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2)
    (hrad : ∀ x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient V x⟫) (h0 : V 0 = 0) :
    SmoothWell d lam (lam + C₀) (max Lam (wellGradConst lam Lam C₀)) V := by
  refine ⟨hV, drift_lower V hlam.le hC₀ hrad, fun x => ?_, fun x u => ?_⟩
  · exact (norm_gradient_le hV hlam hLam hC₀ hH hrad h0 x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (bracket_pos x).le)
  · exact (hH x u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end RieszPoincare.EuclidMacro
