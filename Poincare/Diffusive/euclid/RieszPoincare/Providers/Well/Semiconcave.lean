import Tablet.OneParticle
import RieszPoincare.Providers.Well.Midpoint
set_option autoImplicit false

/-!
# Distributional upper Hessian bound gives semiconcavity

Node `eq:wellbounds#semiconcavity` (source L1942–L1964).  Route: for a smooth bump `ρ` and a
direction `h`, `Ψ(t) = ∫ V(y) ρ(y - x - t h) dy` is `C²` with `Ψ'' ≤ Λ‖h‖²` (hypothesis applied to
the translated bump), so `∫ (Δ²_h V)(x + w) ρ(w) dw ≤ Λ‖h‖²`; continuity of `V` lets the bump
shrink, giving `V(x+h) + V(x-h) - 2V(x) ≤ Λ‖h‖²`, i.e. midpoint concavity of `V - Λ‖x‖²/2`.
(Proof-route deviation: the mollifier is applied to the test function, not to `V`.)
-/

open MeasureTheory Metric Set
open scoped ContDiff

namespace RieszPoincare.Providers.Well

variable {d : ℕ}

theorem hasCompactSupport_translate {χ : OneParticle d → ℝ} (hχ : HasCompactSupport χ)
    (c : OneParticle d) : HasCompactSupport fun y => χ (y + c) :=
  hχ.comp_homeomorph (Homeomorph.addRight c)

theorem integrable_mul_translate {V : OneParticle d → ℝ} (hV : Continuous V)
    {χ : OneParticle d → ℝ} (hχc : Continuous χ) (hχ : HasCompactSupport χ) (c : OneParticle d) :
    Integrable fun y => V y * χ (y + c) :=
  (hV.mul (hχc.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
    (hasCompactSupport_translate hχ c).mul_left

theorem exists_bound_translate {V : OneParticle d → ℝ} (hV : Continuous V)
    {χ : OneParticle d → ℝ} (hχc : Continuous χ) (hχ : HasCompactSupport χ)
    (ξ : OneParticle d) (T : ℝ) :
    ∃ R M : ℝ, ∀ t : ℝ, |t| ≤ T → ∀ y,
      ‖V y * χ (y + t • ξ)‖ ≤ (closedBall (0 : OneParticle d) R).indicator (fun _ => M) y := by
  obtain ⟨Rχ, hRχ⟩ := hχ.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Mχ, hMχ⟩ := hχc.bounded_above_of_compact_support hχ
  set R := Rχ + T * ‖ξ‖
  obtain ⟨MV, hMV⟩ := (isCompact_closedBall (0 : OneParticle d) R).exists_bound_of_continuousOn
    hV.continuousOn
  refine ⟨R, max (MV * Mχ) 0, fun t ht y => ?_⟩
  by_cases hy : χ (y + t • ξ) = 0
  · rw [hy, mul_zero, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _
  have hmem : y + t • ξ ∈ closedBall (0 : OneParticle d) Rχ :=
    hRχ (subset_tsupport _ hy)
  have hyR : y ∈ closedBall (0 : OneParticle d) R := by
    rw [mem_closedBall_zero_iff] at hmem ⊢
    have h1 : ‖y‖ ≤ ‖y + t • ξ‖ + ‖t • ξ‖ := by
      calc ‖y‖ = ‖(y + t • ξ) - t • ξ‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
    have h2 : ‖t • ξ‖ ≤ T * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    linarith
  rw [Set.indicator_of_mem hyR, norm_mul]
  refine le_trans ?_ (le_max_left _ _)
  exact mul_le_mul (hMV y hyR) (hMχ _) (norm_nonneg _) (le_trans (norm_nonneg _) (hMV y hyR))

/-- Differentiation under the integral sign in the translation parameter. -/
theorem hasDerivAt_integral_translate {V : OneParticle d → ℝ} (hV : Continuous V)
    {χ : OneParticle d → ℝ} (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ)
    (ξ : OneParticle d) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ y, V y * χ (y + t • ξ))
      (∫ y, V y * fderiv ℝ χ (y + t₀ • ξ) ξ) t₀ := by
  have hχ1c : Continuous fun z => fderiv ℝ χ z ξ :=
    (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hχ1s : HasCompactSupport fun z => fderiv ℝ χ z ξ :=
    (hχs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : OneParticle d →L[ℝ] ℝ => L ξ) (by simp)
  obtain ⟨R, M, hRM⟩ := exists_bound_translate hV hχ1c hχ1s ξ (|t₀| + 1)
  have hbint : Integrable ((closedBall (0 : OneParticle d) R).indicator (fun _ => M)) :=
    (integrableOn_const (measure_closedBall_lt_top).ne).integrable_indicator
      measurableSet_closedBall
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball t₀ 1)
    (ball_mem_nhds _ one_pos)
    (Filter.Eventually.of_forall fun t =>
      (integrable_mul_translate hV hχ.continuous hχs (t • ξ)).aestronglyMeasurable)
    (integrable_mul_translate hV hχ.continuous hχs (t₀ • ξ))
    (integrable_mul_translate hV hχ1c hχ1s (t₀ • ξ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y t ht => hRM t ?_ y) hbint
    (Filter.Eventually.of_forall fun y t _ => ?_)).2
  · rw [mem_ball, Real.dist_eq] at ht
    have := abs_sub_abs_le_abs_sub t t₀
    linarith
  · have h1 : HasDerivAt (fun t : ℝ => y + t • ξ) ξ t := by
      simpa using ((hasDerivAt_id t).smul_const ξ).const_add y
    have h2 := ((hχ.differentiable one_ne_zero) (y + t • ξ)).hasFDerivAt.comp_hasDerivAt t h1
    exact h2.const_mul (V y)


/-- One-dimensional step: `Ψ'' ≤ C` gives the second-difference bound at `0` with step `1`. -/
theorem second_diff_le_of_deriv2_le {Ψ Ψ1 Ψ2 : ℝ → ℝ} {C : ℝ}
    (h1 : ∀ t, HasDerivAt Ψ (Ψ1 t) t) (h2 : ∀ t, HasDerivAt Ψ1 (Ψ2 t) t)
    (hC : ∀ t, Ψ2 t ≤ C) :
    Ψ 1 + Ψ (-1) - 2 * Ψ 0 ≤ C := by
  set g : ℝ → ℝ := fun t => Ψ t - C / 2 * (t * t) with hgdef
  have hg1 : ∀ t, HasDerivAt g (Ψ1 t - C * t) t := by
    intro t
    exact ((h1 t).sub (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (C / 2))).congr_deriv
      (by simp only [id]; ring)
  have hderiv : deriv g = fun t => Ψ1 t - C * t := funext fun t => (hg1 t).deriv
  have hg2 : ∀ t, HasDerivAt (deriv g) (Ψ2 t - C) t := by
    intro t; rw [hderiv]
    exact ((h2 t).sub ((hasDerivAt_id t).const_mul C)).congr_deriv (by simp)
  have hconc := concaveOn_univ_of_deriv2_nonpos (fun t => (hg1 t).differentiableAt)
    (fun t => (hg2 t).differentiableAt) (fun t => by
      show deriv (deriv g) t ≤ 0
      rw [(hg2 t).deriv]; linarith [hC t])
  have := hconc.2 (mem_univ (1 : ℝ)) (mem_univ (-1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hgdef] at this
  norm_num at this
  linarith

theorem contDiff_infty_fderiv_apply {χ : OneParticle d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (ξ : OneParticle d) : ContDiff ℝ ∞ fun z => fderiv ℝ χ z ξ :=
  (hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hasCompactSupport_fderiv_apply {χ : OneParticle d → ℝ} (hχs : HasCompactSupport χ)
    (ξ : OneParticle d) : HasCompactSupport fun z => fderiv ℝ χ z ξ :=
  (hχs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : OneParticle d →L[ℝ] ℝ => L ξ) (by simp)

/-- The distributional Hessian bound, applied to all translates of one test function, bounds the
second difference of `t ↦ ∫ V(y) χ(y + t ξ) dy`. -/
theorem integral_translate_second_diff_le {V : OneParticle d → ℝ} (hV : Continuous V) {Lam : ℝ}
    (hHess : ∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∀ ξ : OneParticle d,
      ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x)
    {χ : OneParticle d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ)
    (hχ0 : ∀ x, 0 ≤ χ x) (ξ : OneParticle d) :
    (∫ y, V y * χ (y + (1 : ℝ) • ξ)) + (∫ y, V y * χ (y + (-1 : ℝ) • ξ))
      - 2 * ∫ y, V y * χ (y + (0 : ℝ) • ξ) ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, χ x := by
  set χ₁ : OneParticle d → ℝ := fun z => fderiv ℝ χ z ξ with hχ₁
  have hχ₁d : ContDiff ℝ ∞ χ₁ := contDiff_infty_fderiv_apply hχ ξ
  have hχ₁s : HasCompactSupport χ₁ := hasCompactSupport_fderiv_apply hχs ξ
  refine second_diff_le_of_deriv2_le
    (Ψ1 := fun t => ∫ y, V y * χ₁ (y + t • ξ))
    (Ψ2 := fun t => ∫ y, V y * fderiv ℝ χ₁ (y + t • ξ) ξ)
    (fun t => hasDerivAt_integral_translate hV (hχ.of_le (by simp)) hχs ξ t)
    (fun t => hasDerivAt_integral_translate hV (hχ₁d.of_le (by simp)) hχ₁s ξ t)
    (fun t => ?_)
  have hφd : ContDiff ℝ ∞ fun y => χ (y + t • ξ) := hχ.comp (contDiff_id.add contDiff_const)
  have key := hHess (fun y => χ (y + t • ξ)) hφd (hasCompactSupport_translate hχs _)
    (fun x => hχ0 _) ξ
  have e1 : (fun y => fderiv ℝ (fun y => χ (y + t • ξ)) y ξ) = fun y => χ₁ (y + t • ξ) := by
    funext y; rw [fderiv_comp_add_right]
  rw [e1] at key
  simp only [fderiv_comp_add_right] at key
  rwa [integral_add_right_eq_self (fun x => χ x) (t • ξ)] at key

/-- Shrinking a bump: a continuous `F` whose bump averages around `x` are `≤ K` has `F x ≤ K`. -/
theorem le_of_forall_bump {F : OneParticle d → ℝ} (hF : Continuous F) (x : OneParticle d)
    {K : ℝ} (h : ∀ ρ : ContDiffBump (0 : OneParticle d),
      ∫ w, F (x + w) * ρ.normed volume w ≤ K) : F x ≤ K := by
  by_contra hcon
  push Not at hcon
  set η := F x - K
  have hη : 0 < η := by simp only [η]; linarith
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ w : OneParticle d, ‖w‖ < ε → K + η / 2 ≤ F (x + w) := by
    have hc : ContinuousAt (fun w => F (x + w)) 0 :=
      (hF.comp (continuous_const.add continuous_id)).continuousAt
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨ε, hε, hδ⟩ := hc (η / 2) (by linarith)
    refine ⟨ε, hε, fun w hw => ?_⟩
    have h1 := hδ (x := w) (by simpa using hw)
    simp only [add_zero, Real.dist_eq] at h1
    have := (abs_lt.1 h1).1
    simp only [η] at this ⊢
    linarith
  let ρ : ContDiffBump (0 : OneParticle d) := ⟨ε / 2, ε, by linarith, by linarith⟩
  have key := h ρ
  have hint1 : Integrable fun w => F (x + w) * ρ.normed volume w :=
    ((hF.comp (continuous_const.add continuous_id)).mul
      ρ.continuous_normed).integrable_of_hasCompactSupport ρ.hasCompactSupport_normed.mul_left
  have hint2 : Integrable fun w => (K + η / 2) * ρ.normed volume w :=
    ρ.integrable_normed.const_mul _
  have hmono : ∫ w, (K + η / 2) * ρ.normed volume w ≤ ∫ w, F (x + w) * ρ.normed volume w := by
    refine integral_mono hint2 hint1 (fun w => ?_)
    by_cases hw : ‖w‖ < ε
    · exact mul_le_mul_of_nonneg_right (hball w hw) (ρ.nonneg_normed w)
    · have : ρ.normed volume w = 0 := by
        rw [← Function.notMem_support, ρ.support_normed_eq]; simpa using hw
      simp [this]
  rw [integral_const_mul, ρ.integral_normed] at hmono
  linarith


/-- Second-difference form of the Hessian bound: `V(x+h) + V(x-h) - 2V(x) ≤ Λ‖h‖²`. -/
theorem second_diff_le_of_hessian {V : OneParticle d → ℝ} (hV : Continuous V) {Lam : ℝ}
    (hHess : ∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∀ ξ : OneParticle d,
      ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x)
    (x h : OneParticle d) :
    V (x + h) + V (x - h) - 2 * V x ≤ Lam * ‖h‖ ^ 2 := by
  set F : OneParticle d → ℝ := fun z => V (z + h) + V (z - h) - 2 * V z with hFdef
  have hF : Continuous F := by rw [hFdef]; fun_prop
  have := le_of_forall_bump hF x (K := Lam * ‖h‖ ^ 2) (fun ρ => ?_)
  · simpa [hFdef] using this
  set ρn := ρ.normed volume with hρn
  have hI : ∀ c, Integrable fun w => V (c + w) * ρn w := fun c =>
    ((hV.comp (continuous_const.add continuous_id)).mul
      ρ.continuous_normed).integrable_of_hasCompactSupport ρ.hasCompactSupport_normed.mul_left
  have hχ : ContDiff ℝ ∞ (fun z => ρn (z - x)) :=
    ρ.contDiff_normed.comp (contDiff_id.sub contDiff_const)
  have hχs : HasCompactSupport fun z => ρn (z - x) := by
    simpa [sub_eq_add_neg] using hasCompactSupport_translate ρ.hasCompactSupport_normed (-x)
  have key := integral_translate_second_diff_le hV hHess hχ hχs (fun z => ρ.nonneg_normed _) (-h)
  have hshift : ∀ c, ∫ y, V y * ρn (y + c - x) = ∫ w, V (x - c + w) * ρn w := by
    intro c
    calc ∫ y, V y * ρn (y + c - x)
        = ∫ w, V (w + (x - c)) * ρn (w + (x - c) + c - x) :=
          (integral_add_right_eq_self (fun y => V y * ρn (y + c - x)) (x - c)).symm
      _ = ∫ w, V (x - c + w) * ρn w := by
          congr 1; funext w
          rw [show w + (x - c) + c - x = w by abel, add_comm w]
  have hone : ∫ z, ρn (z - x) = 1 := by
    rw [integral_sub_right_eq_self (fun z => ρn z) x, hρn, ρ.integral_normed]
  rw [hone, mul_one, norm_neg] at key
  have h1 := hshift ((1 : ℝ) • -h)
  have h2 := hshift ((-1 : ℝ) • -h)
  have h3 := hshift ((0 : ℝ) • -h)
  rw [h1, h2, h3] at key
  simp only [one_smul, neg_smul, neg_neg, zero_smul, sub_zero, sub_neg_eq_add] at key
  have e : ∫ w, F (x + w) * ρn w = (∫ w, V (x + h + w) * ρn w) + (∫ w, V (x - h + w) * ρn w)
      - 2 * ∫ w, V (x + w) * ρn w := by
    have hA : Integrable (fun w => V (x + h + w) * ρn w + V (x - h + w) * ρn w) :=
      (hI _).add (hI _)
    have hB : Integrable fun w => 2 * (V (x + w) * ρn w) := (hI _).const_mul 2
    rw [← integral_const_mul, ← integral_add (hI _) (hI _), ← integral_sub hA hB]
    congr 1; funext w; simp only [hFdef]
    rw [show x + w + h = x + h + w by abel, show x + w - h = x - h + w by abel]; ring
  rw [e]; exact key

/-- Node `eq:wellbounds#semiconcavity`, main assertion: `x ↦ V x - Λ/2 ‖x‖²` is concave. -/
theorem concaveOn_sub_half_sq_of_hessian {V : OneParticle d → ℝ} (hV : LocallyLipschitz V)
    {Lam : ℝ}
    (hHess : ∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∀ ξ : OneParticle d,
      ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) :
    ConcaveOn ℝ univ (fun x => V x - Lam / 2 * ‖x‖ ^ 2) := by
  refine concaveOn_univ_of_midpoint (by have := hV.continuous; fun_prop) (fun x h => ?_)
  have h1 := second_diff_le_of_hessian hV.continuous hHess x h
  have h2 := norm_add_sq_real x h
  have h3 := norm_sub_sq_real x h
  rw [h2, h3]
  linarith

/-- Node `eq:wellbounds#semiconcavity`, ray consequence (source L1945–L1947): along every unit
direction `θ` (in particular almost every one), `r ↦ φ'(r) - Λ r` is nonincreasing over the
differentiation points of `φ(r) = V(r θ)`. -/
theorem ray_deriv_sub_antitone_of_hessian {V : OneParticle d → ℝ} (hV : LocallyLipschitz V)
    {Lam : ℝ}
    (hHess : ∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∀ ξ : OneParticle d,
      ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x)
    (θ : OneParticle d) (hθ : ‖θ‖ = 1) {r t a b : ℝ} (hrt : r < t)
    (ha : HasDerivAt (fun ρ : ℝ => V (ρ • θ)) a r) (hb : HasDerivAt (fun ρ : ℝ => V (ρ • θ)) b t) :
    b - Lam * t ≤ a - Lam * r := by
  set g : ℝ → ℝ := fun ρ => V (ρ • θ) - Lam / 2 * (ρ * ρ) with hgdef
  have hgc : Continuous g := by have := hV.continuous; rw [hgdef]; fun_prop
  have hconc : ConcaveOn ℝ univ g := by
    refine concaveOn_univ_of_midpoint_real hgc (fun ρ τ => ?_)
    have h1 := second_diff_le_of_hessian hV.continuous hHess (ρ • θ) (τ • θ)
    rw [← add_smul, ← sub_smul, norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs] at h1
    simp only [hgdef]
    nlinarith
  have hga : ∀ {c u : ℝ}, HasDerivAt (fun ρ : ℝ => V (ρ • θ)) c u →
      HasDerivAt g (c - Lam * u) u := fun {c u} hc =>
    (hc.sub (((hasDerivAt_id u).mul (hasDerivAt_id u)).const_mul (Lam / 2))).congr_deriv
      (by simp only [id]; ring)
  have h1 := hconc.le_slope_of_hasDerivAt (mem_univ r) (mem_univ t) hrt (hga hb)
  have h2 := hconc.slope_le_of_hasDerivAt (mem_univ r) (mem_univ t) hrt (hga ha)
  linarith

/-- Node `eq:wellbounds#semiconcavity`, supergradient consequence (source L1976–L1979): at a
differentiation point `x`, `V y ≤ V x + ∇V(x)·(y - x) + Λ/2 ‖y - x‖²`. -/
theorem le_add_inner_gradient_of_hessian {V : OneParticle d → ℝ} (hV : LocallyLipschitz V)
    {Lam : ℝ}
    (hHess : ∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∀ ξ : OneParticle d,
      ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x)
    {x : OneParticle d} (hx : DifferentiableAt ℝ V x) (y : OneParticle d) :
    V y ≤ V x + inner ℝ (gradient V x) (y - x) + Lam / 2 * ‖y - x‖ ^ 2 := by
  set v := y - x
  set g : ℝ → ℝ := fun τ => V (x + τ • v) - Lam / 2 * ‖v‖ ^ 2 * (τ * τ) with hgdef
  have hgc : Continuous g := by have := hV.continuous; rw [hgdef]; fun_prop
  have hconc : ConcaveOn ℝ univ g := by
    refine concaveOn_univ_of_midpoint_real hgc (fun ρ τ => ?_)
    have h1 := second_diff_le_of_hessian hV.continuous hHess (x + ρ • v) (τ • v)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    simp only [hgdef, add_smul, sub_smul, ← add_assoc]
    simp only [sub_eq_add_neg, ← add_assoc] at h1 ⊢
    nlinarith
  have hline : HasDerivAt (fun τ : ℝ => x + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hVd : HasDerivAt (fun τ : ℝ => V (x + τ • v)) (fderiv ℝ V x v) 0 := by
    have hx0 : HasFDerivAt V (fderiv ℝ V x) (x + (0 : ℝ) • v) := by
      simpa using hx.hasFDerivAt
    exact hx0.comp_hasDerivAt (0 : ℝ) hline
  have hg0 : HasDerivAt g (fderiv ℝ V x v - 0) 0 :=
    (hVd.sub (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul
      (Lam / 2 * ‖v‖ ^ 2))).congr_deriv (by simp)
  have hs := hconc.slope_le_of_hasDerivAt (mem_univ 0) (mem_univ 1) one_pos hg0
  rw [slope_def_field] at hs
  simp only [hgdef, zero_smul, add_zero, one_smul, mul_zero, sub_zero, mul_one] at hs
  have hgrad : inner ℝ (gradient V x) v = fderiv ℝ V x v := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  rw [hgrad]
  have hxv : x + v = y := by simp [v]
  rw [hxv] at hs
  linarith

end RieszPoincare.Providers.Well
