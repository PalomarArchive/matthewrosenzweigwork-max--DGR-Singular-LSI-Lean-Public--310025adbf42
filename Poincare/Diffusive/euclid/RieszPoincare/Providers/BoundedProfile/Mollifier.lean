import RieszPoincare.Providers.BoundedProfile.Interfaces
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false

/-!
# Mollification of the log-density (source L3676–L3679)

For a normed bump `ρ` (`ContDiffBump.normed`, support in the ball of radius `rOut`) and a
continuous `b`, `moll φ b = ρ ⋆ b`.  For a globally `L`-Lipschitz `b`:
* `moll φ b` is `C^∞` (`contDiff_moll`) and `L`-Lipschitz (`lipschitzWith_moll`);
* `|moll φ b − b| ≤ L rOut` ("mollification changes `b` uniformly by `O(Lε)`");
* `D²b ≥ −κI` in distributions passes to `moll φ b` (`hessLowerAlt_moll`), and
  `[∇b]_{C^{0,α}} ≤ L` passes to `moll φ b` (`modulusAlt_moll`): "preserves the appropriate
  derivative bounds";
* both alternatives survive subtraction of a constant (`hessLowerAlt_sub_const`,
  `modulusAlt_sub_const`), used for the normalization `∫ e^{b_ε} = 1`.
-/

open MeasureTheory Metric ContinuousLinearMap Filter
open scoped ContDiff Topology

namespace RieszPoincare.Providers.BoundedProfile

variable {d : ℕ}

/-- The mollification `ρ ⋆ b` with `ρ = φ.normed volume`. -/
noncomputable def moll (φ : ContDiffBump (0 : OneParticle d)) (b : OneParticle d → ℝ) :
    OneParticle d → ℝ :=
  convolution (φ.normed volume) b (lsmul ℝ ℝ) volume

theorem moll_apply (φ : ContDiffBump (0 : OneParticle d)) (b : OneParticle d → ℝ)
    (x : OneParticle d) : moll φ b x = ∫ t, φ.normed volume t * b (x - t) := by
  rw [moll, convolution_lsmul]
  rfl

theorem moll_eq (φ : ContDiffBump (0 : OneParticle d)) (b : OneParticle d → ℝ) :
    moll φ b = fun x => ∫ t, φ.normed volume t * b (x - t) :=
  funext (moll_apply φ b)

theorem integrable_kernel_mul (φ : ContDiffBump (0 : OneParticle d)) {g : OneParticle d → ℝ}
    (hg : Continuous g) : Integrable fun t => φ.normed volume t * g t :=
  (φ.continuous_normed.mul hg).integrable_of_hasCompactSupport
    (φ.hasCompactSupport_normed.mul_right (f' := g))

theorem contDiff_moll (φ : ContDiffBump (0 : OneParticle d)) {b : OneParticle d → ℝ}
    (hb : Continuous b) : ContDiff ℝ ∞ (moll φ b) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed
    hb.locallyIntegrable

theorem abs_moll_sub_le (φ : ContDiffBump (0 : OneParticle d)) {L : ℝ} (hL : 0 ≤ L)
    {b : OneParticle d → ℝ} (hLip : LipschitzWith L.toNNReal b) (x : OneParticle d) :
    |moll φ b x - b x| ≤ L * φ.rOut := by
  have hLL : (L.toNNReal : ℝ) = L := Real.coe_toNNReal L hL
  have h := ContDiffBump.dist_normed_convolution_le (μ := volume) (φ := φ) (x₀ := x)
    (ε := L * φ.rOut) hLip.continuous.aestronglyMeasurable (fun y hy => by
      have h1 := hLip.dist_le_mul y x
      rw [hLL] at h1
      rw [mem_ball] at hy
      exact h1.trans (mul_le_mul_of_nonneg_left hy.le hL))
  rw [← Real.dist_eq]
  exact h

theorem lipschitzWith_moll (φ : ContDiffBump (0 : OneParticle d)) {L : ℝ} (hL : 0 ≤ L)
    {b : OneParticle d → ℝ} (hLip : LipschitzWith L.toNNReal b) :
    LipschitzWith L.toNNReal (moll φ b) := by
  have hLL : (L.toNNReal : ℝ) = L := Real.coe_toNNReal L hL
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [hLL, moll_apply, moll_apply, Real.dist_eq]
  have hc : ∀ z : OneParticle d, Continuous fun t => b (z - t) :=
    fun z => hLip.continuous.comp (continuous_const.sub continuous_id)
  rw [← integral_sub (integrable_kernel_mul φ (hc x)) (integrable_kernel_mul φ (hc y))]
  have hbound : ∀ t, ‖φ.normed volume t * b (x - t) - φ.normed volume t * b (y - t)‖ ≤
      φ.normed volume t * (L * dist x y) := by
    intro t
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t)]
    refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
    have h1 := hLip.dist_le_mul (x - t) (y - t)
    rw [hLL, dist_sub_right] at h1
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact h1
  have := norm_integral_le_of_norm_le ((φ.integrable_normed (μ := volume)).mul_const
    (L * dist x y)) (Eventually.of_forall hbound)
  rw [integral_mul_const, φ.integral_normed, one_mul] at this
  rw [← Real.norm_eq_abs]
  exact this

/-! ### Alternative (1): the distributional lower Hessian bound -/

/-- The second directional derivative `∂_ξ² ψ`. -/
noncomputable def secondDeriv (ψ : OneParticle d → ℝ) (ξ : OneParticle d) (x : OneParticle d) :
    ℝ :=
  fderiv ℝ (fun y => fderiv ℝ ψ y ξ) x ξ

theorem contDiff_fderiv_apply {ψ : OneParticle d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (ξ : OneParticle d) :
    ContDiff ℝ ∞ fun y => fderiv ℝ ψ y ξ :=
  (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem continuous_secondDeriv {ψ : OneParticle d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (ξ : OneParticle d) : Continuous (secondDeriv ψ ξ) := by
  unfold secondDeriv
  exact ((contDiff_fderiv_apply hψ ξ).continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_secondDeriv {ψ : OneParticle d → ℝ} (hψc : HasCompactSupport ψ)
    (ξ : OneParticle d) : HasCompactSupport (secondDeriv ψ ξ) := by
  unfold secondDeriv
  exact (hψc.fderiv_apply (𝕜 := ℝ) ξ).fderiv_apply (𝕜 := ℝ) ξ

theorem secondDeriv_comp_add_right (ψ : OneParticle d → ℝ) (ξ t x : OneParticle d) :
    secondDeriv (fun y => ψ (y + t)) ξ x = secondDeriv ψ ξ (x + t) := by
  unfold secondDeriv
  have h1 : (fun y => fderiv ℝ (fun z => ψ (z + t)) y ξ) =
      fun y => (fun w => fderiv ℝ ψ w ξ) (y + t) := by
    funext y; rw [fderiv_comp_add_right]
  rw [h1]
  exact congrArg (fun T => T ξ)
    (fderiv_comp_add_right (𝕜 := ℝ) (f := fun w => fderiv ℝ ψ w ξ) (x := x) t)

/-- `∫ ∂_ξ² ψ = 0` for compactly supported smooth `ψ`. -/
theorem integral_secondDeriv_eq_zero {ψ : OneParticle d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (ξ : OneParticle d) : ∫ x, secondDeriv ψ ξ x = 0 := by
  set g : OneParticle d → ℝ := fun y => fderiv ℝ ψ y ξ with hg
  have hgd : ContDiff ℝ ∞ g := contDiff_fderiv_apply hψ ξ
  have hgc : HasCompactSupport g := hψc.fderiv_apply (𝕜 := ℝ) ξ
  have hDi : Integrable (secondDeriv ψ ξ) :=
    (continuous_secondDeriv hψ ξ).integrable_of_hasCompactSupport
      (hasCompactSupport_secondDeriv hψc ξ)
  have hgi : Integrable g := hgd.continuous.integrable_of_hasCompactSupport hgc
  have i1 : Integrable (fun x => fderiv ℝ (fun _ : OneParticle d => (1 : ℝ)) x ξ * g x) := by
    simp
  have i2 : Integrable (fun x => (1 : ℝ) * fderiv ℝ g x ξ) := by
    simp only [one_mul]; exact hDi
  have i3 : Integrable (fun x => (1 : ℝ) * g x) := by simpa using hgi
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : OneParticle d => (1 : ℝ)) (g := g) (v := ξ) i1 i2 i3
    (fun x _ => differentiableAt_const _)
    (fun x _ => (hgd.differentiable (by simp)).differentiableAt)
  simpa [secondDeriv, hg] using h

theorem hessLowerAlt_iff (κ : ℝ) (b : OneParticle d → ℝ) :
    HessLowerAlt κ b ↔ ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ x, 0 ≤ ψ x) → ∀ ξ : OneParticle d,
      -κ * ‖ξ‖ ^ 2 * ∫ x, ψ x ≤ ∫ x, b x * secondDeriv ψ ξ x :=
  Iff.rfl

theorem hessLowerAlt_sub_const {κ : ℝ} {b : OneParticle d → ℝ} (hb : Continuous b)
    (h : HessLowerAlt κ b) (c : ℝ) : HessLowerAlt κ (fun x => b x - c) := by
  rw [hessLowerAlt_iff] at h ⊢
  intro ψ hψ hψc hψ0 ξ
  have hDi : Integrable (secondDeriv ψ ξ) :=
    (continuous_secondDeriv hψ ξ).integrable_of_hasCompactSupport
      (hasCompactSupport_secondDeriv hψc ξ)
  have hbDi : Integrable fun x => b x * secondDeriv ψ ξ x :=
    (hb.mul (continuous_secondDeriv hψ ξ)).integrable_of_hasCompactSupport
      (hasCompactSupport_secondDeriv hψc ξ).mul_left
  have e : (fun x => (b x - c) * secondDeriv ψ ξ x) =
      fun x => b x * secondDeriv ψ ξ x - c * secondDeriv ψ ξ x := by
    funext x; ring
  rw [e, integral_sub hbDi (hDi.const_mul c), integral_const_mul,
    integral_secondDeriv_eq_zero hψ hψc ξ, mul_zero, sub_zero]
  exact h ψ hψ hψc hψ0 ξ

/-- `D²b ≥ −κI` in distributions passes to `ρ ⋆ b` (Fubini and translation invariance). -/
theorem hessLowerAlt_moll (φ : ContDiffBump (0 : OneParticle d)) {κ : ℝ}
    {b : OneParticle d → ℝ} (hb : Continuous b) (h : HessLowerAlt κ b) :
    HessLowerAlt κ (moll φ b) := by
  rw [hessLowerAlt_iff] at h ⊢
  intro ψ hψ hψc hψ0 ξ
  set ρ := φ.normed volume with hρ
  set D := secondDeriv ψ ξ with hD
  have hDc : Continuous D := continuous_secondDeriv hψ ξ
  have hDs : HasCompactSupport D := hasCompactSupport_secondDeriv hψc ξ
  -- the integrand on the product
  set F : OneParticle d → OneParticle d → ℝ := fun x t => ρ t * b (x - t) * D x with hF
  have hFc : Continuous (Function.uncurry F) := by
    simp only [hF]
    exact ((φ.continuous_normed.comp continuous_snd).mul
      (hb.comp (continuous_fst.sub continuous_snd))).mul (hDc.comp continuous_fst)
  have hFs : HasCompactSupport (Function.uncurry F) := by
    refine HasCompactSupport.intro
      (hDs.isCompact.prod (φ.hasCompactSupport_normed (μ := volume)).isCompact) ?_
    rintro ⟨x, t⟩ hxt
    simp only [Set.mem_prod, not_and_or] at hxt
    simp only [hF, Function.uncurry_apply_pair]
    rcases hxt with hx | ht
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    · have h0 : ρ t = 0 := image_eq_zero_of_notMem_tsupport ht
      rw [h0, zero_mul, zero_mul]
  have hFi : Integrable (Function.uncurry F) ((volume : Measure (OneParticle d)).prod volume) :=
    hFc.integrable_of_hasCompactSupport (μ := (volume : Measure (OneParticle d)).prod volume) hFs
  -- rewrite the left side as a double integral and swap
  have hL : ∫ x, moll φ b x * D x = ∫ t, ∫ x, F x t := by
    rw [← integral_integral_swap hFi]
    congr 1; funext x
    rw [moll_apply, ← integral_mul_const]
  -- the inner integral is a translate of the hypothesis
  set c := -κ * ‖ξ‖ ^ 2 * ∫ x, ψ x with hc
  have hinner : ∀ t, ρ t * c ≤ ∫ x, F x t := by
    intro t
    have e1 : ∫ x, F x t = ρ t * ∫ y, b y * D (y + t) := by
      simp only [hF]
      have := integral_add_right_eq_self (μ := volume) (fun x => ρ t * b (x - t) * D x) t
      simp only [add_sub_cancel_right] at this
      rw [← this, ← integral_const_mul]
      congr 1; funext x; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
    have hψt : ContDiff ℝ ∞ fun y => ψ (y + t) := hψ.comp (contDiff_id.add contDiff_const)
    have hψtc : HasCompactSupport fun y => ψ (y + t) :=
      hψc.comp_homeomorph (Homeomorph.addRight t)
    have h1 := h (fun y => ψ (y + t)) hψt hψtc (fun y => hψ0 _) ξ
    rw [integral_add_right_eq_self (μ := volume) ψ t] at h1
    simp only [secondDeriv_comp_add_right] at h1
    exact h1
  have hint2 : Integrable fun t => ∫ x, F x t := by
    have := (hFi.swap).integral_prod_left
    simpa [Function.uncurry] using this
  rw [hL]
  calc c = ∫ t, ρ t * c := by rw [integral_mul_const, φ.integral_normed, one_mul]
    _ ≤ ∫ t, ∫ x, F x t :=
        integral_mono ((φ.integrable_normed (μ := volume)).mul_const c) hint2 hinner

/-! ### Alternative (2): the gradient modulus -/

theorem modulusAlt_sub_const {s L α : ℝ} {b : OneParticle d → ℝ} (h : ModulusAlt s L α b)
    (c : ℝ) : ModulusAlt s L α (fun x => b x - c) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, h1, h2, fun hα => ?_⟩
  obtain ⟨hd, hH⟩ := h3 hα
  have hf : fderiv ℝ (fun x => b x - c) = fderiv ℝ b := funext fun x => fderiv_sub_const c
  refine ⟨hd.sub_const c, fun x y => ?_⟩
  rw [hf]
  exact hH x y

/-- The derivative of `ρ ⋆ b` is `ρ ⋆ ∇b` for a differentiable Lipschitz `b`. -/
theorem hasFDerivAt_moll (φ : ContDiffBump (0 : OneParticle d)) {L : ℝ} (hL : 0 ≤ L)
    {b : OneParticle d → ℝ} (hLip : LipschitzWith L.toNNReal b) (hdiff : Differentiable ℝ b)
    (x₀ : OneParticle d) :
    HasFDerivAt (moll φ b) (∫ t, φ.normed volume t • fderiv ℝ b (x₀ - t)) x₀ := by
  have hLL : (L.toNNReal : ℝ) = L := Real.coe_toNNReal L hL
  rw [moll_eq]
  have hmeasD : ∀ x : OneParticle d,
      AEStronglyMeasurable (fun t => φ.normed volume t • fderiv ℝ b (x - t)) volume := by
    intro x
    exact (φ.continuous_normed.aestronglyMeasurable).smul
      (((measurable_fderiv ℝ b).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
    (F := fun x t => φ.normed volume t * b (x - t))
    (F' := fun x t => φ.normed volume t • fderiv ℝ b (x - t))
    (bound := fun t => φ.normed volume t * L) Filter.univ_mem
    (Eventually.of_forall fun x => (integrable_kernel_mul φ
      (hLip.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (integrable_kernel_mul φ (hLip.continuous.comp (continuous_const.sub continuous_id)))
    (hmeasD x₀) (Eventually.of_forall fun (t : OneParticle d) (x : OneParticle d) _ => ?_)
    ((φ.integrable_normed (μ := volume)).mul_const L)
    (Eventually.of_forall fun (t : OneParticle d) (x : OneParticle d) _ => ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t)]
    refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x - t) hLip
    rwa [hLL] at this
  · have h1 : HasFDerivAt (fun y => b (y - t)) (fderiv ℝ b (x - t)) x := by
      have h2 := (hdiff (x - t)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const t)
      simp only [ContinuousLinearMap.comp_id] at h2
      exact h2
    exact h1.const_mul (φ.normed volume t)

theorem modulusAlt_moll (φ : ContDiffBump (0 : OneParticle d)) {s L α : ℝ} (hL : 0 ≤ L)
    {b : OneParticle d → ℝ} (hLip : LipschitzWith L.toNNReal b) (h : ModulusAlt s L α b) :
    ModulusAlt s L α (moll φ b) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, h1, h2, fun hα => ?_⟩
  obtain ⟨hd, hH⟩ := h3 hα
  have hLL : (L.toNNReal : ℝ) = L := Real.coe_toNNReal L hL
  refine ⟨(contDiff_moll φ hLip.continuous).differentiable (by simp), fun x y => ?_⟩
  rw [(hasFDerivAt_moll φ hL hLip hd x).fderiv, (hasFDerivAt_moll φ hL hLip hd y).fderiv]
  have hint : ∀ z : OneParticle d,
      Integrable fun t => φ.normed volume t • fderiv ℝ b (z - t) := by
    intro z
    refine Integrable.mono' ((φ.integrable_normed (μ := volume)).mul_const L)
      ((φ.continuous_normed.aestronglyMeasurable).smul
        (((measurable_fderiv ℝ b).comp (measurable_const.sub measurable_id)).aestronglyMeasurable))
      (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t)]
    refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := z - t) hLip
    rwa [hLL] at this
  rw [← integral_sub (hint x) (hint y)]
  have hbound : ∀ t, ‖φ.normed volume t • fderiv ℝ b (x - t) -
      φ.normed volume t • fderiv ℝ b (y - t)‖ ≤ φ.normed volume t * (L * ‖x - y‖ ^ α) := by
    intro t
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t)]
    refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
    have := hH (x - t) (y - t)
    rwa [sub_sub_sub_cancel_right] at this
  have := norm_integral_le_of_norm_le ((φ.integrable_normed (μ := volume)).mul_const
    (L * ‖x - y‖ ^ α)) (Eventually.of_forall hbound)
  rwa [integral_mul_const, φ.integral_normed, one_mul] at this

end RieszPoincare.Providers.BoundedProfile
