import RieszPoincare.Providers.EuclidLimFirst.DivBound
import Mathlib.Analysis.ODE.Gronwall

/-!
# `pr:macroeu#beta-zero-density`, step 2: translation quasi-invariance (source L2794–L2803)

From `|∫ div v dμ| ≤ K_R ∫ |v| dμ` for all smooth `v` supported in `B_R` with `|v| ≤ 1`, the
translates of `μ` are comparable: `∫ φ(x+e) dμ ≤ e^{K} ∫ φ dμ` (Grönwall along `τ ↦ ∫ φ(x+τe) dμ`,
whose derivative is `∫ div(φ(·+τe) e) dμ`).

Route deviation: the source mollifies `μ` and integrates `|∇ρ_ε| ≤ Cρ_ε` along segments; here the
same differential inequality is integrated along translations instead.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore

variable {d : ℕ}


lemma divergence_smul_const {φ : (OneParticle d) → ℝ} (hφ : Differentiable ℝ φ) (e : (OneParticle d)) (x : (OneParticle d)) :
    divergence (fun y => φ y • e) x = fderiv ℝ φ x e := by
  have h : HasFDerivAt (fun y => φ y • e) ((fderiv ℝ φ x).smulRight e) x :=
    (hφ x).hasFDerivAt.smul_const e
  unfold divergence
  rw [h.fderiv, RieszPoincare.EuclidIBP.clm_apply_eq_sum (fderiv ℝ φ x) e]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ContinuousLinearMap.smulRight_apply, real_inner_smul_left,
    EuclideanSpace.inner_single_right]
  simp [mul_comm]

lemma tsupport_shift_subset {φ : (OneParticle d) → ℝ} {R : ℝ} (hφR : tsupport φ ⊆ closedBall (0 : (OneParticle d)) R)
    {h : (OneParticle d)} : tsupport (fun x => φ (x + h)) ⊆ closedBall (0 : (OneParticle d)) (R + ‖h‖) := by
  have hcl : IsClosed ((fun x => x + h) ⁻¹' tsupport φ) :=
    (isClosed_tsupport φ).preimage (continuous_id.add continuous_const)
  refine (closure_minimal (show Function.support (fun x => φ (x + h)) ⊆
    (fun x => x + h) ⁻¹' tsupport φ from fun x hx => subset_tsupport φ hx) hcl).trans
    fun x hx => ?_
  have := hφR hx
  simp only [mem_closedBall, dist_zero_right] at this ⊢
  calc ‖x‖ = ‖(x + h) - h‖ := by simp
    _ ≤ ‖x + h‖ + ‖h‖ := norm_sub_le _ _
    _ ≤ R + ‖h‖ := by linarith

variable {μ : Measure (OneParticle d)} [IsProbabilityMeasure μ] {K : ℕ → ℝ}

/-- Grönwall along translations. -/
lemma integral_translate_le (hK : ∀ R, 0 ≤ K R)
    (hdiv : ∀ (R : ℕ) (v : (OneParticle d) → (OneParticle d)), ContDiff ℝ ∞ v → tsupport v ⊆ closedBall (0 : (OneParticle d)) R →
      (∀ x, ‖v x‖ ≤ 1) → |∫ x, divergence v x ∂μ| ≤ K R * ∫ x, ‖v x‖ ∂μ)
    {φ : (OneParticle d) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) {R : ℕ}
    (hφR : tsupport φ ⊆ closedBall (0 : (OneParticle d)) R) {e : (OneParticle d)} (he : ‖e‖ ≤ 1) :
    ∫ x, φ (x + e) ∂μ ≤ Real.exp (K (R + 1)) * ∫ x, φ x ∂μ := by
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall (0 : (OneParticle d)) R).of_isClosed_subset (isClosed_tsupport _) hφR
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  obtain ⟨Cd, hCd⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hφc.fderiv (𝕜 := ℝ))
  set F : ℝ → ℝ := fun τ : ℝ => ∫ x, φ (x + τ • e) ∂μ with hFdef
  set F' : ℝ → ℝ := fun τ : ℝ => ∫ x, fderiv ℝ φ (x + τ • e) e ∂μ with hF'def
  have hFm : ∀ τ : ℝ, Integrable (fun x => φ (x + τ • e)) μ := fun τ =>
    Integrable.of_bound (hφ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hφ0 _)]; exact hφ1 _)
  have hline : ∀ (x : (OneParticle d)) (τ : ℝ), HasDerivAt (fun τ : ℝ => φ (x + τ • e)) (fderiv ℝ φ (x + τ • e) e) τ := by
    intro x τ
    have hl : HasDerivAt (fun τ : ℝ => x + τ • e) e τ := by
      simpa using ((hasDerivAt_id τ).smul_const e).const_add x
    exact (hφd _).hasFDerivAt.comp_hasDerivAt τ hl
  have hderiv : ∀ τ : ℝ, HasDerivAt F (F' τ) τ := by
    intro τ
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (bound := fun _ => Cd * 1)
      univ_mem (Eventually.of_forall fun τ' => (hFm τ').aestronglyMeasurable) (hFm τ)
      (((hφ.continuous_fderiv (by simp)).comp (continuous_id.add continuous_const)).clm_apply
        continuous_const).aestronglyMeasurable
      (Eventually.of_forall fun x τ' _ => ?_) (integrable_const _)
      (Eventually.of_forall fun x τ' _ => hline x τ')).2
    exact ((fderiv ℝ φ (x + τ' • e)).le_opNorm e).trans
      (mul_le_mul (hCd _) he (norm_nonneg _) ((norm_nonneg _).trans (hCd 0)))
  have hF0 : ∀ τ : ℝ, 0 ≤ F τ := fun τ => integral_nonneg fun x => hφ0 _
  -- the differential inequality on `[0,1]`
  have hbound : ∀ τ ∈ Ico (0 : ℝ) 1, ‖F' τ‖ ≤ K (R + 1) * ‖F τ‖ + 0 := by
    intro τ hτ
    set v : (OneParticle d) → (OneParticle d) := fun y => φ (y + τ • e) • e with hvdef
    have hψ : ContDiff ℝ ∞ (fun y => φ (y + τ • e)) := hφ.comp (contDiff_id.add contDiff_const)
    have hv : ContDiff ℝ ∞ v := hψ.smul contDiff_const
    have hvR : tsupport v ⊆ closedBall (0 : (OneParticle d)) ((R + 1 : ℕ) : ℝ) := by
      refine (tsupport_smul_subset_left _ _).trans ((tsupport_shift_subset hφR).trans ?_)
      refine closedBall_subset_closedBall ?_
      have : ‖τ • e‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hτ.1]
        exact mul_le_one₀ hτ.2.le (norm_nonneg _) he
      push_cast; linarith
    have hv1 : ∀ x, ‖v x‖ ≤ 1 := fun x => by
      rw [hvdef, norm_smul, Real.norm_of_nonneg (hφ0 _)]
      exact mul_le_one₀ (hφ1 _) (norm_nonneg _) he
    have hdv : ∀ x, divergence v x = fderiv ℝ φ (x + τ • e) e := by
      intro x
      rw [hvdef, divergence_smul_const (hψ.differentiable (by simp)) e x]
      have hcomp : HasFDerivAt (fun y => φ (y + τ • e)) (fderiv ℝ φ (x + τ • e)) x := by
        have := (hφd (x + τ • e)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).add_const (τ • e))
        simpa [Function.comp_def] using this
      rw [hcomp.fderiv]
    have hint := hdiv (R + 1) v hv hvR hv1
    simp only [hdv] at hint
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (hF0 τ), add_zero]
    refine hint.trans (mul_le_mul_of_nonneg_left ?_ (hK _))
    refine integral_mono (Integrable.of_bound hv.continuous.norm.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [norm_norm]; exact hv1 x)) (hFm τ) fun x => ?_
    simp only [hvdef, norm_smul, Real.norm_of_nonneg (hφ0 _)]
    exact mul_le_of_le_one_right (hφ0 _) he
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := F) (f' := F') (δ := F 0)
    (K := K (R + 1)) (ε := 0) (a := 0) (b := 1)
    (fun τ _ => (hderiv τ).continuousAt.continuousWithinAt)
    (fun τ _ => (hderiv τ).hasDerivWithinAt) (by rw [Real.norm_of_nonneg (hF0 0)]) hbound
    1 ⟨zero_le_one, le_rfl⟩
  rw [gronwallBound_ε0, Real.norm_of_nonneg (hF0 1), sub_zero, mul_one] at hgr
  have h1 : F 1 = ∫ x, φ (x + e) ∂μ := by simp [hFdef]
  have h0 : F 0 = ∫ x, φ x ∂μ := by simp [hFdef]
  rw [← h1, ← h0, mul_comm]
  exact hgr

/-- Reverse comparison. -/
lemma integral_le_translate (hK : ∀ R, 0 ≤ K R)
    (hdiv : ∀ (R : ℕ) (v : (OneParticle d) → (OneParticle d)), ContDiff ℝ ∞ v → tsupport v ⊆ closedBall (0 : (OneParticle d)) R →
      (∀ x, ‖v x‖ ≤ 1) → |∫ x, divergence v x ∂μ| ≤ K R * ∫ x, ‖v x‖ ∂μ)
    {φ : (OneParticle d) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) {R : ℕ}
    (hφR : tsupport φ ⊆ closedBall (0 : (OneParticle d)) R) {h : (OneParticle d)} (hh : ‖h‖ ≤ 1) :
    ∫ x, φ x ∂μ ≤ Real.exp (K (R + 2)) * ∫ x, φ (x + h) ∂μ := by
  have hψR : tsupport (fun x => φ (x + h)) ⊆ closedBall (0 : (OneParticle d)) ((R + 1 : ℕ) : ℝ) := by
    refine (tsupport_shift_subset hφR).trans (closedBall_subset_closedBall ?_)
    push_cast; linarith
  have := integral_translate_le hK hdiv (hφ.comp (contDiff_id.add contDiff_const))
    (fun x => hφ0 _) (fun x => hφ1 _) hψR (e := -h) (by rwa [norm_neg])
  simp only [Function.comp_apply, id_eq, neg_add_cancel_right] at this
  have e : R + 1 + 1 = R + 2 := by omega
  rw [e] at this
  exact this

end RieszPoincare.EuclidLimFirst
