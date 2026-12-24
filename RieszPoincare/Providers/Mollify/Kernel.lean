module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

set_option autoImplicit false

/-!
# Euclidean mollification with a nonnegative approximate identity

Node `thm:scoreextension#mollification` (source L1567–L1576), Euclidean part.  For a smooth,
compactly supported, nonnegative `ψ` with `∫ ψ = 1` supported in `‖t‖ ≤ r`, the mollification
`moll ψ g = ψ ⋆ g`, `x ↦ ∫ ψ(t) g(x - t) dt`:

* is `C^∞` (`contDiff_moll`);
* preserves a Lipschitz constant (`lipschitz_moll`) and is uniformly `K r`-close to a
  `K`-Lipschitz `g` (`abs_moll_sub_le`);
* turns the distributional bounds `Δ g ≥ -κ` and `D² g ≤ κ I` (tested against nonnegative
  `C_c^∞` functions, in the encoding of the frozen `thm_scoreextension_DRAFT`) into the same
  POINTWISE bounds for the smooth `moll ψ g` (`trace_moll_ge`, `hess_moll_le`), with the same `κ`;
* preserves the `α`-Hölder seminorm bound of the gradient (`holder_moll`), with the same constant.
-/

open MeasureTheory Filter Topology Metric
open scoped ContDiff NNReal Convolution

namespace RieszPoincare.Providers.Mollify

section Kernel

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Mollification `x ↦ ∫ ψ(t) g(x - t) dt` (the Mathlib convolution `ψ ⋆ g`). -/
noncomputable def moll (ψ g : E → ℝ) : E → ℝ :=
  ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] g

theorem moll_apply (ψ g : E → ℝ) (x : E) : moll ψ g x = ∫ t, ψ t * g (x - t) := rfl

/-- A nonnegative smooth approximate identity at scale `r`. -/
structure IsMollifier (ψ : E → ℝ) (r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  nonneg : ∀ x, 0 ≤ ψ x
  integral_one : ∫ x, ψ x = 1
  support_le : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ r

variable {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ}

theorem IsMollifier.continuous (h : IsMollifier ψ r) : Continuous ψ := h.smooth.continuous

theorem IsMollifier.integrable (h : IsMollifier ψ r) : Integrable ψ :=
  h.continuous.integrable_of_hasCompactSupport h.compact

theorem integrable_mul_comp_sub {ψ g : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hg : Continuous g) (x : E) : Integrable (fun t => ψ t * g (x - t)) :=
  (hψ.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    hψc.mul_right

theorem moll_zero (ψ : E → ℝ) : moll ψ (0 : E → ℝ) = 0 := by
  funext x
  simp [moll_apply]

/-! ### Smoothness, Lipschitz bound, uniform closeness -/

theorem contDiff_moll (h : IsMollifier ψ r) {g : E → ℝ} (hg : Continuous g) :
    ContDiff ℝ ∞ (moll ψ g) :=
  h.compact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) h.smooth
    hg.locallyIntegrable

theorem lipschitz_moll (h : IsMollifier ψ r) {K : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith K g) :
    LipschitzWith K (moll ψ g) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hc := hg.continuous
  rw [Real.dist_eq, moll_apply, moll_apply,
    ← integral_sub (integrable_mul_comp_sub h.continuous h.compact hc x)
      (integrable_mul_comp_sub h.continuous h.compact hc y)]
  calc |∫ t, (ψ t * g (x - t) - ψ t * g (y - t))| ≤ ∫ t, ψ t * (K * dist x y) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (h.integrable.mul_const _) (ae_of_all _ fun t => ?_)
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (h.nonneg t)]
        refine mul_le_mul_of_nonneg_left ?_ (h.nonneg t)
        have := hg.dist_le_mul (x - t) (y - t)
        rwa [Real.dist_eq, dist_sub_right] at this
    _ = K * dist x y := by rw [integral_mul_const, h.integral_one, one_mul]

theorem abs_moll_sub_le (h : IsMollifier ψ r) {K : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith K g)
    (x : E) : |moll ψ g x - g x| ≤ K * r := by
  have hc := hg.continuous
  have heq : moll ψ g x - g x = ∫ t, (ψ t * g (x - t) - ψ t * g x) := by
    rw [integral_sub (integrable_mul_comp_sub h.continuous h.compact hc x)
      (h.integrable.mul_const _), integral_mul_const, h.integral_one, one_mul, moll_apply]
  rw [heq]
  calc |∫ t, (ψ t * g (x - t) - ψ t * g x)| ≤ ∫ t, ψ t * (K * r) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (h.integrable.mul_const _) (ae_of_all _ fun t => ?_)
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (h.nonneg t)]
        by_cases ht : ψ t = 0
        · simp [ht]
        refine mul_le_mul_of_nonneg_left ?_ (h.nonneg t)
        have h1 := hg.dist_le_mul (x - t) x
        rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (h.support_le t ht) K.2)
    _ = K * r := by rw [integral_mul_const, h.integral_one, one_mul]

/-! ### Derivatives of the mollification -/

theorem contDiff_fderiv_apply' {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (w : E) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ φ y w) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fderiv_moll_apply {ψ g : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hg : Continuous g) (x ξ : E) :
    fderiv ℝ (moll ψ g) x ξ = moll (fun t => fderiv ℝ ψ t ξ) g x := by
  have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  unfold moll
  rw [(hψc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) h1
    hg.locallyIntegrable x).fderiv]
  rw [convolution_def, ContinuousLinearMap.integral_apply]
  · rfl
  · exact (hψc.fderiv ℝ).convolutionExists_left _ (hψ.continuous_fderiv (by simp))
      hg.locallyIntegrable x

theorem dir2_moll {ψ g : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hg : Continuous g) (x ξ : E) :
    fderiv ℝ (fun y => fderiv ℝ (moll ψ g) y ξ) x ξ =
      moll (fun t => fderiv ℝ (fun y => fderiv ℝ ψ y ξ) t ξ) g x := by
  have : (fun y => fderiv ℝ (moll ψ g) y ξ) = moll (fun t => fderiv ℝ ψ t ξ) g :=
    funext fun y => fderiv_moll_apply hψ hψc hg y ξ
  rw [this]
  exact fderiv_moll_apply (contDiff_fderiv_apply' hψ ξ) (hψc.fderiv_apply (𝕜 := ℝ) ξ) hg x ξ

theorem fderiv_fderiv_apply {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x v w : E) :
    fderiv ℝ (fderiv ℝ u) x v w = fderiv ℝ (fun y => fderiv ℝ u y w) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

theorem moll_eq_swap (ψ g : E → ℝ) (x : E) : moll ψ g x = ∫ y, ψ (x - y) * g y := by
  rw [moll_apply, ← integral_sub_left_eq_self (fun y => ψ (x - y) * g y) volume x]
  simp only [sub_sub_cancel]

theorem fderiv_comp_const_sub_apply {φ : E → ℝ} (hφ : Differentiable ℝ φ) (x y ξ : E) :
    fderiv ℝ (fun z => φ (x - z)) y ξ = -fderiv ℝ φ (x - y) ξ := by
  have h : HasFDerivAt (fun z => φ (x - z))
      ((fderiv ℝ φ (x - y)).comp (-ContinuousLinearMap.id ℝ E)) y :=
    (hφ (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
  rw [h.fderiv]
  simp

theorem dir2_comp_const_sub {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (x y ξ : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => φ (x - w)) z ξ) y ξ =
      fderiv ℝ (fun z => fderiv ℝ φ z ξ) (x - y) ξ := by
  have h1 : (fun z => fderiv ℝ (fun w => φ (x - w)) z ξ) =
      fun z => -(fun t => fderiv ℝ φ t ξ) (x - z) :=
    funext fun z => fderiv_comp_const_sub_apply (hφ.differentiable (by simp)) x z ξ
  rw [h1, fderiv_fun_neg, neg_apply,
    fderiv_comp_const_sub_apply ((contDiff_fderiv_apply' hφ ξ).differentiable (by simp)), neg_neg]

/-! ### Distributional bounds become pointwise bounds after mollification -/

theorem continuous_dir2' {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (ξ : E) :
    Continuous (fun y => fderiv ℝ (fun z => fderiv ℝ φ z ξ) y ξ) :=
  (contDiff_fderiv_apply' (contDiff_fderiv_apply' hφ ξ) ξ).continuous

theorem hasCompactSupport_dir2' {φ : E → ℝ} (hφc : HasCompactSupport φ) (ξ : E) :
    HasCompactSupport (fun y => fderiv ℝ (fun z => fderiv ℝ φ z ξ) y ξ) :=
  (hφc.fderiv_apply (𝕜 := ℝ) ξ).fderiv_apply (𝕜 := ℝ) ξ

/-- The reflected-translated mollifier `y ↦ ψ(x - y)` is an admissible test function. -/
theorem test_of_mollifier (h : IsMollifier ψ r) (x : E) :
    ContDiff ℝ ∞ (fun y => ψ (x - y)) ∧ HasCompactSupport (fun y => ψ (x - y)) ∧
      (∀ y, 0 ≤ ψ (x - y)) ∧ ∫ y, ψ (x - y) = 1 :=
  ⟨h.smooth.comp (contDiff_const.sub contDiff_id),
    h.compact.comp_homeomorph (Homeomorph.subLeft x), fun y => h.nonneg _,
    by rw [integral_sub_left_eq_self (fun t => ψ t) volume x]; exact h.integral_one⟩

/-- Second directional derivative of the mollification as the distributional pairing with the
test function `y ↦ ψ(x - y)`. -/
theorem hess_moll_eq_pairing (h : IsMollifier ψ r) {g : E → ℝ} (hg : Continuous g) (x ξ : E) :
    fderiv ℝ (fderiv ℝ (moll ψ g)) x ξ ξ =
      ∫ y, g y * fderiv ℝ (fun z => fderiv ℝ (fun w => ψ (x - w)) z ξ) y ξ := by
  rw [fderiv_fderiv_apply (contDiff_moll h hg), dir2_moll h.smooth h.compact hg, moll_eq_swap]
  congr 1
  funext y
  rw [mul_comm, dir2_comp_const_sub h.smooth]

/-- **Trace bound.** `Δ g ≥ -κ` in distributions (frozen encoding) gives `Δ (ψ ⋆ g) ≥ -κ`
pointwise. -/
theorem trace_moll_ge (h : IsMollifier ψ r) {g : E → ℝ} (hg : Continuous g) {κ : ℝ}
    (H : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      -κ * ∫ x, φ x ≤ ∫ x, g x *
        ∑ k, fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x
          (EuclideanSpace.single k 1))
    (x : E) :
    -κ ≤ ∑ k, fderiv ℝ (fderiv ℝ (moll ψ g)) x (EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1) := by
  obtain ⟨hφ, hφc, hφ0, hφ1⟩ := test_of_mollifier h x
  have hint : ∀ k : Fin d, Integrable fun y => g y *
      fderiv ℝ (fun z => fderiv ℝ (fun w => ψ (x - w)) z (EuclideanSpace.single k 1)) y
        (EuclideanSpace.single k 1) := fun k =>
    (hg.mul (continuous_dir2' hφ _)).integrable_of_hasCompactSupport
      (hasCompactSupport_dir2' hφc _).mul_left
  have := H _ hφ hφc hφ0
  rw [hφ1, mul_one] at this
  refine this.trans (le_of_eq ?_)
  simp_rw [hess_moll_eq_pairing h hg, Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ => hint k]

/-- **Upper Hessian bound.** `D² g ≤ κ I` in distributions (frozen encoding, every direction)
gives `D² (ψ ⋆ g) ≤ κ I` pointwise. -/
theorem hess_moll_le (h : IsMollifier ψ r) {g : E → ℝ} (hg : Continuous g) {κ : ℝ}
    (H : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) → ∀ ξ : E,
      ∫ x, g x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ κ * ‖ξ‖ ^ 2 * ∫ x, φ x)
    (x ξ : E) : fderiv ℝ (fderiv ℝ (moll ψ g)) x ξ ξ ≤ κ * ‖ξ‖ ^ 2 := by
  obtain ⟨hφ, hφc, hφ0, hφ1⟩ := test_of_mollifier h x
  have := H _ hφ hφc hφ0 ξ
  rw [hφ1, mul_one] at this
  rw [hess_moll_eq_pairing h hg]
  exact this

/-! ### Hölder bound of the gradient -/

theorem continuous_fderiv_of_holder {g : E → ℝ} {L α : ℝ} (hα : 0 < α)
    (hH : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * ‖x - y‖ ^ α) :
    Continuous (fderiv ℝ g) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun y : E => L * ‖y - x‖ ^ α :=
    continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ => Or.inr hα.le)
  have h0 : Tendsto (fun y : E => L * ‖y - x‖ ^ α) (𝓝 x) (𝓝 0) := by
    have := hc.tendsto x
    simpa [Real.zero_rpow hα.ne'] using this
  exact squeeze_zero (fun y => norm_nonneg _) (fun y => hH y x) h0

theorem hasFDerivAt_moll (h : IsMollifier ψ r) {g : E → ℝ} {K : ℝ≥0} (hgL : LipschitzWith K g)
    (hgd : Differentiable ℝ g) (hgc : Continuous (fderiv ℝ g)) (x : E) :
    HasFDerivAt (moll ψ g) (∫ t, ψ t • fderiv ℝ g (x - t)) x := by
  have hmoll : moll ψ g = fun x => ∫ t, ψ t * g (x - t) := funext (moll_apply ψ g)
  rw [hmoll]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y t => ψ t • fderiv ℝ g (y - t)) (bound := fun t => ψ t * K)
    Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun y =>
      (integrable_mul_comp_sub h.continuous h.compact hgL.continuous y).aestronglyMeasurable
  · exact integrable_mul_comp_sub h.continuous h.compact hgL.continuous x
  · exact (h.continuous.smul (hgc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · refine ae_of_all _ fun t y _ => ?_
    rw [norm_smul, Real.norm_of_nonneg (h.nonneg t)]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hgL) (h.nonneg t)
  · exact h.integrable.mul_const _
  · refine ae_of_all _ fun t y _ => ?_
    have := ((hgd (y - t)).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const t)).const_mul (ψ t)
    simpa using this

/-- **Hölder bound.** The `α`-Hölder seminorm bound `L` of `∇g` passes to `∇(ψ ⋆ g)`. -/
theorem holder_moll (h : IsMollifier ψ r) {g : E → ℝ} {K : ℝ≥0} (hgL : LipschitzWith K g)
    (hgd : Differentiable ℝ g) {L α : ℝ} (hα : 0 < α)
    (hH : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * ‖x - y‖ ^ α) (x y : E) :
    ‖fderiv ℝ (moll ψ g) x - fderiv ℝ (moll ψ g) y‖ ≤ L * ‖x - y‖ ^ α := by
  have hgc := continuous_fderiv_of_holder hα hH
  have hi : ∀ z : E, Integrable fun t => ψ t • fderiv ℝ g (z - t) := fun z =>
    (h.continuous.smul (hgc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (h.compact.smul_right)
  rw [(hasFDerivAt_moll h hgL hgd hgc x).fderiv, (hasFDerivAt_moll h hgL hgd hgc y).fderiv,
    ← integral_sub (hi x) (hi y)]
  calc ‖∫ t, (ψ t • fderiv ℝ g (x - t) - ψ t • fderiv ℝ g (y - t))‖
      ≤ ∫ t, ψ t * (L * ‖x - y‖ ^ α) := by
        refine norm_integral_le_of_norm_le (h.integrable.mul_const _) (ae_of_all _ fun t => ?_)
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (h.nonneg t)]
        refine mul_le_mul_of_nonneg_left ?_ (h.nonneg t)
        have := hH (x - t) (y - t)
        rwa [sub_sub_sub_cancel_right] at this
    _ = L * ‖x - y‖ ^ α := by rw [integral_mul_const, h.integral_one, one_mul]

/-! ### The standard mollifiers -/

/-- Scale `1/(n+1)`. -/
noncomputable def mollScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem mollScale_pos (n : ℕ) : 0 < mollScale n := by unfold mollScale; positivity

theorem tendsto_mollScale : Tendsto mollScale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The bump with radii `r/2 < r`, `r = mollScale n`. -/
noncomputable def bumpN (d n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := mollScale n / 2
  rOut := mollScale n
  rIn_pos := by have := mollScale_pos n; positivity
  rIn_lt_rOut := by have := mollScale_pos n; linarith

/-- The standard mollifier at scale `mollScale n`. -/
noncomputable def rhoN (d n : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (bumpN d n).normed volume

theorem isMollifier_rhoN (n : ℕ) : IsMollifier (rhoN d n) (mollScale n) where
  smooth := (bumpN d n).contDiff_normed
  compact := (bumpN d n).hasCompactSupport_normed
  nonneg := (bumpN d n).nonneg_normed
  integral_one := (bumpN d n).integral_normed
  support_le := fun x hx => by
    have : x ∈ Function.support (rhoN d n) := hx
    rw [rhoN, (bumpN d n).support_normed_eq, mem_ball, dist_zero_right] at this
    exact this.le

end Kernel

end RieszPoincare.Providers.Mollify
