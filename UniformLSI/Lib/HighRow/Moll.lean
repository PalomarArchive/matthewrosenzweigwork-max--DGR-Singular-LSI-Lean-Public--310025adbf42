module

public import Mathlib
public import UniformLSI.Lib.Calculus.CoverProj

/-!
# Mollification on the cover

`mollify n V = ψₙ ⋆ V` with a normalized bump `ψₙ` supported in the ball of radius `1/(n+1)`.
For a Lipschitz `V`: `mollify n V` is smooth, `K`-Lipschitz, within `K/(n+1)` of `V`, its
derivative is the mollified line derivative of `V` (Rademacher integration by parts), and its
gradient converges to the gradient of `V` almost everywhere.  Mollification of a lifted labeled
function only depends on the projected configuration.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal ContDiff Convolution

namespace UniformLSI.Lib.HighRow

open UniformLSI ContinuousLinearMap

noncomputable section

variable {d N : ℕ}

/-- Bump functions with `rOut = 1/(n+1)` and `rIn = rOut/2`. -/
def bump (d N n : ℕ) : ContDiffBump (0 : Cover d N) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) h]; linarith

/-- The normalized mollifier. -/
def moll (d N n : ℕ) : Cover d N → ℝ := (bump d N n).normed volume

/-- Mollification of a function on the cover. -/
def mollify (n : ℕ) (V : Cover d N → ℝ) : Cover d N → ℝ :=
  moll d N n ⋆[lsmul ℝ ℝ, volume] V

theorem mollify_apply (n : ℕ) (V : Cover d N → ℝ) (y : Cover d N) :
    mollify n V y = ∫ t, moll d N n t * V (y - t) := rfl

theorem mollify_apply' (n : ℕ) (V : Cover d N → ℝ) (y : Cover d N) :
    mollify n V y = ∫ t, moll d N n (y - t) * V t := by
  rw [mollify, convolution_lsmul_swap]; rfl

theorem moll_nonneg (n : ℕ) (t : Cover d N) : 0 ≤ moll d N n t := (bump d N n).nonneg_normed t

theorem integral_moll (n : ℕ) : ∫ t, moll d N n t = 1 := (bump d N n).integral_normed

theorem continuous_moll (n : ℕ) : Continuous (moll d N n) := (bump d N n).continuous_normed

theorem hasCompactSupport_moll (n : ℕ) : HasCompactSupport (moll d N n) :=
  (bump d N n).hasCompactSupport_normed

theorem integrable_moll_mul (n : ℕ) {W : Cover d N → ℝ} (hW : Continuous W) :
    Integrable (fun t => moll d N n t * W t) := by
  have h : HasCompactSupport (fun t => moll d N n t * W t) := (hasCompactSupport_moll n).mul_right
  exact ((continuous_moll n).mul hW).integrable_of_hasCompactSupport h

theorem contDiff_mollify (n : ℕ) {V : Cover d N → ℝ} (hV : Continuous V) :
    ContDiff ℝ ∞ (mollify n V) :=
  (hasCompactSupport_moll n).contDiff_convolution_left (lsmul ℝ ℝ) (bump d N n).contDiff_normed
    hV.locallyIntegrable

theorem abs_mollify_sub_le (n : ℕ) {V : Cover d N → ℝ} {K : ℝ≥0} (hV : LipschitzWith K V)
    (y : Cover d N) : |mollify n V y - V y| ≤ K * (1 / ((n : ℝ) + 1)) := by
  have h := (bump d N n).dist_normed_convolution_le (μ := volume) (x₀ := y)
    (ε := K * (bump d N n).rOut) hV.continuous.aestronglyMeasurable fun x hx => by
      have h1 := hV.dist_le_mul x y
      have h2 : dist x y < (bump d N n).rOut := hx
      calc dist (V x) (V y) ≤ K * dist x y := h1
        _ ≤ K * (bump d N n).rOut := mul_le_mul_of_nonneg_left h2.le K.2
  rw [Real.dist_eq] at h
  exact h

theorem lipschitz_mollify (n : ℕ) {V : Cover d N → ℝ} {K : ℝ≥0} (hV : LipschitzWith K V) :
    LipschitzWith K (mollify n V) := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  have i1 : Integrable (fun t => moll d N n t * V (y - t)) :=
    integrable_moll_mul n (hV.continuous.comp (continuous_const.sub continuous_id))
  have i2 : Integrable (fun t => moll d N n t * V (y' - t)) :=
    integrable_moll_mul n (hV.continuous.comp (continuous_const.sub continuous_id))
  have i3 : Integrable (fun t => moll d N n t * (K * dist y y')) :=
    integrable_moll_mul n continuous_const
  rw [Real.dist_eq, mollify_apply, mollify_apply, ← integral_sub i1 i2]
  calc |∫ t, (moll d N n t * V (y - t) - moll d N n t * V (y' - t))|
      ≤ ∫ t, |moll d N n t * V (y - t) - moll d N n t * V (y' - t)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t, moll d N n t * (K * dist y y') := by
        refine integral_mono (i1.sub i2).abs i3 fun t => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (moll_nonneg n t)]
        refine mul_le_mul_of_nonneg_left ?_ (moll_nonneg n t)
        have := hV.dist_le_mul (y - t) (y' - t)
        rw [Real.dist_eq, dist_sub_right] at this
        exact this
    _ = K * dist y y' := by rw [integral_mul_const, integral_moll, one_mul]

/-- Coordinates of the gradient on the cover are directional derivatives. -/
theorem gradient_apply_single (F : Cover d N → ℝ) (y : Cover d N) (c : Fin N × Fin d) :
    (gradient F y) c = fderiv ℝ F y (EuclideanSpace.single c 1) := by
  have h1 : inner ℝ (gradient F y) (EuclideanSpace.single c (1 : ℝ)) =
      fderiv ℝ F y (EuclideanSpace.single c 1) := by
    unfold gradient
    exact InnerProductSpace.toDual_symm_apply
  rw [EuclideanSpace.inner_single_right] at h1
  simpa using h1

/-- **Derivative of a mollification** (integration by parts for Lipschitz functions). -/
theorem fderiv_mollify_apply (n : ℕ) {V : Cover d N → ℝ} {K : ℝ≥0} (hV : LipschitzWith K V)
    (y e : Cover d N) :
    fderiv ℝ (mollify n V) y e = ∫ t, moll d N n (y - t) * lineDeriv ℝ V t e := by
  have hc1 : ContDiff ℝ 1 (moll d N n) := (bump d N n).contDiff_normed
  have hd := (hasCompactSupport_moll n).hasFDerivAt_convolution_left (lsmul ℝ ℝ) hc1
    hV.continuous.locallyIntegrable y (μ := volume)
  have hcf : Continuous (fderiv ℝ (moll d N n)) := hc1.continuous_fderiv (by simp)
  have hint : Integrable (fun t => ((lsmul ℝ ℝ).precompL (Cover d N))
      (fderiv ℝ (moll d N n) t) (V (y - t))) := by
    have hcont : Continuous (fun t => ((lsmul ℝ ℝ).precompL (Cover d N))
        (fderiv ℝ (moll d N n) t) (V (y - t))) :=
      (((lsmul ℝ ℝ).precompL (Cover d N)).continuous.comp hcf).clm_apply
        (hV.continuous.comp (continuous_const.sub continuous_id))
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.mono' ((hasCompactSupport_moll n).fderiv ℝ) fun t ht => ?_)
    refine subset_tsupport _ fun h0 => ht ?_
    simp only [h0, map_zero, zero_apply]
  rw [mollify, hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hint]
  simp only [precompL_apply, lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self _ volume y]
  simp only [sub_sub_cancel]
  -- integration by parts against `g t = ψ(y - t)`
  obtain ⟨Kψ, hKψ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hasCompactSupport_moll n)
    ((bump d N n).contDiff_normed (n := 1)) one_ne_zero
  have hg : LipschitzWith Kψ (fun t => moll d N n (y - t)) :=
    LipschitzWith.of_dist_le_mul fun s s' => by
      have := hKψ.dist_le_mul (y - s) (y - s')
      rwa [dist_sub_left] at this
  have hgc : HasCompactSupport (fun t => moll d N n (y - t)) :=
    (hasCompactSupport_moll n).comp_homeomorph (Homeomorph.subLeft y)
  have hibp := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hV hg hgc e
  have hline : ∀ t, lineDeriv ℝ (fun t => moll d N n (y - t)) t (-e) =
      fderiv ℝ (moll d N n) (y - t) e := fun t => by
    have h1 : HasFDerivAt (fun x => y - x) (-ContinuousLinearMap.id ℝ (Cover d N)) t :=
      (hasFDerivAt_id t).const_sub y
    have h2 : HasFDerivAt (fun x => moll d N n (y - x))
        ((fderiv ℝ (moll d N n) (y - t)).comp (-ContinuousLinearMap.id ℝ (Cover d N))) t :=
      ((hc1.differentiable one_ne_zero) (y - t)).hasFDerivAt.comp t h1
    rw [(h2.hasLineDerivAt (-e)).lineDeriv]
    simp
  simp only [hline] at hibp
  rw [← hibp]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)

theorem tendsto_rOut : Tendsto (fun n => (bump d N n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- **A.e. convergence of the mollified directional derivatives.** -/
theorem ae_tendsto_fderiv_mollify {V : Cover d N → ℝ} {K : ℝ≥0} (hV : LipschitzWith K V)
    (e : Cover d N) :
    ∀ᵐ y ∂(volume : Measure (Cover d N)),
      Tendsto (fun n => fderiv ℝ (mollify n V) y e) atTop (𝓝 (lineDeriv ℝ V y e)) := by
  have h'φ : ∀ᶠ n in atTop, (bump d N n).rOut ≤ 2 * (bump d N n).rIn :=
    Eventually.of_forall fun n => by
      simp only [bump]
      have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      apply le_of_eq; field_simp
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := fun n => bump d N n) (l := atTop) (K := 2) tendsto_rOut h'φ
    (hV.locallyIntegrable_lineDeriv e)
  filter_upwards [h] with y hy
  refine hy.congr fun n => ?_
  rw [fderiv_mollify_apply n hV, convolution_lsmul_swap]
  rfl

/-- **A.e. convergence of the mollified gradients.** -/
theorem ae_tendsto_gradient_mollify {V : Cover d N → ℝ} {K : ℝ≥0} (hV : LipschitzWith K V) :
    ∀ᵐ y ∂(volume : Measure (Cover d N)), ∀ c,
      Tendsto (fun n => gradient (mollify n V) y c) atTop (𝓝 (gradient V y c)) := by
  rw [ae_all_iff]
  intro c
  filter_upwards [ae_tendsto_fderiv_mollify hV (EuclideanSpace.single c 1),
    hV.ae_differentiableAt (μ := volume)] with y h1 h2
  rw [gradient_apply_single, ← h2.lineDeriv_eq_fderiv]
  refine h1.congr fun n => ?_
  rw [gradient_apply_single]

/-- The mollification of a lifted labeled function only depends on the projection. -/
theorem mollify_comp_coverProj_eq (n : ℕ) (v : Config d N → ℝ) {y y' : Cover d N}
    (h : coverProj y = coverProj y') : mollify n (v ∘ coverProj) y = mollify n (v ∘ coverProj) y' := by
  rw [mollify_apply, mollify_apply]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  choose m hm using Calculus.exists_int_of_coverProj_eq h
  have hint : ∀ c, ∃ k : ℤ, (y' - y) c = k := fun c => ⟨m c, by simp [hm c]⟩
  have e : y' - t = (y - t) + (y' - y) := by abel
  simp only [Function.comp, e, Calculus.coverProj_add_int _ _ hint]

end

end UniformLSI.Lib.HighRow
