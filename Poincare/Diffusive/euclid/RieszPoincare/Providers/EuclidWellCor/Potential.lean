import RieszPoincare.Providers.Well.Agree
import RieszPoincare.Providers.Well.Semiconcave
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
set_option autoImplicit false

/-!
# The Riesz potential of a bounded continuous density

For a continuous density `0 ≤ μ ≤ M` with `∫ μ = 1` and `0 < s < d`, the potential
`u(x) = ∫ b ‖x - y‖^{-s} μ(y) dy` (the `g * μ` of source (3.8)) satisfies
* `0 ≤ u ≤ b (M ∫_{B₁} ‖z‖^{-s} + 1)` (node `cor:prescribed#K-bound-well`, source L1783–L1789);
* `u` is continuous (kernel split into a continuous bounded part and an integrable part);
* second differences of `μ` bounded below by `-c ‖v‖² μ` transfer to `u` (the convolution step of
  `cor:prescribed#convolution-hessian`, source L1801–L1806, with `G = g ≥ 0`).
-/

open MeasureTheory Metric Set
open scoped ContDiff

namespace RieszPoincare.Providers.EuclidWellCor

variable {d : ℕ}

/-- The Riesz potential `x ↦ ∫ b ‖x - y‖^{-s} μ(y) dy` (the `h` in `EuclidModulatedLaw`). -/
noncomputable def rieszPot (s bds : ℝ) (μ : OneParticle d → ℝ) (x : OneParticle d) : ℝ :=
  ∫ y, bds * ‖x - y‖ ^ (-s) * μ y

/-- The constant `∫_{B₁} ‖z‖^{-s}`. -/
noncomputable def ballRieszMass (d : ℕ) (s : ℝ) : ℝ :=
  ∫ z in ball (0 : OneParticle d) 1, ‖z‖ ^ (-s)

theorem ballRieszMass_nonneg (s : ℝ) : 0 ≤ ballRieszMass d s :=
  setIntegral_nonneg measurableSet_ball fun z _ => Real.rpow_nonneg (norm_nonneg z) _

theorem measurable_kernel (s bds : ℝ) (x : OneParticle d) :
    Measurable fun y : OneParticle d => bds * ‖x - y‖ ^ (-s) :=
  ((measurable_const.sub measurable_id).norm.pow_const _).const_mul bds

section Density

variable {s bds M : ℝ} {μ : OneParticle d → ℝ}

theorem integrable_kernel_mul (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (hb : 0 ≤ bds)
    (hμc : Continuous μ) (hμ0 : ∀ y, 0 ≤ μ y) (hμi : Integrable μ) (x : OneParticle d) :
    Integrable fun y => bds * ‖x - y‖ ^ (-s) * μ y := by
  refine ⟨((measurable_kernel s bds x).mul hμc.measurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => by
    have := Real.rpow_nonneg (norm_nonneg (x - y)) (-s)
    have := hμ0 y
    simp only [Pi.zero_apply]; positivity)]
  exact Well.lintegral_potential_lt_top_of_continuous hd hs hsd bds hμc hμ0
    hμi.lintegral_lt_top x

theorem rieszPot_nonneg (hb : 0 ≤ bds) (hμ0 : ∀ y, 0 ≤ μ y) (x : OneParticle d) :
    0 ≤ rieszPot s bds μ x :=
  integral_nonneg fun y => by
    have := Real.rpow_nonneg (norm_nonneg (x - y)) (-s)
    have := hμ0 y
    positivity

theorem integrableOn_ball_rpow (hd : 1 ≤ d) (hsd : s < d) (r : ℝ) :
    IntegrableOn (fun z : OneParticle d => ‖z‖ ^ (-s)) (ball 0 r) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := s) (by simpa using hd)
    (by simpa using hsd) (Filter.Eventually.of_forall fun z => ?_)
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul]

/-- `cor:prescribed#K-bound-well` (pointwise convolution bound): `u ≤ b (M ∫_{B₁} ‖z‖^{-s} + 1)`. -/
theorem rieszPot_le (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (hb : 0 ≤ bds)
    (hμc : Continuous μ) (hμ0 : ∀ y, 0 ≤ μ y) (hμM : ∀ y, μ y ≤ M) (hμi : Integrable μ)
    (hμ1 : ∫ y, μ y = 1) (x : OneParticle d) :
    rieszPot s bds μ x ≤ bds * (M * ballRieszMass d s + 1) := by
  set ind : OneParticle d → ℝ := (ball (0 : OneParticle d) 1).indicator fun z => ‖z‖ ^ (-s)
    with hind
  have hindi : Integrable ind := (integrableOn_ball_rpow hd hsd 1).integrable_indicator
    measurableSet_ball
  have hg : Integrable fun y => bds * M * ind (x - y) + bds * μ y :=
    ((hindi.comp_sub_left x).const_mul _).add (hμi.const_mul _)
  have hle : ∀ y, bds * ‖x - y‖ ^ (-s) * μ y ≤ bds * M * ind (x - y) + bds * μ y := by
    intro y
    have hr := Real.rpow_nonneg (norm_nonneg (x - y)) (-s)
    have hμy := hμ0 y
    by_cases hy : x - y ∈ ball (0 : OneParticle d) 1
    · rw [hind, indicator_of_mem hy]
      have : bds * ‖x - y‖ ^ (-s) * μ y ≤ bds * M * ‖x - y‖ ^ (-s) := by
        have := mul_le_mul_of_nonneg_left (hμM y) (mul_nonneg hb hr)
        linarith
      have : 0 ≤ bds * μ y := mul_nonneg hb hμy
      linarith
    · rw [hind, indicator_of_notMem hy, mul_zero, zero_add]
      have h1 : 1 ≤ ‖x - y‖ := by simpa using hy
      have h2 : ‖x - y‖ ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hb) hμy
      linarith
  calc rieszPot s bds μ x ≤ ∫ y, (bds * M * ind (x - y) + bds * μ y) :=
        integral_mono (integrable_kernel_mul hd hs hsd hb hμc hμ0 hμi x) hg hle
    _ = bds * (M * ballRieszMass d s + 1) := by
        rw [integral_add ((hindi.comp_sub_left x).const_mul _) (hμi.const_mul _),
          integral_const_mul, integral_const_mul, integral_sub_left_eq_self ind (μ := volume) x,
          hind, integral_indicator measurableSet_ball, hμ1, ballRieszMass]
        ring

/-- Translation: `u(x + v) = ∫ b ‖x - y‖^{-s} μ(y + v) dy`. -/
theorem rieszPot_add (x v : OneParticle d) :
    rieszPot s bds μ (x + v) = ∫ y, bds * ‖x - y‖ ^ (-s) * μ (y + v) := by
  unfold rieszPot
  rw [← integral_add_right_eq_self (fun y => bds * ‖x + v - y‖ ^ (-s) * μ y) v]
  simp only [add_sub_add_right_eq_sub]

/-- Convolution step of `cor:prescribed#convolution-hessian` with `G = g ≥ 0`. -/
theorem rieszPot_second_diff (hd : 1 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (hb : 0 ≤ bds)
    (hμc : Continuous μ) (hμ0 : ∀ y, 0 ≤ μ y) (hμi : Integrable μ) {c : ℝ}
    (hμ2 : ∀ y v, 2 * μ y - c * ‖v‖ ^ 2 * μ y ≤ μ (y + v) + μ (y - v))
    (x v : OneParticle d) :
    2 * rieszPot s bds μ x - c * ‖v‖ ^ 2 * rieszPot s bds μ x ≤
      rieszPot s bds μ (x + v) + rieszPot s bds μ (x - v) := by
  have hI : ∀ w : OneParticle d, Integrable fun y => bds * ‖x - y‖ ^ (-s) * μ (y + w) :=
    fun w => integrable_kernel_mul hd hs hsd hb (hμc.comp (continuous_id.add continuous_const))
      (fun y => hμ0 _) (hμi.comp_add_right w) x
  have h0 := integrable_kernel_mul hd hs hsd hb hμc hμ0 hμi x
  have hR : rieszPot s bds μ (x + v) + rieszPot s bds μ (x - v) =
      ∫ y, bds * ‖x - y‖ ^ (-s) * (μ (y + v) + μ (y - v)) := by
    rw [rieszPot_add, sub_eq_add_neg x v, rieszPot_add, ← integral_add (hI v) (hI (-v))]
    congr 1; funext y; rw [← sub_eq_add_neg]; ring
  have hL : 2 * rieszPot s bds μ x - c * ‖v‖ ^ 2 * rieszPot s bds μ x =
      ∫ y, bds * ‖x - y‖ ^ (-s) * (2 * μ y - c * ‖v‖ ^ 2 * μ y) := by
    unfold rieszPot
    rw [← sub_mul, ← integral_const_mul]
    congr 1; funext y; ring
  rw [hR, hL]
  refine integral_mono ?_ ?_ fun y => ?_
  · have := h0.const_mul (2 - c * ‖v‖ ^ 2)
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only; ring
  · refine ((hI v).add (hI (-v))).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, ← sub_eq_add_neg]; ring
  · have hk : 0 ≤ bds * ‖x - y‖ ^ (-s) := mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _)
    exact mul_le_mul_of_nonneg_left (hμ2 y v) hk

/-- Continuity of the potential: split `‖z‖^{-s} = a(z) + b(z)` with `b = (max ‖z‖ 1)^{-s}`
continuous and bounded, and `a` integrable and supported in the ball of radius `2`. -/
theorem continuous_rieszPot (hd : 1 ≤ d) (hs : 0 < s) (hsd : s < d)
    (hμc : Continuous μ) (hμ0 : ∀ y, 0 ≤ μ y) (hμM : ∀ y, μ y ≤ M) (hμi : Integrable μ) :
    Continuous (rieszPot s bds μ) := by
  set b : OneParticle d → ℝ := fun z => (max ‖z‖ 1) ^ (-s) with hbdef
  set a : OneParticle d → ℝ := fun z => ‖z‖ ^ (-s) - b z with hadef
  have hbc : Continuous b := (continuous_norm.max continuous_const).rpow_const
    fun z => Or.inl (ne_of_gt (lt_of_lt_of_le one_pos (le_max_right _ _)))
  have hb0 : ∀ z, 0 ≤ b z := fun z =>
    Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hb1 : ∀ z, b z ≤ 1 := fun z =>
    Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by linarith)
  have ham : Measurable a := (continuous_norm.measurable.pow_const _).sub hbc.measurable
  have hai : Integrable a := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := ball (0 : OneParticle d) 2)
      ((integrableOn_ball_rpow hd hsd 2).sub
        ((hbc.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
          ball_subset_closedBall)) fun z hz => ?_
    have h2 : 2 ≤ ‖z‖ := by simpa using hz
    simp only [hadef, hbdef, max_eq_left (by linarith : (1 : ℝ) ≤ ‖z‖), sub_self]
  have hM0 : 0 ≤ M := le_trans (hμ0 0) (hμM 0)
  have hsplit : ∀ x, rieszPot s bds μ x =
      bds * (∫ z, a z * μ (x - z)) + bds * ∫ y, b (x - y) * μ y := by
    intro x
    have hA : Integrable fun y => a (x - y) * μ y :=
      ((hai.comp_sub_left x).norm.const_mul M).mono'
        (((ham.comp (measurable_const.sub measurable_id)).mul hμc.measurable).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul, Real.norm_of_nonneg (hμ0 y), mul_comm]
          exact mul_le_mul_of_nonneg_right (hμM y) (norm_nonneg _))
    have hB : Integrable fun y => b (x - y) * μ y :=
      hμi.mono' (((hbc.comp (continuous_const.sub continuous_id)).mul hμc).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul, Real.norm_of_nonneg (hb0 _), Real.norm_of_nonneg (hμ0 y)]
          exact mul_le_of_le_one_left (hμ0 y) (hb1 _))
    have hAz : ∫ z, a z * μ (x - z) = ∫ y, a (x - y) * μ y := by
      rw [← integral_sub_left_eq_self (fun z => a z * μ (x - z)) (μ := volume) x]
      simp only [sub_sub_cancel]
    rw [hAz, ← integral_const_mul, ← integral_const_mul, ← integral_add (hA.const_mul _)
      (hB.const_mul _)]
    unfold rieszPot
    congr 1; funext y; simp only [hadef]; ring
  have hc1 : Continuous fun x => ∫ z, a z * μ (x - z) := by
    refine continuous_of_dominated (bound := fun z => ‖a z‖ * M)
      (fun x => (ham.mul (hμc.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall fun z => ?_) (hai.norm.mul_const M)
      (Filter.Eventually.of_forall fun z =>
        continuous_const.mul (hμc.comp (continuous_id.sub continuous_const)))
    rw [norm_mul, Real.norm_of_nonneg (hμ0 _)]
    exact mul_le_mul_of_nonneg_left (hμM _) (norm_nonneg _)
  have hc2 : Continuous fun x => ∫ y, b (x - y) * μ y := by
    refine continuous_of_dominated (bound := fun y => μ y)
      (fun x => ((hbc.comp (continuous_const.sub continuous_id)).mul hμc).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall fun y => ?_) hμi
      (Filter.Eventually.of_forall fun y =>
        (hbc.comp (continuous_id.sub continuous_const)).mul continuous_const)
    rw [norm_mul, Real.norm_of_nonneg (hb0 _), Real.norm_of_nonneg (hμ0 y)]
    exact mul_le_of_le_one_left (hμ0 y) (hb1 _)
  rw [show rieszPot s bds μ = fun x => bds * (∫ z, a z * μ (x - z)) + bds * ∫ y, b (x - y) * μ y
    from funext hsplit]
  exact (continuous_const.mul hc1).add (continuous_const.mul hc2)

end Density

end RieszPoincare.Providers.EuclidWellCor
