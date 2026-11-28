import Tablet.OneParticle
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
set_option autoImplicit false

/-!
# Finiteness of the Riesz potential of a log-Lipschitz density

For `s < d` the kernel `‖z‖ ^ (-s)` is integrable on the unit ball of `ℝ^d`; consequently, if
`m` is Lipschitz and `∫⁻ e^m < ∞`, the potential `∫ bds ‖x - y‖^{-s} e^{m y} dy` is finite at
every point `x` (source: main L1683–L1693, L1745–L1763).
-/

open MeasureTheory Metric

namespace RieszPoincare.Providers.AgreeEuclid

theorem integrableOn_ball_norm_rpow_neg {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hsd : s < d) :
    IntegrableOn (fun z : OneParticle d => ‖z‖ ^ (-s)) (ball 0 1) := by
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := s)
  · simpa [finrank_euclideanSpace_fin] using hsd
  · exact Filter.Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul])
  · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  · simpa [finrank_euclideanSpace_fin] using hd

theorem lintegral_indicator_ball_rpow_lt_top {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hsd : s < d) :
    ∫⁻ z, (ball (0 : OneParticle d) 1).indicator
      (fun z => ENNReal.ofReal (‖z‖ ^ (-s))) z < ⊤ := by
  rw [lintegral_indicator measurableSet_ball]
  exact (integrableOn_ball_norm_rpow_neg hd hsd).lintegral_lt_top

/-- The Riesz potential of `e^m` is finite everywhere when `m` is Lipschitz and `e^m` has
finite mass. -/
theorem lintegral_potential_lt_top {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s < d)
    (bds : ℝ) {K : NNReal} {m : OneParticle d → ℝ} (hm : LipschitzWith K m)
    (hint : ∫⁻ y, ENNReal.ofReal (Real.exp (m y)) < ⊤) (x : OneParticle d) :
    ∫⁻ y, ENNReal.ofReal (bds * ‖x - y‖ ^ (-s) * Real.exp (m y)) < ⊤ := by
  set g : OneParticle d → ENNReal :=
    (ball (0 : OneParticle d) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-s))) with hg
  have key : ∀ y, ENNReal.ofReal (bds * ‖x - y‖ ^ (-s) * Real.exp (m y)) ≤
      ENNReal.ofReal (|bds| * Real.exp (m x + K)) * g (y - x)
        + ENNReal.ofReal |bds| * ENNReal.ofReal (Real.exp (m y)) := by
    intro y
    have hr : 0 ≤ ‖x - y‖ ^ (-s) := Real.rpow_nonneg (norm_nonneg _) _
    by_cases hy : ‖y - x‖ < 1
    · have hmem : y - x ∈ ball (0 : OneParticle d) 1 := by simpa using hy
      rw [hg, Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity)]
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      have h1 : m y ≤ m x + K := by
        have h2 := hm.dist_le_mul y x
        rw [Real.dist_eq, dist_eq_norm] at h2
        have h3 : (K : ℝ) * ‖y - x‖ ≤ K := mul_le_of_le_one_right K.2 hy.le
        linarith [le_abs_self (m y - m x)]
      rw [norm_sub_rev y x]
      calc bds * ‖x - y‖ ^ (-s) * Real.exp (m y)
          ≤ |bds| * ‖x - y‖ ^ (-s) * Real.exp (m y) := by
            gcongr; exact le_abs_self _
        _ ≤ |bds| * ‖x - y‖ ^ (-s) * Real.exp (m x + K) := by
            gcongr
        _ = |bds| * Real.exp (m x + K) * ‖x - y‖ ^ (-s) := by ring
    · have hnot : y - x ∉ ball (0 : OneParticle d) 1 := by simpa using hy
      rw [hg, Set.indicator_of_notMem hnot, mul_zero, zero_add,
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 ≤ ‖x - y‖ := by rw [norm_sub_rev]; linarith
      have h2 : ‖x - y‖ ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
      calc bds * ‖x - y‖ ^ (-s) * Real.exp (m y)
          ≤ |bds| * ‖x - y‖ ^ (-s) * Real.exp (m y) := by
            gcongr; exact le_abs_self _
        _ ≤ |bds| * 1 * Real.exp (m y) := by gcongr
        _ = |bds| * Real.exp (m y) := by ring
  have hgm : Measurable g :=
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)).indicator
      measurableSet_ball
  refine lt_of_le_of_lt (lintegral_mono key) ?_
  have hgx : Measurable fun y => g (y - x) := hgm.comp (measurable_id.sub_const x)
  rw [lintegral_add_left (hgx.const_mul _), lintegral_const_mul _ hgx,
    lintegral_sub_right_eq_self g x, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_indicator_ball_rpow_lt_top hd hsd), ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint⟩

end RieszPoincare.Providers.AgreeEuclid
