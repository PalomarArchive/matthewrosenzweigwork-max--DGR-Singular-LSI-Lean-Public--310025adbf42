module

public import Mathlib.Analysis.Analytic.Binomial

@[expose] public section

/-!
# Second-order Taylor bound for `(1 + x)^a`

From the binomial power series (`Real.one_add_rpow_hasFPowerSeriesOnBall_zero`):
`|(1+x)^a - (1 + a x + a(a-1)/2 x²)| ≤ C |x|³` for `|x| ≤ 1/4`.
-/

open Real

namespace RieszPoincare.Providers.AnnLattice

lemma ring_choose_two (a : ℝ) : Ring.choose a 2 = a * (a - 1) / 2 := by
  rw [Ring.choose_eq_smul]
  simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_X,
    Polynomial.smeval_sub, Polynomial.smeval_natCast, Nat.factorial]
  ring

/-- Second-order Taylor bound for the binomial `(1 + x)^a`. -/
theorem one_add_rpow_taylor2 (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ≤ 1 / 4 →
      |(1 + x) ^ a - (1 + a * x + a * (a - 1) / 2 * x ^ 2)| ≤ C * |x| ^ 3 := by
  have hs := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)
  obtain ⟨b, hb, C, hC, hbound⟩ := hs.uniform_geometric_approx' (r' := (1 / 2 : NNReal))
    (by norm_num)
  refine ⟨C * 8, by positivity, fun x hx => ?_⟩
  have hxball : x ∈ Metric.ball (0 : ℝ) ((1 / 2 : NNReal) : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    push_cast; linarith
  have h := hbound x hxball 3
  have hps : (binomialSeries ℝ a).partialSum 3 x = 1 + a * x + a * (a - 1) / 2 * x ^ 2 := by
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, binomialSeries,
      FormalMultilinearSeries.coeff_ofScalars, Ring.choose_zero_right, Ring.choose_one_right,
      ring_choose_two]
    ring
  rw [hps, zero_add, Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [Real.norm_eq_abs]
  have hb1 : b ≤ 1 := hb.2.le
  have hb0 : 0 ≤ b := hb.1.le
  push_cast
  have : b * (|x| / (1 / 2)) ≤ 2 * |x| := by
    rw [div_div_eq_mul_div, div_one]
    nlinarith [abs_nonneg x]
  calc C * (b * (|x| / (1 / 2))) ^ 3 ≤ C * (2 * |x|) ^ 3 := by
        gcongr
    _ = C * 8 * |x| ^ 3 := by ring

end RieszPoincare.Providers.AnnLattice
