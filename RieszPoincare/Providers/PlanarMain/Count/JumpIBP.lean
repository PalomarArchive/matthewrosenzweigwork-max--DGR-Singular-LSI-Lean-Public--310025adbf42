module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-!
# One-dimensional integration by parts against the rank correction (L5000–L5005, L5140–L5146)

Partial leaf of `lm:count#ibp-justification` / `eq:div`: a single summand
`t ↦ 1/2 - {t - c}` of the rank correction `B_i` has a.e. derivative `-1` and one upward jump
of size `1` at `t = c`. Against a `C¹` `1`-periodic weight `h`,
`∫₀¹ h'(t) (1/2 - {t - c}) dt = ∫₀¹ h - h(c)`,
i.e. `-∫₀¹ h' (1/2 - {· - c}) = ∫₀¹ h · (-1) + h(c)`: the jump contributes `+h(c)`, which is
`≥ 0` when `h ≥ 0` ("each jump is paired with a nonnegative continuous trace").
-/

set_option autoImplicit false

open MeasureTheory Set intervalIntegral

namespace RieszPoincare.Providers.PlanarMain

theorem integral_deriv_mul_sawtooth {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hp : Function.Periodic h 1) (c : ℝ) :
    ∫ t in (0 : ℝ)..1, deriv h t * (1 / 2 - Int.fract (t - c)) =
      (∫ t in (0 : ℝ)..1, h t) - h c := by
  have hd : ∀ t, HasDerivAt h (deriv h t) t := fun t =>
    (hh.differentiable one_ne_zero t).hasDerivAt
  have hdc : Continuous (deriv h) := hh.continuous_deriv le_rfl
  have hdp : Function.Periodic (deriv h) 1 := by
    intro x
    have := deriv_comp_add_const (f := h) (a := (1 : ℝ)) (x := x)
    rw [← this]
    congr 1
    funext y
    exact hp y
  have hFp : Function.Periodic (fun t => deriv h t * (1 / 2 - Int.fract (t - c))) 1 := by
    intro t
    simp only [show t + 1 - c = (t - c) + 1 by ring, Int.fract_add_one, hdp t]
  have hsh := hFp.intervalIntegral_add_eq 0 c
  rw [zero_add] at hsh
  rw [hsh]
  -- on `[c, c+1)` the sawtooth is `1/2 - (t - c)`
  have hcongr : ∫ t in c..c + 1, deriv h t * (1 / 2 - Int.fract (t - c)) =
      ∫ t in c..c + 1, deriv h t * (1 / 2 - (t - c)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hnull : ∀ᵐ t : ℝ, t ≠ c + 1 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hnull] with t ht htI
    rw [uIoc_of_le (by linarith)] at htI
    have h0 : 0 ≤ t - c := by linarith [htI.1]
    have h1 : t - c < 1 := by
      rcases htI.2.lt_or_eq with h | h
      · linarith
      · exact absurd h ht
    rw [Int.fract_eq_self.2 ⟨h0, h1⟩]
  rw [hcongr]
  have hibp := integral_mul_deriv_eq_deriv_mul (a := c) (b := c + 1)
    (u := fun t => 1 / 2 - (t - c)) (v := h) (u' := fun _ => -1) (v' := deriv h)
    (fun t _ => ((hasDerivAt_id t).sub_const c).const_sub (1 / 2) |>.congr_deriv (by ring))
    (fun t _ => hd t) (intervalIntegrable_const) (hdc.intervalIntegrable _ _)
  have hcomm : ∫ t in c..c + 1, deriv h t * (1 / 2 - (t - c)) =
      ∫ t in c..c + 1, (1 / 2 - (t - c)) * deriv h t := by
    congr 1; funext t; ring
  rw [hcomm, hibp]
  have hper := (hp.intervalIntegral_add_eq c 0)
  rw [zero_add] at hper
  simp only [neg_mul, one_mul, intervalIntegral.integral_neg, hper, hp c]
  ring

end RieszPoincare.Providers.PlanarMain
