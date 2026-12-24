module

public import Mathlib

/-!
# Jensen nonnegativity of the entropy formula

`UniformLSI.Lib.Port.entropy_formula_nonneg'`: if `F log F ∈ L¹(μ)` for a nonnegative a.e.-measurable
`F` and a probability measure `μ`, then `F ∈ L¹(μ)` and the entropy formula is nonnegative.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace UniformLSI.Lib.Port

/-- Pointwise: `x ≤ e + |x log x|` for `x ≥ 0`. -/
theorem le_exp_one_add_abs_mul_log (x : ℝ) (hx : 0 ≤ x) :
    x ≤ Real.exp 1 + |x * Real.log x| := by
  rcases le_or_gt x (Real.exp 1) with h | h
  · have := abs_nonneg (x * Real.log x); linarith
  · have hx0 : 0 < x := lt_trans (Real.exp_pos 1) h
    have hl : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]; exact h.le
    have : x ≤ x * Real.log x := by nlinarith
    have h2 : x * Real.log x ≤ |x * Real.log x| := le_abs_self _
    have := Real.exp_pos 1
    linarith

theorem entropy_formula_nonneg' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ≥0) (hFm : AEMeasurable F μ)
    (hFlog : Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ) :
    Integrable (fun x => (F x : ℝ)) μ ∧
    0 ≤ ∫ x, (F x : ℝ) * Real.log (F x) ∂μ -
      (∫ x, (F x : ℝ) ∂μ) * Real.log (∫ x, (F x : ℝ) ∂μ) := by
  have hF : Integrable (fun x => (F x : ℝ)) μ := by
    refine Integrable.mono' (g := fun x => Real.exp 1 + ‖(F x : ℝ) * Real.log (F x)‖)
      ((integrable_const _).add hFlog.norm) hFm.coe_nnreal_real.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have := le_exp_one_add_abs_mul_log (F x : ℝ) (F x).2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg (F x))]
    exact this
  refine ⟨hF, ?_⟩
  have := Real.convexOn_mul_log.map_integral_le (μ := μ) (f := fun x => (F x : ℝ))
    Real.continuous_mul_log.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun x => (F x).2) hF hFlog
  exact sub_nonneg.mpr this

end UniformLSI.Lib.Port
