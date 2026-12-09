module

public import Mathlib
public import UniformLSI.Lib.Port.Entropy

/-!
# Proof of `UniformLSI.entropyExt_formula_nonneg`

This module supplies the proof of `UniformLSI.entropyExt_formula_nonneg`.


-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

/-- Entropy on its domain: if `F log F ∈ L¹` then `F ∈ L¹` and the formula is nonnegative
(Jensen for `x log x`), so the `ofReal` in `entropyExt` never truncates. -/
theorem UniformLSI.Provider.entropyExt_formula_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℝ≥0) (hFm : AEMeasurable F μ)
    (hFlog : Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ) :
    Integrable (fun x => (F x : ℝ)) μ ∧
    0 ≤ ∫ x, (F x : ℝ) * Real.log (F x) ∂μ -
      (∫ x, (F x : ℝ) ∂μ) * Real.log (∫ x, (F x : ℝ) ∂μ) :=
  UniformLSI.Lib.Port.entropy_formula_nonneg' μ F hFm hFlog

end
