
module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- For a probability measure `μ` and measurable `F ≥ 0`,
`Ent_μ(F) = μ(F log F) - μ(F) log μ(F)`, extended to `[0, ∞]`: the value is
`+∞` exactly when `F log F` is not `μ`-integrable. Source domain only (probability `μ` by
instance, `F ≥ 0` by type, measurability by proof argument); `entropyExt_formula_nonneg` shows
that `F ∈ L¹` in the finite branch and that `ENNReal.ofReal` does not truncate. -/
noncomputable def entropyExt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ≥0) (_hFm : AEMeasurable F μ) : ℝ≥0∞ :=
  open Classical in
  if Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ then
    ENNReal.ofReal (∫ x, (F x : ℝ) * Real.log (F x) ∂μ -
      (∫ x, (F x : ℝ) ∂μ) * Real.log (∫ x, (F x : ℝ) ∂μ))
  else ⊤

end UniformLSI

end
