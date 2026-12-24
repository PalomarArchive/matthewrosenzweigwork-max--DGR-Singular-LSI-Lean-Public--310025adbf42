
module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.CoverProj
public import UniformLSI.Frozen.CoverRep
public import UniformLSI.Frozen.IsSmoothTest

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- Full labeled ordinary gradient `(∇_1 f, …, ∇_N f)(X) ∈ ℝ^{Nd}` of a smooth labeled test. -/
noncomputable def labeledGradient {d N : ℕ} (f : Config d N → ℝ) (_hf : IsSmoothTest f)
    (X : Config d N) : Cover d N :=
  gradient (f ∘ coverProj) (coverRep X)

end UniformLSI

end
