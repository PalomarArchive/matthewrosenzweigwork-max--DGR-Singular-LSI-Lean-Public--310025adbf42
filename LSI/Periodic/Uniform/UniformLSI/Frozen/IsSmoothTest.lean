
module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.CoverProj

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- Smooth labeled tests: `f` is `C^∞` through the covering map. -/
def IsSmoothTest {d N : ℕ} (f : Config d N → ℝ) : Prop :=
  ContDiff ℝ ∞ (f ∘ coverProj)

end UniformLSI

end
