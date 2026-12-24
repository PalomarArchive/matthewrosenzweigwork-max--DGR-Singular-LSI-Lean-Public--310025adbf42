
module

public import Mathlib
public import UniformLSI.Frozen.Torus

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- Labeled configurations `X = (x_1, …, x_N) ∈ (𝕋^d)^N`. -/
abbrev Config (d N : ℕ) : Type := Fin N → Torus d

end UniformLSI

end
