
module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- Universal-cover coordinates `(ℝ^d)^N`, indexed by (label, coordinate). -/
abbrev Cover (d N : ℕ) : Type := EuclideanSpace ℝ (Fin N × Fin d)

end UniformLSI

end
