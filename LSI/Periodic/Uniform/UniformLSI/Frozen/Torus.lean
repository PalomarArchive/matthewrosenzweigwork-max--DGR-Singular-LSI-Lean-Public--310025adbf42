
module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- The unit flat torus `𝕋^d = ℝ^d / ℤ^d`. -/
abbrev Torus (d : ℕ) : Type := UnitAddTorus (Fin d)

end UniformLSI

end
