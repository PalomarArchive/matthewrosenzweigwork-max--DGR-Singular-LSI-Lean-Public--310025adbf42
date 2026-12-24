
module

public import Mathlib
public import UniformLSI.Frozen.Config

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- The collision set `{X : x_i = x_j for some i ≠ j}`. -/
def collisionSet (d N : ℕ) : Set (Config d N) :=
  {X | ∃ i j : Fin N, i ≠ j ∧ X i = X j}

end UniformLSI

end
