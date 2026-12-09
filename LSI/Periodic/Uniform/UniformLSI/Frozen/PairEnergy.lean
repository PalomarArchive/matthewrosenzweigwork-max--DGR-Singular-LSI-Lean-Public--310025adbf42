
module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.Config

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- `∑_{i<j} g(x_i - x_j)`. -/
noncomputable def pairEnergy {d N : ℕ} (g : Torus d → ℝ) (X : Config d N) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then g (X i - X j) else 0

end UniformLSI

end
