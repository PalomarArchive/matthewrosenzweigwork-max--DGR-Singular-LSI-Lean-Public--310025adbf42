
module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.Cover

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- Covering map `(ℝ^d)^N → (𝕋^d)^N`. -/
noncomputable def coverProj {d N : ℕ} (y : Cover d N) : Config d N :=
  fun i j => ((y (i, j) : ℝ) : UnitAddCircle)

end UniformLSI

end
