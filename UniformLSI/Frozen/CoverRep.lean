
module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.Cover

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- The representative of `X` in `[0,1)^{Nd}`. -/
noncomputable def coverRep {d N : ℕ} (X : Config d N) : Cover d N :=
  WithLp.toLp 2 fun ij : Fin N × Fin d =>
    ((AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2) : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)

end UniformLSI

end
