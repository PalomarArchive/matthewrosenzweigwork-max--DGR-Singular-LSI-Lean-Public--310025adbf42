
module

public import Mathlib
public import UniformLSI.Frozen.Torus

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- `m`: Haar probability on `𝕋^d` (product of the normalized Haar measures of the circles). -/
noncomputable def torusHaar (d : ℕ) : Measure (Torus d) :=
  Measure.pi fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)

end UniformLSI

end
