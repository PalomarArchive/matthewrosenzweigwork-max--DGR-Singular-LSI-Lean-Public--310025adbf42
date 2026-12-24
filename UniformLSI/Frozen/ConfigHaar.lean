
module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.TorusHaar

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- `m^{⊗N}` on labeled configurations. -/
noncomputable def configHaar (d N : ℕ) : Measure (Config d N) :=
  Measure.pi fun _ : Fin N => torusHaar d

end UniformLSI

end
