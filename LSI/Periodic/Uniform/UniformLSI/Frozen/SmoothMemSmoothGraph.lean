

module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.IsSmoothTest
public import UniformLSI.Frozen.LabeledGradient
public import UniformLSI.Frozen.SmoothGraph
import UniformLSI.Provider.SmoothMemSmoothGraph

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- Non-vacuity: every smooth labeled test lies in the smooth graph for every finite law; the
`MemLp` side conditions in `smoothGraph` do not shrink the test class. -/
theorem smooth_mem_smoothGraph (d N : ℕ) (P : Measure (Config d N)) [IsFiniteMeasure P]
    (f : Config d N → ℝ) (hf : IsSmoothTest f) :
    ∃ (h1 : MemLp f 2 P) (h2 : MemLp (labeledGradient f hf) 2 P),
      (h1.toLp f, h2.toLp (labeledGradient f hf)) ∈ smoothGraph P :=

  by exact UniformLSI.Provider.smooth_mem_smoothGraph d N P f hf



end UniformLSI

end

