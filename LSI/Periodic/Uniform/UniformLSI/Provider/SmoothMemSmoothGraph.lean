module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.IsSmoothTest
public import UniformLSI.Frozen.LabeledGradient
public import UniformLSI.Frozen.SmoothGraph
public import UniformLSI.Lib.Calculus.CoverProj

/-!
# Proof of `UniformLSI.smooth_mem_smoothGraph`

This module supplies the proof of `UniformLSI.smooth_mem_smoothGraph`.


-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open UniformLSI

/-- Non-vacuity: every smooth labeled test lies in the smooth graph for every finite law; the
`MemLp` side conditions in `smoothGraph` do not shrink the test class. -/
theorem UniformLSI.Provider.smooth_mem_smoothGraph (d N : ℕ) (P : Measure (Config d N))
    [IsFiniteMeasure P] (f : Config d N → ℝ) (hf : IsSmoothTest f) :
    ∃ (h1 : MemLp f 2 P) (h2 : MemLp (labeledGradient f hf) 2 P),
      (h1.toLp f, h2.toLp (labeledGradient f hf)) ∈ smoothGraph P :=
  UniformLSI.Lib.Calculus.smooth_mem_smoothGraph' P f hf

end
