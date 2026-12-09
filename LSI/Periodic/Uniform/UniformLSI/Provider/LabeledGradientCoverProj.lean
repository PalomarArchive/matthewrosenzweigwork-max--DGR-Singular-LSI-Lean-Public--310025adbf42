module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.CoverProj
public import UniformLSI.Frozen.IsSmoothTest
public import UniformLSI.Frozen.LabeledGradient
public import UniformLSI.Lib.Calculus.CoverProj

/-!
# Proof of `UniformLSI.labeledGradient_coverProj`

This module supplies the proof of `UniformLSI.labeledGradient_coverProj`.


-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open UniformLSI

/-- The labeled gradient does not depend on the chosen lift: at every point of the cover it is
the Euclidean gradient of the lifted test. -/
theorem UniformLSI.Provider.labeledGradient_coverProj {d N : ℕ} (f : Config d N → ℝ)
    (hf : IsSmoothTest f) (y : Cover d N) :
    labeledGradient f hf (coverProj y) = gradient (f ∘ coverProj) y :=
  UniformLSI.Lib.Calculus.labeledGradient_coverProj' f hf y

end
