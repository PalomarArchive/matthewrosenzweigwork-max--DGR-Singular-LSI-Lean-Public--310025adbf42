
module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.IsSmoothTest
public import UniformLSI.Frozen.LabeledGradient

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- Graph `{(f, ∇f)}` of smooth labeled tests in `L²(P) × L²(P; ℝ^{Nd})`. -/
def smoothGraph {d N : ℕ} (P : Measure (Config d N)) :
    Set (Lp ℝ 2 P × Lp (Cover d N) 2 P) :=
  {p | ∃ (f : Config d N → ℝ) (hs : IsSmoothTest f) (hf : MemLp f 2 P)
    (hg : MemLp (labeledGradient f hs) 2 P), p = (hf.toLp f, hg.toLp (labeledGradient f hs))}

end UniformLSI

end
