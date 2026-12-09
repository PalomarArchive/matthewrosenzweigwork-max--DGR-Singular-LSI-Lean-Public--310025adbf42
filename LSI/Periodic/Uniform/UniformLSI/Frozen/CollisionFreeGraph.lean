
module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.IsSmoothTest
public import UniformLSI.Frozen.LabeledGradient
public import UniformLSI.Frozen.CollisionSet

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- Graph of smooth labeled tests supported away from every collision. -/
def collisionFreeGraph {d N : ℕ} (P : Measure (Config d N)) :
    Set (Lp ℝ 2 P × Lp (Cover d N) 2 P) :=
  {p | ∃ (f : Config d N → ℝ) (hs : IsSmoothTest f) (hf : MemLp f 2 P)
    (hg : MemLp (labeledGradient f hs) 2 P), Disjoint (tsupport f) (collisionSet d N) ∧
      p = (hf.toLp f, hg.toLp (labeledGradient f hs))}

end UniformLSI

end
