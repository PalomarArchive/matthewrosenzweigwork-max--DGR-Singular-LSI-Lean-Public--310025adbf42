
module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.SmoothGraph

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- Closure of the smooth gradient graph in the graph norm `(P(f²) + E_P(f))^{1/2}`. -/
def gradientGraphClosure {d N : ℕ} (P : Measure (Config d N)) :
    Set (Lp ℝ 2 P × Lp (Cover d N) 2 P) :=
  closure (smoothGraph P)

end UniformLSI

end
