module

public import Tablet.CanonicalLaw
public import Tablet.SmoothCore
public import Tablet.CoordinateGradient
public import Tablet.BackgroundPairMean
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal): the periodic projection `ℝ^d → 𝕋^d = ℝ^d/ℤ^d`, `x ↦ x mod ℤ^d`. -/
def torusProj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun j => ((x j : ℝ) : UnitAddCircle)

end RieszPoincareDraft
