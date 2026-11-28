import Tablet.CanonicalLaw
import Tablet.SmoothCore
import Tablet.CoordinateGradient
import Tablet.BackgroundPairMean
import Mathlib.Analysis.Calculus.Gradient.Basic
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal): the periodic projection `ℝ^d → 𝕋^d = ℝ^d/ℤ^d`, `x ↦ x mod ℤ^d`. -/
def torusProj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun j => ((x j : ℝ) : UnitAddCircle)

end RieszPoincareDraft
