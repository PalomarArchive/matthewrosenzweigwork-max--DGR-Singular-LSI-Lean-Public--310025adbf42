import Tablet.CanonicalLaw
import Tablet.SmoothCore
import Tablet.CoordinateGradient
import Tablet.BackgroundPairMean
import Mathlib.Analysis.Calculus.Gradient.Basic
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal): the representative of `x ∈ 𝕋^d` in `[0,1)^d` (same convention as the
predecessor's `CoordinateGradient`). -/
noncomputable def torusRep (d : ℕ) (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => (AddCircle.equivIco (1 : ℝ) 0 (x j) : ℝ))

end RieszPoincareDraft
