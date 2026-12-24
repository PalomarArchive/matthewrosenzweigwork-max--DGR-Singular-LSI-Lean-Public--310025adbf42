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

/-- NEW (literal): `∬_{x≠y} g(x-y) dρ(x) dσ(y)`. -/
noncomputable def torusOffDiagPairing {d : ℕ} (g : UnitAddTorus (Fin d) → ℝ)
    (ρ σ : Measure (UnitAddTorus (Fin d))) : ℝ :=
  ∫ p in {p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) | p.1 ≠ p.2}, g (p.1 - p.2) ∂(ρ.prod σ)

end RieszPoincareDraft
