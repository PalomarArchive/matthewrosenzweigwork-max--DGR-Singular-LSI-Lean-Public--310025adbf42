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

/-- NEW (literal, main L1700–1702): the empirical measure `μ_N = N⁻¹ Σ_i δ_{x_i}` on `𝕋^d`. -/
noncomputable def torusEmpirical {d N : ℕ} (X : Configuration d N) :
    Measure (UnitAddTorus (Fin d)) :=
  ((N : ENNReal)⁻¹) • ∑ i : Fin N, Measure.dirac (X i)

end RieszPoincareDraft
