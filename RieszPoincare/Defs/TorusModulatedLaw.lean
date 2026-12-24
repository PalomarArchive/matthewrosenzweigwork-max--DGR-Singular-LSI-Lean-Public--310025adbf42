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

/-- NEW (expanded form (3.6) of (3.5)–(3.7), main L1704–1745; the predecessor's
`ModulatedPotentialLawRewrite` form): the torus modulated law
`ℚ_{N,β}(μ) ∝ e^{-β(H_N - Σ_i (g*μ)(x_i) + N/2 ∫ μ (g*μ))} Π μ(x_i)`, `g = RieszKernel d s a 0`.
Agrees with (3.5)–(3.7) where `g*μ` and `∫ μ (g*μ)` are finite (source L1745). -/
noncomputable def TorusModulatedLaw {d N : ℕ} (μ : UnitAddTorus (Fin d) → ℝ) (s a β : ℝ) :
    Measure (Configuration d N) :=
  let g := RieszKernel d s a 0
  NormalizedTilt (volume : Measure (Configuration d N))
    (fun X => Real.exp (-β * (PairEnergy g X - (∑ i : Fin N, BackgroundPotential g μ (X i))
        + (N : ℝ) * (BackgroundPairMean g μ / 2))) * ProductDensity μ X)

end RieszPoincareDraft
