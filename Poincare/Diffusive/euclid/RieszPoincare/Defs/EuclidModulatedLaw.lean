import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.LawVariance
import Tablet.PhysicalEnergy
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (expanded form (3.6) of (3.5)–(3.7), main L1704–1745): the Euclidean modulated law
`ℚ_{N,β}(μ) ∝ e^{-βN F_N(X,μ)} μ^{⊗N}`, written on distinct configurations as
`e^{-β H_N} e^{β Σ_i (g*μ)(x_i)} e^{-β N/2 ∫ μ (g*μ)} Π μ(x_i)`, collisions given weight 0.
Agrees with (3.5)–(3.7) where `g*μ` and `∫ μ (g*μ)` are finite (source L1745). -/
noncomputable def EuclidModulatedLaw {d N : ℕ} (μ : OneParticle d → ℝ) (s bds β : ℝ) :
    Measure (ParticleConfig d N) :=
  let h : OneParticle d → ℝ := fun x => ∫ y, bds * ‖x - y‖ ^ (-s) * μ y
  let J : ℝ := ∫ x, h x * μ x
  let R := ConfigurationReference d N (volume.withDensity (fun x => ENNReal.ofReal (μ x)))
  let w : ParticleConfig d N → ℝ := fun X =>
    InteractionWeight s (s * bds * β) 0 X *
      Real.exp (β * ∑ i, h (ParticlePosition X i) - β * (N : ℝ) * J / 2)
  R.withDensity (fun X => ENNReal.ofReal (w X / ∫ Y, w Y ∂R))

end RieszPoincareDraft
