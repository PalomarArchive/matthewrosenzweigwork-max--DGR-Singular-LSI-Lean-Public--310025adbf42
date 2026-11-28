import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.LawVariance
import Tablet.PhysicalEnergy
import RieszPoincare.Defs.EuclidModulatedEnergy
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

open Classical in
/-- NEW (literal (3.6)–(3.7), main L1708–1715): `𝕂_{N,β}(μ) = 𝔼_{μ^{⊗N}} e^{-βN F_N}` and
`dℚ_{N,β}(μ) = e^{-βN F_N} 𝕂⁻¹ dμ^{⊗N}`; distinct configurations, infinite-energy convention at
collisions (weight `0` for `β ≠ 0`; at `β = 0` the law is `μ^{⊗N}`). -/
noncomputable def EuclidLiteralModulatedLaw {d N : ℕ} (μ : OneParticle d → ℝ) (s bds β : ℝ) :
    Measure (ParticleConfig d N) :=
  let R := ConfigurationReference d N (volume.withDensity (fun x => ENNReal.ofReal (μ x)))
  let w : ParticleConfig d N → ℝ := fun X =>
    if β = 0 then 1 else
      if X ∈ CollisionSet d N then 0 else
        Real.exp (-β * (N : ℝ) * EuclidModulatedEnergy μ s bds X)
  R.withDensity (fun X => ENNReal.ofReal (w X / ∫ Y, w Y ∂R))

end RieszPoincareDraft
