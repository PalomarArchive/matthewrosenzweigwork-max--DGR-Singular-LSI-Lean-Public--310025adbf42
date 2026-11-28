import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.LawVariance
import Tablet.PhysicalEnergy
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal, main L1700–1702): the empirical measure `μ_N = N⁻¹ Σ_i δ_{x_i}` on `ℝ^d`. -/
noncomputable def euclidEmpirical {d N : ℕ} (X : ParticleConfig d N) :
    Measure (OneParticle d) :=
  ((N : ENNReal)⁻¹) • ∑ i : Fin N, Measure.dirac (ParticlePosition X i)

end RieszPoincareDraft
