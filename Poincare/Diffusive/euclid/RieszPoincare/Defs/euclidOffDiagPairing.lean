import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.LawVariance
import Tablet.PhysicalEnergy
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal): `∬_{x≠y} g(x-y) dρ(x) dσ(y)` with `g(z) = b_{d,s}|z|^{-s}`. -/
noncomputable def euclidOffDiagPairing {d : ℕ} (s bds : ℝ)
    (ρ σ : Measure (OneParticle d)) : ℝ :=
  ∫ p in {p : OneParticle d × OneParticle d | p.1 ≠ p.2},
    bds * ‖p.1 - p.2‖ ^ (-s) ∂(ρ.prod σ)

end RieszPoincareDraft
