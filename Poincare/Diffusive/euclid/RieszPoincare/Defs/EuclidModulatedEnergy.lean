import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.LawVariance
import Tablet.PhysicalEnergy
import RieszPoincare.Defs.euclidEmpirical
import RieszPoincare.Defs.euclidOffDiagPairing
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal (3.5), main L1704–1707): `F_N(X,μ) = ½ ∬_{x≠y} g(x-y) d(μ_N-μ)^{⊗2}`, the
signed product expanded bilinearly into its four positive-measure pieces; `μ` is the Lebesgue
density of the prescribed measure. -/
noncomputable def EuclidModulatedEnergy {d N : ℕ} (μ : OneParticle d → ℝ) (s bds : ℝ)
    (X : ParticleConfig d N) : ℝ :=
  let μN := euclidEmpirical X
  let ν := (volume : Measure (OneParticle d)).withDensity (fun x => ENNReal.ofReal (μ x))
  (1 / 2) * (euclidOffDiagPairing s bds μN μN - euclidOffDiagPairing s bds μN ν
    - euclidOffDiagPairing s bds ν μN + euclidOffDiagPairing s bds ν ν)

end RieszPoincareDraft
