import RieszPoincare.Providers.BPLimit.Assembly
import RieszPoincare.Providers.BPLimit.Hess

set_option autoImplicit false

/-!
# `BPLimit` entry points (E-55)

With LD-1H proved (`bpShearMomentHess`), LD-1 reduces to the gradient-modulus alternative, and
`BPFixed.BPLimitDensityBoundStep` reduces to the remaining open lanes.
-/

namespace RieszPoincare.Providers.BPLimit

open RieszPoincare.Providers.BPFixed

/-- LD-1 from LD-1M (LD-1H is proved). -/
theorem bpShearMoment_of_mod (hM : BPShearMomentModStep) : BPShearMomentStep :=
  bpShearMoment_of_parts bpShearMomentHess hM

/-- `BPLimitDensityBoundStep` from the open lanes LD-1M, LD-2, LD-4, LD-3, LD-5a, LD-5b
(CONDITIONAL). -/
theorem bpLimitDensity_of_openLanes (hM1 : BPShearMomentModStep) (hE : BPProfileEnergyStep)
    (hQ : BPLimitEquationStep) (hM : BPMarkRepresentStep) (h5a : BPMarkedLogDensityStep)
    (hJ : BPJensenBoundStep) : BPLimitDensityBoundStep :=
  bpLimitDensity_of_lanes (bpShearMoment_of_mod hM1) hE hQ hM
    (bpDensityFromEquation_of_parts h5a hJ)

end RieszPoincare.Providers.BPLimit
