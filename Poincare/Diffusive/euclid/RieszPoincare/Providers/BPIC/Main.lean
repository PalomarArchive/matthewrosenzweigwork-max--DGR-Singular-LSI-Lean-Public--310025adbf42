import RieszPoincare.Providers.BPIC.Instances
import RieszPoincare.Providers.BPIC.WeightTest

set_option autoImplicit false

/-!
# Lane I-C closed: `bpBackgroundModulusStep : BPInter.BPBackgroundModulusStep`

Source L4108–L4119 (`thm:boundedprofile#background-modulus-case`).  Assembly
`bpBackgroundModulus_of_parts` applied to the four proved instances (C1 `bpICDriftInst`,
C3 `bpICZoneInst`, C4 `bpICOneBodyInst` and `bpICWeightTestInst`).  Together with the integrated
`BPInter.bpIntermediate_of_BC` and `BPLaneB` this gives `BPIntermediateExclusionStmt`.
-/

namespace RieszPoincare.Providers.BPIC

open RieszPoincare.Providers.BPInter

/-- **I-C proved.** -/
theorem bpBackgroundModulusStep : BPBackgroundModulusStep :=
  bpBackgroundModulus_of_parts bpICDriftInst bpICZoneInst bpICOneBodyInst bpICWeightTestInst

end RieszPoincare.Providers.BPIC
