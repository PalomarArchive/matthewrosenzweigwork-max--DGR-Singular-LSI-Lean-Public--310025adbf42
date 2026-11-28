import RieszPoincare.Providers.BPInter.Assembly
import RieszPoincare.Providers.BPInter.Selection

set_option autoImplicit false

/-!
# `BPIntermediateExclusionStmt` with I-A proved

`bpIntermediate_of_BC : BPLaneB → BPBackgroundModulusStep → BPIntermediateExclusionStmt`
(`bpIntermediate_of_lanes` with the proved `bpSelection : BPSelectionStep`).
Open: I-B (`BPTestCostStep ∧ BPDriftHessStep`) and I-C (`BPBackgroundModulusStep`).
-/

namespace RieszPoincare.Providers.BPInter

open RieszPoincare.Providers.BoundedProfile

/-- `thm:boundedprofile#intermediate-exclusion` from the open lanes I-B and I-C. -/
theorem bpIntermediate_of_BC (hB : BPLaneB) (hC : BPBackgroundModulusStep) :
    BPIntermediateExclusionStmt :=
  bpIntermediate_of_lanes bpSelection hB hC

end RieszPoincare.Providers.BPInter
