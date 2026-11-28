import RieszPoincare.Providers.WholeSpaceBulk.Assembly
import RieszPoincare.Providers.WSLarge.Main
import RieszPoincare.Providers.WSLarge.Assembly
import RieszPoincare.Providers.FixedNTens.Assembly
import RieszPoincare.Providers.WSGrid.Main
import RieszPoincare.Providers.WSMobile.Main

set_option autoImplicit false

/-! thm:boundedprofile wiring (orchestrator): `FixedNGapStmt` and `WholeSpaceBulkStmt` from the

-/

namespace RieszPoincare.Providers.BPBulkWire

open RieszPoincare.Providers

/-- `FixedNGapStmt` (thm:boundedprofile#fixed-n-gap). -/
theorem fixedNGap : BoundedProfile.FixedNGapStmt :=
  WholeSpaceBulk.fixedNGap_of_parts FixedNTens.fixedNTensorization
    (WSLarge.fixedNCondVar_of_lanes WSGrid.wsGridIncrements WSMobile.wsMobileBlock)

/-- `WholeSpaceBulkStmt` (thm:boundedprofile#whole-space-bulk). -/
theorem wholeSpaceBulk : BoundedProfile.WholeSpaceBulkStmt :=
  WholeSpaceBulk.wholeSpaceBulk_of_parts fixedNGap
    (WSLarge.wsCenteredLargeN_of_L3_L4 WSGrid.wsGridIncrements WSMobile.wsMobileBlock)

end RieszPoincare.Providers.BPBulkWire
