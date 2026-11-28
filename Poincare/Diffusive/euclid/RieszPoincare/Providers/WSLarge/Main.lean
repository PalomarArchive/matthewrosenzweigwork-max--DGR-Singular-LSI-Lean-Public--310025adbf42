import RieszPoincare.Providers.WSLarge.Assembly
import RieszPoincare.Providers.WSLarge.ReplGap
import RieszPoincare.Providers.WSLarge.JComparison

/-!
# E-39 current closure state

`wsCenteredLargeN_of_L3_L4`: with L1 (`wsReplacementGap`) and L2 (`wsJComparison`) proved,
`WSCenteredLargeNStmt` is conditional on the two remaining lanes L3 (grid increments) and
L4 (mobile blocks); `fixedNCondVar_of_lanes` gives `FixedNCondVarStmt` from the same two.
-/

set_option autoImplicit false

namespace RieszPoincare.Providers.WSLarge

open RieszPoincare.Providers.WholeSpaceBulk

/-- `WSCenteredLargeNStmt` from the open lanes L2, L3, L4 (L1 discharged by `wsReplacementGap`). -/
theorem wsCenteredLargeN_of_L2_L3_L4 (h2 : WSJComparisonStmt) (h3 : WSGridIncrementsStmt)
    (h4 : WSMobileBlockStmt) : WSCenteredLargeNStmt :=
  wsCenteredLargeN_of_lanes wsReplacementGap h2 h3 h4

/-- `WSCenteredLargeNStmt` from the open lanes L3, L4 (L1, L2 discharged). -/
theorem wsCenteredLargeN_of_L3_L4 (h3 : WSGridIncrementsStmt) (h4 : WSMobileBlockStmt) :
    WSCenteredLargeNStmt :=
  wsCenteredLargeN_of_lanes wsReplacementGap wsJComparison h3 h4

end RieszPoincare.Providers.WSLarge
