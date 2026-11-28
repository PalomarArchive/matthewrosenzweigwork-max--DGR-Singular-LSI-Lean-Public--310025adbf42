import RieszPoincare.Providers.EuclidBulkCore.Assembly
import RieszPoincare.Providers.EuclidBulkCore.JComparison
import RieszPoincare.Providers.EuclidBulkCore.SmallN

/-!
# Current reduction of `pr:euclidean-bulk` (E-13)

With `#J-comparison` (`jComparison`) and the small-`N` case (`smallN_of_osc`) proved, the
centered core and the whole proposition reduce to the two open top-level nodes
`#replacement-gap`, `#conditional-variance-sum` and the E-14 oscillation lemma.
-/

set_option autoImplicit false

namespace RieszPoincare.Providers.EuclidBulkCore

open RieszPoincare.Providers.EuclidBulk

theorem euclideanCenteredCore_of_open (hosc : LocLipOscillationStmt)
    (hgap : ReplacementGapStmt) (hcv : CondVarSumStmt) : EuclideanCenteredCore :=
  euclideanCenteredCore_of_parts hgap jComparison hcv (smallN_of_osc hosc)

theorem euclideanBulk_of_open (hosc : LocLipOscillationStmt)
    (hgap : ReplacementGapStmt) (hcv : CondVarSumStmt) : EuclideanBulkStmt :=
  euclideanBulk_of_core (euclideanCenteredCore_of_open hosc hgap hcv)

end RieszPoincare.Providers.EuclidBulkCore
