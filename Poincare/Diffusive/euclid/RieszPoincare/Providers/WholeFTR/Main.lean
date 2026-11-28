import RieszPoincare.Providers.WholeFTR.BoundedN
import RieszPoincare.Providers.EuclidBulkWire.Main

set_option autoImplicit false

/-!
# `sec:closeeu#failing-test-reduction` (source L3332–L3343)

`failingTestReduction_of_bulk` is the premise form consumed by
`WholeMain.th_whole_of_open_parts` (`EuclideanBulkStmt → FailingTestReductionStmt`);
`failingTestReduction` discharges the premise with the proved `EuclidBulkWire.euclideanBulk`.
-/

namespace RieszPoincare.Providers.WholeFTR

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain

/-- **`sec:closeeu#failing-test-reduction`**, premise form. -/
theorem failingTestReduction_of_bulk (hB : EuclideanBulkStmt) : FailingTestReductionStmt :=
  ftr_of_steps hB referenceDensityBounds uniformCubePoincare boundedNExclusion symmetrizedCutoff

/-- **`sec:closeeu#failing-test-reduction`** (`FailingTestReductionStmt`). -/
theorem failingTestReduction : FailingTestReductionStmt :=
  failingTestReduction_of_bulk RieszPoincare.Providers.EuclidBulkWire.euclideanBulk

end RieszPoincare.Providers.WholeFTR
