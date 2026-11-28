import RieszPoincare.Providers.PFTR.BoundedN
import RieszPoincare.Providers.PFTR.SymmetrizeMain

set_option autoImplicit false

/-!
# Input (i) of `cor:Rperturb#smooth-background-extension`: the perturbed failing-test reduction

Source L3332–L3343 (`sec:closeeu#failing-test-reduction`) run for `V = V₀ − b` (L3651–L3655).

(EuclideanBulkStmt → PFailingTestReductionStmt)`; the `PConfiningEstimateStmt` premise is used
only in the bounded-`N` exclusion (`pBoundedNExclusion`), where the audited `th:whole` proof
(`WholeFTR/Main.lean`, sha256 8e15ff5e58f678a1b486f54914d264a771db3bbb6c19c6272c814b32bfef0323)
uses `wholeTailCore`. Assembly as in `WholeFTR.failingTestReduction_of_bulk`, with
`ftr_of_steps` ↦ `pftr_of_steps`, `referenceDensityBounds` ↦ `qbReferenceDensityBounds`,
`uniformCubePoincare` ↦ `qbUniformCubePoincare`, `boundedNExclusion` ↦ `pBoundedNExclusion hCE`,
`symmetrizedCutoff` ↦ `qbSymmetrizedCutoff`.
-/

namespace RieszPoincare.Providers.PFTR

open RieszPoincare.Providers.EuclidBulk
open RieszPoincare.Providers.Rperturb (PConfiningEstimateStmt PFailingTestReductionStmt)

/-- **Input (i) of `cor:Rperturb#smooth-background-extension`** (`sec:closeeu#failing-test-reduction`
-/
theorem pFailingTestReduction (hCE : PConfiningEstimateStmt) :
    EuclideanBulkStmt → PFailingTestReductionStmt := fun hB =>
  pftr_of_steps hB qbReferenceDensityBounds qbUniformCubePoincare (pBoundedNExclusion hCE)
    qbSymmetrizedCutoff

end RieszPoincare.Providers.PFTR
