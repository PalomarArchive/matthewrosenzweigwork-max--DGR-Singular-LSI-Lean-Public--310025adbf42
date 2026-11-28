import RieszPoincare.Providers.SealBProf.Main
import RieszPoincare.Providers.CPGap.Main

set_option autoImplicit false

/-! Seal area for `cor:prescribed#gap` (orchestrator wiring, term-only): the five
thm:boundedprofile component statements, re-exported from the `SealBProf` area and audited providers. -/

namespace RieszPoincare.Providers.SealCPGap

open RieszPoincare.Providers RieszPoincare.Providers.BoundedProfile

theorem wholeSpaceBulk : WholeSpaceBulkStmt := BPBulkWire.wholeSpaceBulk
theorem fixedNGap : FixedNGapStmt := BPBulkWire.fixedNGap
theorem fixedLevel : BPFixedLevelExclusionStmt := SealBProf.fixedLevel
theorem intermediate : BPIntermediateExclusionStmt := SealBProf.intermediate
theorem micro : BPMicroExclusionStmt := BPExclusion.bpMicroExclusion

end RieszPoincare.Providers.SealCPGap
