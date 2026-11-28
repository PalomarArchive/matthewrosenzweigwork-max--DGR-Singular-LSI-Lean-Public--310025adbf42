import RieszPoincare.Providers.Rperturb.Main
import RieszPoincare.Providers.RperturbWire.Main
import RieszPoincare.Providers.PFTR.Main
import RieszPoincare.Providers.PConfining.Main
import RieszPoincare.Providers.PShear.Main
import RieszPoincare.Providers.PAnnular.Main
import RieszPoincare.Providers.PFixedScale.Assembly
import RieszPoincare.Providers.PFixedScale.DensityBound
import RieszPoincare.Providers.PLimLog.Assembly
import RieszPoincare.Providers.MarkRep.Represent
import RieszPoincare.Providers.MarkLog.Assembly

set_option autoImplicit false

/-! Seal area for `cor:Rperturb` (orchestrator wiring, term-only): the four open nodes of
`Rperturb.cor_Rperturb_of_nodes`, each from audited integrated providers. -/

namespace RieszPoincare.Providers.SealRperturb

open RieszPoincare.Providers

/-- Formal statement. -/
theorem limitLog : PFixedScale.PLimitLogEquationStmt :=
  PLimLog.pLimitLogEquation_of_detSteps MarkRep.markRepresentStep MarkLog.markedLogDensityStep

/-- Formal statement. -/
theorem fixedScale : Rperturb.PFixedScaleExclusionStmt :=
  PFixedScale.pFixedScale_of_lanes PShear.pGlobalShearMoment PAnnular.pAnnularRegularity limitLog
    PFixedScale.pUniformDensityBound

/-- Formal statement. -/
theorem failingTest : EuclidBulk.EuclideanBulkStmt → Rperturb.PFailingTestReductionStmt :=
  PFTR.pFailingTestReduction PConfining.pConfiningEstimate

end RieszPoincare.Providers.SealRperturb
