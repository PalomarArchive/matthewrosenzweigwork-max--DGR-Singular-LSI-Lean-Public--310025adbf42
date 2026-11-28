import RieszPoincare.Providers.SmoothCase.MidEqV.Bounds
import RieszPoincare.Providers.SmoothCase.MidTestCost.TestCost
import RieszPoincare.Providers.SmoothCase.MidFreq.Main
import RieszPoincare.Providers.SmoothCase.MPRewrite.PlainCov
import RieszPoincare.Providers.SmoothCase.MPRewrite.Rewrite
import RieszPoincare.Providers.SmoothCase.MPBandFar.Band
import RieszPoincare.Providers.SmoothCase.MPBandFar.Far
import RieszPoincare.Providers.SmoothCase.MPBgIbp.Step
import RieszPoincare.Providers.SmoothCase.MidPoint.Assembly
import RieszPoincare.Providers.SmoothCase.MidPoint.Close
import RieszPoincare.Providers.SmoothCase.MidPoint.OneBody
import RieszPoincare.Providers.SmoothCase.MiddleCore.Assembly
import RieszPoincare.Providers.SmoothCase.Middle.Assembly
import RieszPoincare.Providers.SmoothCase.ScoreWire.Main

set_option autoImplicit false

/-!
# eq:middle wiring (orchestrator): `MiddleStmt` from the audited step proofs, conditional only on
`CloseStmt` and `CutoffProfileStmt` (T-S19).
-/

namespace RieszPoincare.Providers.SmoothCase.MiddleWire

open RieszPoincare.Providers.SmoothCase

theorem middle_of_close_cutoff (hc : MiddleCore.CloseStmt) (hp : MiddleCore.CutoffProfileStmt) :
    MiddleStmt :=
  Middle.middle_of_integrated
    (MiddleCore.middleIntegrated_of_parts MidEqV.eqV MidFreq.frequencyLimit
      (MiddleCore.MidPoint.middlepoint_of_steps MPRewrite.rewriteStep
        (MiddleCore.MidPoint.closeStep_of_close hc) MPBandFar.bandStep MPBandFar.farStep
        (MiddleCore.MidPoint.oneBodyStep_of hp MPRewrite.plainCovariance)
        MiddleCore.MidPoint.BgIbp.backgroundIBPStep MidFreq.frequencyLimit)
      MidTestCost.testDerivativeCosts)

theorem scoreExtensionSmooth_of_close_cutoff (hc : MiddleCore.CloseStmt)
    (hp : MiddleCore.CutoffProfileStmt) : Mollify.ScoreExtensionSmooth :=
  ScoreWire.scoreExtensionSmooth_of_middle (middle_of_close_cutoff hc hp)

end RieszPoincare.Providers.SmoothCase.MiddleWire
