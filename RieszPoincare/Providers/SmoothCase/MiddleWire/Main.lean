module

public import RieszPoincare.Providers.SmoothCase.MidEqV.Bounds
public import RieszPoincare.Providers.SmoothCase.MidTestCost.TestCost
public import RieszPoincare.Providers.SmoothCase.MidFreq.Main
public import RieszPoincare.Providers.SmoothCase.MPRewrite.PlainCov
public import RieszPoincare.Providers.SmoothCase.MPRewrite.Rewrite
public import RieszPoincare.Providers.SmoothCase.MPBandFar.Band
public import RieszPoincare.Providers.SmoothCase.MPBandFar.Far
public import RieszPoincare.Providers.SmoothCase.MPBgIbp.Step
public import RieszPoincare.Providers.SmoothCase.MidPoint.Assembly
public import RieszPoincare.Providers.SmoothCase.MidPoint.Close
public import RieszPoincare.Providers.SmoothCase.MidPoint.OneBody
public import RieszPoincare.Providers.SmoothCase.MiddleCore.Assembly
public import RieszPoincare.Providers.SmoothCase.Middle.Assembly
public import RieszPoincare.Providers.SmoothCase.ScoreWire.Main

@[expose] public section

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
