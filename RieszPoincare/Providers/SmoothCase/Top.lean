module

public import RieszPoincare.Providers.SmoothCase.Main
public import RieszPoincare.Providers.SmoothCase.BadMain
public import RieszPoincare.Providers.SmoothCase.ShrinkingMain

@[expose] public section

set_option autoImplicit false

/-!
# Top-level smooth-case assembly (`thm:scoreextension#smooth-case`, source L1548–L1566)

`scoreExtensionSmooth_of_bulk`: the smooth case follows from three remaining source-node
interfaces — the centered assertion of `prop:periodic-bulk` (L4336–L4353, owned by the
periodic-bulk lane), `thm:scoreextension#macro-levels` (L1553–L1560) and
`thm:scoreextension#shrinking-levels` (L1560–L1564).  `eq:bad` is discharged
(`eqBad_of_bulk`), and `#shrinking-levels` is discharged from `eq:middle` and `eq:microsum`
(`shrinkingLevels_of_parts`), giving `scoreExtensionSmooth_of_leaves`.  Composing with the audited-pending `Mollify.scoreExtension_of_smooth` gives
the frozen statement's type.
-/

namespace RieszPoincare.Providers.SmoothCase

/-- **Smooth case of `thm:scoreextension`**, conditional on `PeriodicBulkCentered`,
`MacroLevelsStmt` and `ShrinkingLevelsStmt`. -/
theorem scoreExtensionSmooth_of_bulk (hB : PeriodicBulkCentered) (hmac : MacroLevelsStmt)
    (hshr : ShrinkingLevelsStmt) : Mollify.ScoreExtensionSmooth :=
  scoreExtensionSmooth_of_parts (eqBad_of_bulk hB) hmac hshr

/-- **Smooth case of `thm:scoreextension`**, conditional on the leaf interfaces
`PeriodicBulkCentered` (`prop:periodic-bulk`), `MacroLevelsStmt`
(`thm:scoreextension#macro-levels`), `MiddleStmt` (`eq:middle`) and `MicrosumStmt`
(`eq:microsum`). -/
theorem scoreExtensionSmooth_of_leaves (hB : PeriodicBulkCentered) (hmac : MacroLevelsStmt)
    (hmid : MiddleStmt) (hmic : MicrosumStmt) : Mollify.ScoreExtensionSmooth :=
  scoreExtensionSmooth_of_bulk hB hmac (shrinkingLevels_of_parts hmid hmic)

end RieszPoincare.Providers.SmoothCase
