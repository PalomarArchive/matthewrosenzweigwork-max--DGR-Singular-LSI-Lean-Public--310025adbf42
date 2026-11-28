import RieszPoincare.Providers.BgIbp.Parts
import RieszPoincare.Providers.BgZone.Parts
import RieszPoincare.Providers.BgZone.Zone
import RieszPoincare.Providers.BgTest.Main
import RieszPoincare.Providers.BgOne.Main
import RieszPoincare.Providers.PGainWire.Main

set_option autoImplicit false

/-! Formal statement. -/

namespace RieszPoincare.Providers.RperturbWire

open RieszPoincare.Providers

/-- `BgIbp.PBgLocalStep` (cor:Rperturb#local-background-terms). -/
theorem pBgLocal : BgIbp.PBgLocalStep :=
  BgZone.pBgLocal_of_parts BgZone.pBgZoneStep BgTest.pBgTestStep BgOne.pBgOneBodyStep

/-- `Rperturb.PRmesoStmt` (eq:Rmeso for V₀ − b). -/
theorem pRmeso : Rperturb.PRmesoStmt :=
  BgIbp.pRmeso_of_parts PGainWire.pDriftGain pBgLocal

end RieszPoincare.Providers.RperturbWire
