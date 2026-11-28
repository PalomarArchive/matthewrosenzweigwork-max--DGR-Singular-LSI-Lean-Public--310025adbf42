import RieszPoincare.Providers.WholeRmeso.Main
import RieszPoincare.Providers.WholeRmesoFreq.Main
import RieszPoincare.Providers.WholeRmesoDrift.Assembly
import RieszPoincare.Providers.WholeRmesoTest.Main

set_option autoImplicit false

/-! `eq:Rmeso` wiring (orchestrator): `RmesoStmt` from the three audited/under-audit step proofs. -/

namespace RieszPoincare.Providers.RmesoWire

/-- Formal statement. -/
theorem rmeso : RieszPoincare.Providers.WholeMain.RmesoStmt :=
  RieszPoincare.Providers.WholeRmeso.rmeso_of_remaining
    RieszPoincare.Providers.WholeRmesoFreq.frequencyLimitStep
    RieszPoincare.Providers.WholeRmesoDrift.driftStep
    RieszPoincare.Providers.WholeRmesoTest.testCostStep

end RieszPoincare.Providers.RmesoWire
