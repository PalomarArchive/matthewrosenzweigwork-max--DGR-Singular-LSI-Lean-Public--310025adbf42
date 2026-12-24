module

public import RieszPoincare.Providers.SealScore.Main
public import RieszPoincare.Providers.TorusPI.ThPi

@[expose] public section

set_option autoImplicit false

/-! Seal area for `th:pi` (orchestrator wiring). -/

namespace RieszPoincare.Providers.SealPi

/-- `eq:middle`, re-exported for the `th:pi` seal. -/
theorem middle : RieszPoincare.Providers.SmoothCase.MiddleStmt := RieszPoincare.Providers.SealScore.middle

end RieszPoincare.Providers.SealPi
