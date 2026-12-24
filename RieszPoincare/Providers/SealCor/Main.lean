module

public import RieszPoincare.Providers.SealScore.Main
public import RieszPoincare.Providers.TorusPI.Prescribed

@[expose] public section

set_option autoImplicit false

/-! Seal area for `cor:prescribed#torus` (orchestrator wiring). -/

namespace RieszPoincare.Providers.SealCor

/-- `eq:middle`, re-exported for the `cor:prescribed#torus` seal. -/
theorem middle : RieszPoincare.Providers.SmoothCase.MiddleStmt := RieszPoincare.Providers.SealScore.middle

end RieszPoincare.Providers.SealCor
