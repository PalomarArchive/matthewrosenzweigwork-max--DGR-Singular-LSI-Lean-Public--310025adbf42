module

public import RieszPoincare.Providers.SmoothCase.MiddleWire.Main
public import RieszPoincare.Providers.SmoothCase.MPCloseCut.Close
public import RieszPoincare.Providers.TorusPI.ThPi

@[expose] public section

set_option autoImplicit false

/-! Seal area for `thm:scoreextension` (orchestrator wiring): `eq:middle` unconditionally. -/

namespace RieszPoincare.Providers.SealScore

/-- `eq:middle` (`MiddleStmt`), from the audited step proofs and T-S19's `closeStmt`, `cutoffProfile`. -/
theorem middle : RieszPoincare.Providers.SmoothCase.MiddleStmt :=
  RieszPoincare.Providers.SmoothCase.MiddleWire.middle_of_close_cutoff
    RieszPoincare.Providers.SmoothCase.MPCloseCut.closeStmt
    RieszPoincare.Providers.SmoothCase.MPCloseCut.cutoffProfile

end RieszPoincare.Providers.SealScore
