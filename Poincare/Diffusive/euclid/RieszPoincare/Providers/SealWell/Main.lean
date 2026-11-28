import RieszPoincare.Providers.SealWhole.Main
import RieszPoincare.Providers.EuclidWellCor.Prescribed

set_option autoImplicit false

/-! Seal area for `cor:prescribed#well` (orchestrator wiring). -/

namespace RieszPoincare.Providers.SealWell

/-- Micro-scale exclusion, re-exported for the `cor:prescribed#well` seal. -/
theorem micro : RieszPoincare.Providers.WholeMain.MicroExclusionStmt :=
  RieszPoincare.Providers.SealWhole.micro

end RieszPoincare.Providers.SealWell
