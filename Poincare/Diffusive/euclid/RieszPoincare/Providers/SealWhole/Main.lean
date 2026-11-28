import RieszPoincare.Providers.WholeMicroLevel.Main
import RieszPoincare.Providers.EuclidWellCor.ThWhole

set_option autoImplicit false

/-! Seal area for `th:whole` (orchestrator wiring): micro-scale exclusion, unconditionally. -/

namespace RieszPoincare.Providers.SealWhole

/-- `sec:Rlocal#micro-exclusion` (`MicroExclusionStmt`), from E-31's `microExclusion`. -/
theorem micro : RieszPoincare.Providers.WholeMain.MicroExclusionStmt :=
  RieszPoincare.Providers.WholeMicroLevel.microExclusion

end RieszPoincare.Providers.SealWhole
