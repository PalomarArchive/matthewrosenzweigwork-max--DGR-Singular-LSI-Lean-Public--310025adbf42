import RieszPoincare.Providers.EuclidMacroCore.Tightness

/-!
# `pr:macroeu` from the remaining open nodes

With `empiricalTightness` (proved) plugged into `macroEuCore_of_parts`, the residual of
`pr:macroeu` is exactly the three limit nodes and the E-10 kernel-positivity premise.
-/

namespace RieszPoincare.EuclidMacroCore

open RieszPoincare.EuclidMacro

/-- `MacroEuCore` from the three open limit nodes and `RieszKernelPSD`. -/
theorem macroEuCore_of_limitNodes (hR : LimitRegularityStmt) (hF : LimitFirstOrderStmt)
    (hS : StationarySolutionStmt)
    (hpsd : ∀ (d : ℕ) (s b : ℝ), KernelRange d s b → RieszKernelPSD d s b) : MacroEuCore :=
  macroEuCore_of_parts empiricalTightness hR hF hS hpsd

/-- `MacroEuStmt` (`pr:macroeu`) from the three open limit nodes and `RieszKernelPSD`. -/
theorem macroEu_of_limitNodes (hR : LimitRegularityStmt) (hF : LimitFirstOrderStmt)
    (hS : StationarySolutionStmt)
    (hpsd : ∀ (d : ℕ) (s b : ℝ), KernelRange d s b → RieszKernelPSD d s b) : MacroEuStmt :=
  macroEu_of_core (macroEuCore_of_limitNodes hR hF hS hpsd)

end RieszPoincare.EuclidMacroCore
