module

public import RieszPoincare.Providers.SmoothCase.MBZeroDens.ZeroBeta
public import RieszPoincare.Providers.SmoothCase.MBZeroDens.DensityReg

@[expose] public section

set_option autoImplicit false

/-!
# `MBZeroDens`: the single-measure nodes `eq:macrobnd#zero-beta-case` and
`eq:macrobnd#density-regularity`

* `MBZeroDens.zeroBetaCase : MacroBnd.ZeroBetaCaseStmt` (`ZeroBeta.lean`);
* `MBZeroDens.densityRegularity : MacroBnd.DensityRegularityStmt` (`DensityReg.lean`).
-/

namespace RieszPoincare.Providers.SmoothCase.MBZeroDens

open RieszPoincare.Providers.SmoothCase.MacroBnd

/-- Both single-measure nodes. -/
theorem zeroBetaCase_and_densityRegularity : ZeroBetaCaseStmt ∧ DensityRegularityStmt :=
  ⟨zeroBetaCase, densityRegularity⟩

end RieszPoincare.Providers.SmoothCase.MBZeroDens
