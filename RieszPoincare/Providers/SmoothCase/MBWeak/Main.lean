module

public import RieszPoincare.Providers.SmoothCase.MBWeak.CylinderIbp
public import RieszPoincare.Providers.SmoothCase.MBWeak.Localization

@[expose] public section

set_option autoImplicit false

/-!
# `eq:weak` (L769–L773)

`weak : WeakStmt` — PROVED, from `cylinderIbp` (`eq:weak#cylinder-ibp`), `localization`
(`eq:weak#localization`), `diagonalCutoff2` (`eq:macrobnd#diagonal-cutoff`, two-variable form),
`smallBetaSingular` (`eq:weak#small-beta-singular`) and `limitUEnergy`
(`eq:macrobnd#limit-u-energy`) through `weak_of_parts`.
-/

namespace RieszPoincare.Providers.SmoothCase.MBWeak

open RieszPoincare.Providers.SmoothCase.MacroBnd

/-- **`eq:weak`** (L769–L773). -/
theorem weak : WeakStmt := weak_of_parts cylinderIbp localization

end RieszPoincare.Providers.SmoothCase.MBWeak
