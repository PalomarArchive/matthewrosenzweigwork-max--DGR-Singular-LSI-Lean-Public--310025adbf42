import RieszPoincare.Providers.WSGrid.Assembly
import RieszPoincare.Providers.WSGrid.Interp
import RieszPoincare.Providers.WSGrid.CellMass

/-!
# Lane L3 `WSGridIncrementsStmt` (E-44)

`wsGridIncrements : WSGridIncrementsStmt`, eq:eu-grid-increments on the unclamped grid of `ℝ^d`
(source L2435–L2490 with L3700–L3710), from the three sub-steps
`wsZLower` (L2325), `wsCellLower` (L2438–L2441) and `wsUnclampedGridPI` (`eq:eu-weighted-grid`
on `ℤ^d`) via `wsGridIncrements_of_steps`.
-/

set_option autoImplicit false

namespace RieszPoincare.Providers.WSGrid

open RieszPoincare.Providers.WSLarge

/-- **L3 `WSGridIncrementsStmt`**. -/
theorem wsGridIncrements : WSGridIncrementsStmt :=
  wsGridIncrements_of_steps wsZLower wsCellLower wsUnclampedGridPI

end RieszPoincare.Providers.WSGrid
