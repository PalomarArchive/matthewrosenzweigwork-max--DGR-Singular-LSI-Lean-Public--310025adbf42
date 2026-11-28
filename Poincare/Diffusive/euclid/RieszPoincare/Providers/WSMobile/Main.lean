import RieszPoincare.Providers.WSMobile.Cell
import RieszPoincare.Providers.WSMobile.Slot
import RieszPoincare.Providers.WSMobile.Block

/-!
# Lane L4 (E-45): `WSLarge.WSMobileBlockStmt`

Source L2491–L2503 on `Ω = ℝ^d` (L3705–L3710): mobile blocks with the near cluster moved jointly



`wsMobileBlock : WSMobileBlockStmt` from
* `wsSlot : WSSlotStmt`, `wsTagUpper : WSTagUpperStmt`, `wsBlockPoincare : WSBlockPoincareStmt`;
* `wsCellBlock_of_parts` (one cell) and `wsMobileBlock_of_cell` (overlap).
-/

set_option autoImplicit false

namespace RieszPoincare.Providers.WSMobile

open RieszPoincare.Providers.WSLarge

/-- **L4 `WSMobileBlockStmt`** (L2491–L2503 on `ℝ^d`). -/
theorem wsMobileBlock : WSMobileBlockStmt :=
  wsMobileBlock_of_cell (wsCellBlock_of_parts wsSlot wsTagUpper wsBlockPoincare)

end RieszPoincare.Providers.WSMobile
