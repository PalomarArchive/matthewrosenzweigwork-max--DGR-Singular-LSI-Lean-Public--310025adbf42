import RieszPoincare.Providers.WholeRmeso.CoreAssembly
import RieszPoincare.Providers.WholeRmeso.Field

set_option autoImplicit false

/-!
# `eq:Rmeso` (`RmesoStmt`) from the remaining core steps

`rmeso_of_remaining : FrequencyLimitStep → DriftStep → TestCostStep → RmesoStmt`, with
`FieldStep` (`sec:Rlocal#newtonian-field`) proved in `Field.lean` and the selection steps
(`sec:Rlocal#center-window`, `#occupation-envelope`, `#softmax-selection-weights`, `eq:Rsoft`), the
cell-weighted integration by parts with `eq:first` and the final summation proved in
`Selection.lean`, `CoreAssembly.lean`, `Assembly.lean`.
-/

namespace RieszPoincare.Providers.WholeRmeso

open RieszPoincare.Providers.WholeMain

/-- **`eq:Rmeso`** conditional on `sec:Rlocal#frequency-collision-limit` (`FrequencyLimitStep`),
`eq:Rdrift`/`eq:Rplain-divergence` (`DriftStep`) and the test-derivative costs
(`TestCostStep`). -/
theorem rmeso_of_remaining (hFL : FrequencyLimitStep) (hD : DriftStep) (hT : TestCostStep) :
    RmesoStmt :=
  rmeso_of_core fieldStep hFL hD hT

end RieszPoincare.Providers.WholeRmeso
