import RieszPoincare.Providers.EuclidPosCore.ForceStep
import RieszPoincare.Providers.EuclidPosCore.PlancherelStep
import RieszPoincare.Providers.EuclidPosCore.Well

/-!
# `StationaryPosCore` (lane E-23): proved

`stationaryPosCore := posCore_of_steps plancherelStep forceStep logDensityStep wellWeakStep`, and
hence `stationarySolution : StationarySolutionStmt` via E-17's `stationarySolution_of_posCore`.
-/

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidStationary RieszPoincare.EuclidMacroCore

/-- **`StationaryPosCore`** (the `β > 0` residual of `StationarySolutionStmt`). -/
theorem stationaryPosCore : StationaryPosCore :=
  posCore_of_steps plancherelStep forceStep logDensityStep wellWeakStep

/-- **`StationarySolutionStmt`** (`pr:macroeu#desymmetrized-equation`, `#anchored-ball-poincare`,
`#log-density-fixed-point`). -/
theorem stationarySolution : StationarySolutionStmt :=
  stationarySolution_of_posCore stationaryPosCore

end RieszPoincare.EuclidPosCore
