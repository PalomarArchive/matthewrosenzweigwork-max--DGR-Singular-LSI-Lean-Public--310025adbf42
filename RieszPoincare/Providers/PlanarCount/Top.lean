module

public import RieszPoincare.Providers.PlanarCount.DirMain
public import RieszPoincare.Providers.PlanarMain.Top

@[expose] public section

/-!
# `th:planar#condition-1` from the proved B.3 counting estimate

`countDirectionalSmooth : CountDirectionalSmoothStmt` discharges the first interface of
`th_planar_of_counts`; with `directionalPI_of_smooth` this gives conjunct (1) of the frozen
`th:planar` anchor (`DirectionalPIStmt`).
-/

set_option autoImplicit false

namespace RieszPoincare.Providers.PlanarCount

/-- **`th:planar#condition-1`** (alternative (1) of `th:planar`). -/
theorem directionalPI : RieszPoincare.Providers.PlanarMain.DirectionalPIStmt :=
  RieszPoincare.Providers.PlanarMain.directionalPI_of_smooth countDirectionalSmooth

end RieszPoincare.Providers.PlanarCount
