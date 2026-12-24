module

public import RieszPoincare.Providers.PlanarMain.Top
public import RieszPoincare.Providers.PlanarCount.DirMain
public import RieszPoincare.Providers.PlanarCount.ModulusIBP
public import RieszPoincare.Providers.PlanarModulus.Count

@[expose] public section

set_option autoImplicit false

/-!
# Seal assembly for `th:planar` (orchestrator wiring)



`lineIBP`.  T-P2's `ModIBP.LineIBPStmt` is a verbatim script copy of `PlanarModulus.LineIBPStmt`;
the two are identified definitionally below.
-/

namespace RieszPoincare.Providers.PlanarSeal

/-- T-P2's line integration by parts, at T-P3's statement. -/
theorem lineIBP' : RieszPoincare.Providers.PlanarModulus.LineIBPStmt :=
  RieszPoincare.Providers.PlanarCount.lineIBP

/-- B.4 counting estimate, unconditional. -/
theorem countModulus : RieszPoincare.Providers.PlanarMain.CountModulusStmt :=
  RieszPoincare.Providers.PlanarModulus.countModulus_of_common lineIBP'

end RieszPoincare.Providers.PlanarSeal
