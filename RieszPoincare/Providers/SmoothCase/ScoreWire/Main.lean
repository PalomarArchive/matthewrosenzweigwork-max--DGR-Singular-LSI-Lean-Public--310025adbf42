module

public import RieszPoincare.Providers.SmoothCase.Wiring
public import RieszPoincare.Providers.SmoothCase.Macro.Main
public import RieszPoincare.Providers.SmoothCase.MacroBnd.Assembly
public import RieszPoincare.Providers.SmoothCase.MacroBnd.UEnergy
public import RieszPoincare.Providers.SmoothCase.MBWeak.Main
public import RieszPoincare.Providers.SmoothCase.MBZeroDens.Main
public import RieszPoincare.Providers.SmoothCase.MBPairDist.PairTerm
public import RieszPoincare.Providers.SmoothCase.MBLogJensen.LogDensity
public import RieszPoincare.Providers.SmoothCase.MBLogJensen.Jensen
public import RieszPoincare.Providers.SmoothCase.MBFourier.MollifiedMolT
public import RieszPoincare.Providers.SmoothCase.MicroDilute.Main
public import RieszPoincare.Providers.AnnContinuum.Sign

@[expose] public section

set_option autoImplicit false

/-!
# Smooth-case wiring (orchestrator): `eq:macrobnd`, `MacroLevelsStmt`, and the smooth case of
`thm:scoreextension` conditional only on `MiddleStmt` (eq:middle).

-/

namespace RieszPoincare.Providers.SmoothCase.ScoreWire

open RieszPoincare.Providers.SmoothCase

/-- `eq:macrobnd`. -/
theorem macroBnd : Macro.MacroBndStmt :=
  MacroBnd.macroBnd_of_parts MBWeak.weak MBZeroDens.zeroBetaCase MacroBnd.limitUEnergy
    (MBFourier.fourierSobolev_of_far RieszPoincare.Providers.AnnContinuum.annLatticeFar)
    MBZeroDens.densityRegularity MBPairDist.pairTermId MBPairDist.distributionalEq
    MBLogJensen.logDensityH1 MBLogJensen.jensenSupBound

/-- `thm:scoreextension#macro-levels`. -/
theorem macroLevels : MacroLevelsStmt := Macro.macroLevels_of_macroBnd macroBnd

/-- Smooth case of `thm:scoreextension`, conditional only on `eq:middle`. -/
theorem scoreExtensionSmooth_of_middle (hmid : MiddleStmt) : Mollify.ScoreExtensionSmooth :=
  scoreExtensionSmooth_of_three macroLevels hmid MicroDilute.microsum

end RieszPoincare.Providers.SmoothCase.ScoreWire
