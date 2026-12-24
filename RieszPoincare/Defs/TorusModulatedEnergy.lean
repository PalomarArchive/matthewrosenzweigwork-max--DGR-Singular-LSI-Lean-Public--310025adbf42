module

public import Tablet.CanonicalLaw
public import Tablet.SmoothCore
public import Tablet.CoordinateGradient
public import Tablet.BackgroundPairMean
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import RieszPoincare.Defs.torusEmpirical
public import RieszPoincare.Defs.torusOffDiagPairing

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal (3.5), main L1704–1707): `F_N(X,μ) = ½ ∬_{x≠y} g(x-y) d(μ_N-μ)^{⊗2}`, the
signed product expanded bilinearly into its four positive-measure pieces; `μ` is the density
of the prescribed measure w.r.t. Haar measure, `g = RieszKernel d s a 0`. -/
noncomputable def TorusModulatedEnergy {d N : ℕ} (μ : UnitAddTorus (Fin d) → ℝ) (s a : ℝ)
    (X : Configuration d N) : ℝ :=
  let g := RieszKernel d s a 0
  let μN := torusEmpirical X
  let ν := (volume : Measure (UnitAddTorus (Fin d))).withDensity (fun x => ENNReal.ofReal (μ x))
  (1 / 2) * (torusOffDiagPairing g μN μN - torusOffDiagPairing g μN ν
    - torusOffDiagPairing g ν μN + torusOffDiagPairing g ν ν)

end RieszPoincareDraft
