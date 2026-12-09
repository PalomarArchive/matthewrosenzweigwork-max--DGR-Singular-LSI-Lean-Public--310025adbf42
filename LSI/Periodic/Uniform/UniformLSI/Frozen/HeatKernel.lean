
module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.FreqSq

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- Heat kernel `p_t` of `e^{tΔ}` on `𝕋^d` for `t > 0`:
`p_t(x) = ∑_k e^{-4π²|k|²t} e^{2πi k·x}` (real part; the series is real by symmetry). -/
noncomputable def heatKernel (d : ℕ) (t : Set.Ioi (0 : ℝ)) (x : Torus d) : ℝ :=
  ∑' k : Fin d → ℤ,
    Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (t : ℝ))) * (UnitAddTorus.mFourier k x).re

end UniformLSI

end
