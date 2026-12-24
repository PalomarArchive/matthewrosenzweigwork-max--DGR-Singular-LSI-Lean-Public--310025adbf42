module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.FreqSq
public import UniformLSI.Lib.Port.HeatKernel

/-!
# Proof of `UniformLSI.heatKernel_summable`

This module supplies the proof of `UniformLSI.heatKernel_summable`.


-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open UniformLSI

/-- The heat series converges at every point (the `tsum` fallback is inactive). -/
theorem UniformLSI.Provider.heatKernel_summable (d : ℕ) (t : Set.Ioi (0 : ℝ)) (x : Torus d) :
    Summable fun k : Fin d → ℤ =>
      Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (t : ℝ))) * (UnitAddTorus.mFourier k x).re :=
  UniformLSI.Lib.Port.heatKernel_summable' d t x

end
