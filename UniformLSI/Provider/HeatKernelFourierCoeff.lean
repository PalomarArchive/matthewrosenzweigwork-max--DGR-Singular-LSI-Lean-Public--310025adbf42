module

public import Mathlib
public import UniformLSI.Frozen.FreqSq
public import UniformLSI.Lib.Port.HeatKernel
public import UniformLSI.Frozen.HeatKernel

/-!
# Proof of `UniformLSI.heatKernel_fourierCoeff`

This module supplies the proof of `UniformLSI.heatKernel_fourierCoeff`.


-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open UniformLSI

/-- Heat kernel: Fourier coefficients `e^{-4π²|k|²t}` (the defining property of `e^{tΔ}`). -/
theorem UniformLSI.Provider.heatKernel_fourierCoeff (d : ℕ) (t : Set.Ioi (0 : ℝ))
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => (heatKernel d t x : ℂ)) k =
      (Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (t : ℝ))) : ℂ) :=
  UniformLSI.Lib.Port.heatKernel_fourierCoeff' d t k

end
