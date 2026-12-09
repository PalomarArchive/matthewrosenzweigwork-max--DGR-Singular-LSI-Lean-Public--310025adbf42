

module

public import Mathlib
public import UniformLSI.Frozen.FreqSq
public import UniformLSI.Frozen.HeatKernel
import UniformLSI.Provider.HeatKernelFourierCoeff

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- Heat kernel: Fourier coefficients `e^{-4π²|k|²t}` (the defining property of `e^{tΔ}`). -/
theorem heatKernel_fourierCoeff (d : ℕ) (t : Set.Ioi (0 : ℝ)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => (heatKernel d t x : ℂ)) k =
      (Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (t : ℝ))) : ℂ) :=

  by exact UniformLSI.Provider.heatKernel_fourierCoeff d t k



end UniformLSI

end

