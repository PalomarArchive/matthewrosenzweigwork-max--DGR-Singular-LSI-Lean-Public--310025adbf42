module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.FreqSq
public import UniformLSI.Frozen.Kernel
public import UniformLSI.Lib.Kernel.Characterization

/-!
# Proof of `UniformLSI.kernel_characterization`

This module supplies the proof of `UniformLSI.kernel_characterization`.


-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Provider

/-- Exact source characterization of `g_ε` (`g_ε = e^{εΔ} g`):
integrable on `(𝕋^d, m)`, Fourier coefficients `0` at `k = 0` and
`a (2π|k|)^{s-d} e^{-4π²|k|²ε}` otherwise, and these determine it up to `m`-null sets. -/
theorem kernel_characterization (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) :
    Integrable (kernel d s a hd hs hsd ha ε) (torusHaar d) ∧
    (∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (fun x => (kernel d s a hd hs hsd ha ε x : ℂ)) k =
        if k = 0 then 0 else
          ((a * (2 * Real.pi * Real.sqrt (freqSq k)) ^ (s - d) *
            Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (ε : ℝ))) : ℝ) : ℂ)) ∧
    (∀ h : Torus d → ℝ, Integrable h (torusHaar d) →
      (∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff (fun x => (h x : ℂ)) k =
        UnitAddTorus.mFourierCoeff (fun x => (kernel d s a hd hs hsd ha ε x : ℂ)) k) →
      h =ᵐ[torusHaar d] kernel d s a hd hs hsd ha ε) :=
  UniformLSI.Lib.Kernel.kernel_characterization' d s a hd hs hsd ha ε

end UniformLSI.Provider

end
