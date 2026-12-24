module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.HeatKernel
public import UniformLSI.Lib.Kernel.Integrable

/-!
# Proof of `UniformLSI.kernel_integrand_integrable`

This module supplies the proof of `UniformLSI.kernel_integrand_integrable`.


-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Provider

/-- Off the exceptional collision point, the time integrand of (2.1) is integrable (the Bochner
fallback is inactive pointwise). -/
theorem kernel_integrand_integrable (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) (x : Torus d) (hx : ε ≠ 0 ∨ x ≠ 0) :
    Integrable (fun t : Set.Ioi (0 : ℝ) => (t : ℝ) ^ (((d : ℝ) - s) / 2 - 1) *
        (heatKernel d ⟨(t : ℝ) + ε, add_pos_of_pos_of_nonneg t.2 ε.2⟩ x - 1))
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) :=
  UniformLSI.Lib.Kernel.kernel_integrand_integrable' d s a hd hs hsd ha ε x hx

end UniformLSI.Provider

end
