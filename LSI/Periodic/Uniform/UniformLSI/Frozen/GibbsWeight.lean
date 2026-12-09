
module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.PairEnergy

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- Unnormalized density of (1.2) with respect to `m^{⊗N}`:
`exp[-(β/N) ∑_{i<j} g(x_i - x_j)] ∏_i q_i(x_i)`. -/
noncomputable def gibbsWeight {d N : ℕ} (g : Torus d → ℝ) (β : ℝ)
    (q : Fin N → Torus d → ℝ) (X : Config d N) : ℝ :=
  Real.exp (-(β / N) * pairEnergy g X) * ∏ i, q i (X i)

end UniformLSI

end
