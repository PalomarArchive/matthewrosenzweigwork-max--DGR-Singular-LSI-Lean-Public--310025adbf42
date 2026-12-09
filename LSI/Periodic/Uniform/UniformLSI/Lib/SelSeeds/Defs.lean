module

public import Mathlib
public import UniformLSI.Lib.Seeds.Defs
public import UniformLSI.Lib.ReplGap.Defs

/-!
# Definitions for `lem:sel-seeds`

The selection cutoff `IsSelCutoff`, the capped retained score `seedScore` and the seed
probability `seedProb` of `sec:heat-selection`.
Namespace `UniformLSI.Lib.SelSeeds`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState
  UniformLSI.Lib.ReplGap UniformLSI.Lib.Seeds

noncomputable section

/-- The selection cutoff of `sec:heat-selection`: smooth, increasing, `θ = 0` on `(-∞, 1/2]`,
`θ = 1` on `[1 - e⁻¹, ∞)`, and `θ'² ≤ Cθ θ (1 - θ)`. -/
def IsSelCutoff (θ : ℝ → ℝ) (Cθ : ℝ) : Prop :=
  ContDiff ℝ ∞ θ ∧ Monotone θ ∧ (∀ x, x ≤ 1 / 2 → θ x = 0) ∧
    (∀ x, 1 - Real.exp (-1) ≤ x → θ x = 1) ∧ ∀ x, deriv θ x ^ 2 ≤ Cθ * (θ x * (1 - θ x))

/-- `R_i = ∑_{retained} (1 - e^{-a_j})`: cap the pair values `λ G(x_i - x_j)`, `j ≠ i`, at `L`,
delete the `k` largest capped values (all if fewer exist), and sum `1 - e^{-c/(2T)}` over the
retained capped values `c`. -/
def seedScore {d N : ℕ} (G : Torus d → ℝ) (lam L T : ℝ) (k : ℕ) (X : Config d N) (i : Fin N) :
    ℝ :=
  (((((Finset.univ.erase i).val.map fun j => min (lam * G (X i - X j)) L).sort (· ≥ ·)).drop k).map
    fun c => 1 - Real.exp (-(c / (2 * T)))).sum

/-- The seed probability `p_i = θ(R_i)`. -/
def seedProb {d N : ℕ} (θ : ℝ → ℝ) (G : Torus d → ℝ) (lam L T : ℝ) (k : ℕ) (X : Config d N)
    (i : Fin N) : ℝ :=
  θ (seedScore G lam L T k X i)

end

end UniformLSI.Lib.SelSeeds

end
