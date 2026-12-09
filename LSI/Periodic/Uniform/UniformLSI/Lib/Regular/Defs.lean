module

public import Mathlib
public import UniformLSI.Lib.CondPI.Defs
public import UniformLSI.Lib.GroundState.Defs

/-!
# Definitions for the regular branch (`sec:regular-conditional`)

`RegularRange` (4.2), `pointCharges`, and the source/form bound `SourceForm` (4.1)
Namespace `UniformLSI.Lib.Regular`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Regular

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState

/-- The regular range (4.2), to be used together with `0 ≤ s` (and `2 ≤ d`):
`s < d - 2` or `(d, s) ∈ {(2,0), (3,1), (4,2)}`. -/
def RegularRange (d : ℕ) (s : ℝ) : Prop :=
  s < (d : ℝ) - 2 ∨ (d = 2 ∧ s = 0) ∨ (d = 3 ∧ s = 1) ∨ (d = 4 ∧ s = 2)

/-- Point charges `η = ∑_l γ_l δ_{x_l}`. -/
noncomputable def pointCharges {d : ℕ} {ι : Type} [Fintype ι] (γ : ι → ℝ≥0)
    (pin : ι → Torus d) : Measure (Torus d) :=
  ∑ l, (γ l : ℝ≥0∞) • Measure.dirac (pin l)

/-- The source/form bound (4.1) for `μ = -ΔG + M m` (tested on smooth `u`; `∫ u² dμ` is
`M ∫ u² - ∫ G Δ(u²)`). -/
def SourceForm {d : ℕ} (G : Torus d → ℝ) (M A θ C₀ : ℝ) : Prop :=
  ∀ (u : Config d 1 → ℝ) (hu : IsSmoothTest u),
    ∫ X, G (X 0) * u X ^ 2 ∂configHaar d 1 ≤
      A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂configHaar d 1 +
      θ * (M * ∫ X, u X ^ 2 ∂configHaar d 1 -
        ∫ X, G (X 0) * covLap (fun Y => u Y ^ 2) X ∂configHaar d 1) +
      C₀ * ∫ X, u X ^ 2 ∂configHaar d 1

end UniformLSI.Lib.Regular

end
