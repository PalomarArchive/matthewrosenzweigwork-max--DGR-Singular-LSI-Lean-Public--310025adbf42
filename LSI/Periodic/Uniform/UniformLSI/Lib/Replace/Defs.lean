module

public import Mathlib
public import UniformLSI.Lib.Completion.Factor
public import UniformLSI.Lib.Regular.Defs

/-!
# Definitions for the conditional entropy reduction

The split source/form bound, point-charge potentials, the full and far rows, and the replacement
form `J[b]` (`eq:replacement-form`).  Namespace `UniformLSI.Lib.Replace`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Replace

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState
  UniformLSI.Lib.ReplGap UniformLSI.Lib.SmoothTransfer UniformLSI.Lib.Completion

noncomputable section

/-- The split source/form bound: (4.1) for the part `G₁` against `μ = -ΔG + M m` of the full
kernel `G` (tested on smooth `u`; `∫ u² dμ = M ∫ u² - ∫ G Δ(u²)`). -/
def SplitSourceForm {d : ℕ} (G₁ G : Torus d → ℝ) (M A θ C₀ : ℝ) : Prop :=
  ∀ (u : Config d 1 → ℝ) (hu : IsSmoothTest u),
    ∫ X, G₁ (X 0) * u X ^ 2 ∂configHaar d 1 ≤
      A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂configHaar d 1 +
      θ * (M * ∫ X, u X ^ 2 ∂configHaar d 1 -
        ∫ X, G (X 0) * covLap (fun Y => u Y ^ 2) X ∂configHaar d 1) +
      C₀ * ∫ X, u X ^ 2 ∂configHaar d 1

/-- The potential `G * η` of the point charges `η = ∑_l γ_l δ_{pin l}`. -/
def pointPot {d : ℕ} {ι : Type} [Fintype ι] (G : Torus d → ℝ) (γ : ι → ℝ≥0)
    (pin : ι → Torus d) (x : Torus d) : ℝ :=
  ∑ l, (γ l : ℝ) * G (x - pin l)

/-- The row `u_i = ∑_{j ≠ i} λ G(x_i - x_j)`. -/
def fullRow {d N : ℕ} (G : Torus d → ℝ) (lam : ℝ) (X : Config d N) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, lam * G (X i - X j)

open Classical in
/-- The far row `u_i^far = ∑_{j ≠ i, d(x_i, x_j) ≥ h} λ G(x_i - x_j)`. -/
def farRow {d N : ℕ} (G : Torus d → ℝ) (lam h : ℝ) (X : Config d N) (i : Fin N) : ℝ :=
  ∑ j ∈ (Finset.univ.erase i).filter (fun j => h ≤ torusDist (X i - X j)),
    lam * G (X i - X j)

/-- The replacement form (`eq:replacement-form`)
`J[b] = ∑_i ∬ b_i(X) |f(X) - f(X^{i→z})|² dν_i(z) dP(X)`, `P = repLaw G β q`,
`ν_i = siteCond G β q X i`. -/
def jumpForm {d N : ℕ} (G : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (b : Fin N → Config d N → ℝ) (f : Config d N → ℝ) : ℝ :=
  ∑ i, ∫ X, b i X * ∫ Y, (f X - f (Function.update X i (Y 0))) ^ 2 ∂siteCond G β q X i
    ∂repLaw G β q

end

end UniformLSI.Lib.Replace

end
