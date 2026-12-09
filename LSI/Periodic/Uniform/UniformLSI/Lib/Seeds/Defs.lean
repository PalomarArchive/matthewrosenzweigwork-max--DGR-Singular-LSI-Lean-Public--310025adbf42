module

public import Mathlib
public import UniformLSI.Lib.PosSplit.Defs
public import UniformLSI.Lib.CondPI.Defs
public import UniformLSI.Lib.GroundState.Defs
public import UniformLSI.Frozen.IsSmoothTest
public import UniformLSI.Frozen.LabeledGradient

/-!
# Definitions for the Coulomb seed leaves

`sourcePair` (the source `σ = K_F m - ΔF` tested on a smooth function), `LapBound` (`ΔG ≤ K - a p_ε`
in weak form), `Doubling`, and the abstract row/marking data of `eq:hs-mark-geometry`
Namespace `UniformLSI.Lib.Seeds`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Seeds

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState

noncomputable section

/-- Pairing of the source `σ = K_F m - ΔF` with a smooth test function `φ` on `Config d 1`. -/
def sourcePair {d : ℕ} (F : Torus d → ℝ) (KF : ℝ) (φ : Config d 1 → ℝ) : ℝ :=
  KF * ∫ X, φ X ∂configHaar d 1 - ∫ X, F (X 0) * covLap φ X ∂configHaar d 1

/-- Weak form of `ΔG ≤ K - a p_ε` against nonnegative smooth tests, `p_0 = δ_0`. -/
def LapBound {d : ℕ} (G : Torus d → ℝ) (ε : ℝ≥0) (K a : ℝ) : Prop :=
  ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
    ∫ X, G (X 0) * covLap φ X ∂configHaar d 1 ≤
      K * ∫ X, φ X ∂configHaar d 1 - a * heatSmooth (fun w : Torus d => φ (fun _ => w)) ε 0

/-- The doubling property of a kernel. -/
def Doubling {d : ℕ} (G : Torus d → ℝ) (D : ℝ) : Prop :=
  ∀ x y z : Torus d, torusDist (y - z) ≤ 2 * torusDist (x - z) → G (x - z) ≤ D * G (y - z)

/-- Sum of a finite family of reals after deleting its `k` largest values (all if fewer exist). -/
def rowAfter {ι : Type*} (k : ℕ) (S : Finset ι) (v : ι → ℝ) : ℝ :=
  (((S.val.map v).sort (· ≥ ·)).drop k).sum

/-- The row of `i` within the vertex set `S`, without its own term: `λ G(x_i - x_j)`, `j ∈ S \ {i}`,
after deleting its `k` largest values. -/
def rowTail {d N : ℕ} (G : Torus d → ℝ) (lam : ℝ) (k : ℕ) (S : Finset (Fin N))
    (X : Config d N) (i : Fin N) : ℝ :=
  rowAfter k (S.erase i) fun j => lam * G (X i - X j)

/-- Exterior vertices of `i` whose `(k-1)`-deleted exterior row exceeds `T₀`. -/
def marked {d N : ℕ} (G : Torus d → ℝ) (lam : ℝ) (k : ℕ) (T₀ : ℝ) (X : Config d N)
    (i : Fin N) : Finset (Fin N) :=
  (Finset.univ.erase i).filter fun j => T₀ < rowTail G lam (k - 1) (Finset.univ.erase i) X j

/-- The insertion potential of the marked vertices at the point `z`. -/
def markPot {d N : ℕ} (G : Torus d → ℝ) (lam : ℝ) (k : ℕ) (T₀ : ℝ) (X : Config d N)
    (i : Fin N) (z : Torus d) : ℝ :=
  ∑ j ∈ marked G lam k T₀ X i, lam * G (z - X j)

/-- `M₀ = #{i : t_i^{(k-1)} > T₀}`. -/
def bigRows {d N : ℕ} (G : Torus d → ℝ) (lam : ℝ) (k : ℕ) (T₀ : ℝ) (X : Config d N) : ℕ :=
  (Finset.univ.filter fun j => T₀ < rowTail G lam (k - 1) Finset.univ X j).card

end

end UniformLSI.Lib.Seeds

end
