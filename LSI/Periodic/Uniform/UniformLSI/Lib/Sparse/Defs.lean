module

public import Mathlib
public import UniformLSI.Lib.Replace.Main

/-!
# Definitions for `prop:sparse-jumps`

The two-label fibre `pairUpd`, the fibre gradient `pairGradSq`, the pair annulus and the
restricted replacement form `jumpFormOn`.  Namespace `UniformLSI.Lib.Sparse`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.ReplGap
  UniformLSI.Lib.Replace

noncomputable section

/-- `X` with the labels `i, j` moved to `u 0, u 1` (the two-label fibre through `X`). -/
def pairUpd {d N : ℕ} (X : Config d N) (i j : Fin N) (u : Config d 2) : Config d N :=
  Function.update (Function.update X i (u 0)) j (u 1)

/-- `|∇_i v|² + |∇_j v|²` at `(X, Y)`, for `v` smooth along every two-label fibre. -/
def pairGradSq {d N : ℕ} (v : Config d N → Config d 1 → ℝ) (i j : Fin N)
    (hv : ∀ X Y, IsSmoothTest fun u : Config d 2 => v (pairUpd X i j u) Y)
    (X : Config d N) (Y : Config d 1) : ℝ :=
  ‖labeledGradient (fun u : Config d 2 => v (pairUpd X i j u) Y) (hv X Y) ![X i, X j]‖ ^ 2

/-- The pair annulus `{ℓ ≤ r_ij < 2ℓ}`. -/
def pairAnnulus {d N : ℕ} (i j : Fin N) (ℓ : ℝ) : Set (Config d N) :=
  {X | ℓ ≤ torusDist (X i - X j) ∧ torusDist (X i - X j) < 2 * ℓ}

/-- The replacement form `J[w]` restricted, at label `i`, to the set `A i` of `(X, z)`. -/
def jumpFormOn {d N : ℕ} (G : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (A : Fin N → Set (Config d N × Config d 1)) (w : Fin N → Config d N → ℝ)
    (f : Config d N → ℝ) : ℝ :=
  ∑ i, ∫ X, w i X * ∫ Y, (A i).indicator (fun _ => (1 : ℝ)) (X, Y) *
      (f X - f (Function.update X i (Y 0))) ^ 2 ∂siteCond G β q X i ∂repLaw G β q

end

end UniformLSI.Lib.Sparse
