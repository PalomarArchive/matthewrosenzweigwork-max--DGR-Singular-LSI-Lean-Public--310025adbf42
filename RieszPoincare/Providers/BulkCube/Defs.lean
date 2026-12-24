module

public import Mathlib

@[expose] public section

/-!
# Objects of `lem:periodic-bulk-cube` (App. A, L4651–L4659)

Configurations of `n` labelled particles in `ℝ^d` are points of
`EuclideanSpace ℝ (Fin n × Fin d)` (coordinate `(i, a)` is the `a`-th coordinate of particle
`i`), as for the torus lift `ConfigurationLift`.

* `particle X i`: the position `x_i ∈ ℝ^d` (Euclidean norm).
* `rieszInteraction A s X = A ∑_{i<j} |x_i - x_j|^{-s}` (the interaction `H` of L4659).
* `boxConfig b L = Q^n` for the box `Q = ∏_a [b_a, b_a + L_a]` (a cube when all `L_a = l`).
-/

set_option autoImplicit false

open MeasureTheory

namespace RieszPoincare.Providers.BulkCube

variable {n d : ℕ}

/-- Position `x_i ∈ ℝ^d` of particle `i` in the configuration `X`. -/
def particle (X : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun a => X (i, a))

/-- The Riesz interaction `A ∑_{i<j} |x_i - x_j|^{-s}`. -/
noncomputable def rieszInteraction (A s : ℝ) (X : EuclideanSpace ℝ (Fin n × Fin d)) : ℝ :=
  A * ∑ i : Fin n, ∑ j : Fin n, if i < j then ‖particle X i - particle X j‖ ^ (-s) else 0

/-- The configuration domain `Q^n` of the box `Q = ∏_a [b_a, b_a + L_a] ⊆ ℝ^d`. -/
def boxConfig (b L : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin n × Fin d)) :=
  {X | ∀ p : Fin n × Fin d, X p ∈ Set.Icc (b p.2) (b p.2 + L p.2)}

end RieszPoincare.Providers.BulkCube
