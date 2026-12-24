module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.Main
public import UniformLSI.Lib.PosSplit.Main
public import UniformLSI.Lib.CondPI.Defs

/-!
# Definitions for `prop:common-completion`

The enlarged, tilted core law `coreLaw` and the premise `CoreDefectiveLSI` of the conditional
completion theorem.  Namespace `UniformLSI.Lib.Completion`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Completion

open UniformLSI UniformLSI.Lib.ReplGap UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI
  UniformLSI.Lib.SmoothTransfer UniformLSI.Lib.GroundState

/-- The enlarged, tilted core law: the short core `S_{R,ε}` with references
`q_i e^{-β K_{R,ε} * r}` normalized, `K_{R,ε} = e^{εΔ} K_R`. -/
noncomputable def coreLaw {N : ℕ} (d : ℕ) (s a : ℝ) (p : ℕ) (R : ℝ) (ε : ℝ≥0) (β : ℝ)
    (q : Fin N → Torus d → ℝ) (r : Measure (Torus d)) : Measure (Config d N) :=
  tiltLaw (shortKernel d s a p R ε) (heatSmooth (longKernel d s a p R) ε) β q r

/-- **Premise of `prop:common-completion`**: the core laws for `0 < ε ≤ R²` satisfy a common
defective LSI `Ent(u²) ≤ A 𝓔(u) + D P(u²)` on smooth tests, over the enlarged background family
(tilts of the original backgrounds by `K_{R,ε} * r`, `r` any probability measure). -/
def CoreDefectiveLSI (d : ℕ) (s a : ℝ) (p : ℕ) (B qlo qhi R A D : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ R ^ 2 →
    ∀ q : Fin N → Torus d → ℝ, (∀ i, Measurable (q i)) →
    (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi) →
    (∀ i, ∫ x, q i x ∂torusHaar d = 1) →
    ∀ (r : Measure (Torus d)) [IsProbabilityMeasure r]
      [IsProbabilityMeasure (coreLaw d s a p R ε β q r)]
      (u : Config d N → ℝ) (hu : IsSmoothTest u),
      entropyExt (coreLaw d s a p R ε β q r) (fun X => (u X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (A * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂coreLaw d s a p R ε β q r +
          D * ∫ X, u X ^ 2 ∂coreLaw d s a p R ε β q r)

end UniformLSI.Lib.Completion

end
