module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.GibbsLaw
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.CollisionFreeGraph
public import UniformLSI.Frozen.GradientGraphClosure
public import UniformLSI.Lib.Core.GibbsClosable
public import UniformLSI.Lib.Core.GibbsCore

/-!
# Proof of `UniformLSI.gradientForm_closable_and_core`

This module supplies the proof of `UniformLSI.gradientForm_closable_and_core`.


-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Provider

/-- For fixed parameters, the ordinary gradient form is closable (the closed graph is the
graph of a function), and smooth tests supported away from every collision form a core. -/
theorem gradientForm_closable_and_core (d : ℕ) (hd : 2 ≤ d) (s a qlo qhi : ℝ)
    (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (ha : 0 < a) (hqlo : 0 < qlo) (hqhi : qlo ≤ qhi)
    (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ≥0)
    (q : Fin N → Torus d → ℝ) (hqm : ∀ i, Measurable (q i))
    (hqb : ∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    let P := gibbsLaw s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha ε β hβ q hqm
      (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1
    (∀ (f : Lp ℝ 2 P) (v w : Lp (Cover d N) 2 P),
      (f, v) ∈ gradientGraphClosure P → (f, w) ∈ gradientGraphClosure P → v = w) ∧
    closure (collisionFreeGraph P) = gradientGraphClosure P :=
  ⟨UniformLSI.Lib.Core.gibbsLaw_closable d hd s a qlo qhi hs hsd ha hqlo hqhi N hN β hβ ε q hqm
      hqb hq1,
    UniformLSI.Lib.Core.gibbsLaw_core d hd s a qlo qhi hs hsd ha hqlo hqhi N hN β hβ ε q hqm
      hqb hq1⟩

end UniformLSI.Provider

end
