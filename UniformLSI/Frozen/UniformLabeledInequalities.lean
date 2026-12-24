

module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.GibbsLaw
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.GradientGraphClosure
import UniformLSI.Provider.UniformLabeledInequalities

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- **Uniform labeled inequalities.** For `d ≥ 2`, `0 ≤ s ≤ d - 2`, `a > 0`, `B < ∞` and
`0 < q₋ ≤ 1 ≤ q₊ < ∞` there are finite `C, C_P` depending only on these data such that for
every `N ≥ 2`, `β ∈ [0, B]`, `ε ≥ 0` (as `ε : ℝ≥0`) and measurable probability densities
`q₋ ≤ q_i ≤ q₊`, the law (1.2) is a probability measure and satisfies `Ent_P(f²) ≤ C 𝓔_P(f)`
and `Var_P(f) ≤ C_P 𝓔_P(f)` for every labeled test in the closure of smooth functions in the
graph norm. -/
theorem uniform_labeled_inequalities (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ)
    (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (ha : 0 < a)
    (hqlo : 0 < qlo) (hqlo1 : qlo ≤ 1) (hqhi : 1 ≤ qhi) :
    ∃ C CP : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, ∀ hβ : 0 ≤ β, β ≤ B → ∀ ε : ℝ≥0,
      ∀ q : Fin N → Torus d → ℝ, ∀ hqm : (∀ i, Measurable (q i)),
        ∀ hqb : (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi),
        ∀ hq1 : (∀ i, ∫ x, q i x ∂torusHaar d = 1),
        let P := gibbsLaw s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha ε β hβ q
          hqm (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1
        ∃ _ : IsProbabilityMeasure P,
        ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P),
          (f, v) ∈ gradientGraphClosure P →
          entropyExt P (fun X => ‖f X‖₊ ^ 2)
              ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
            ENNReal.ofReal (C * ‖v‖ ^ 2) ∧
          variance (fun X => f X) P ≤ CP * ‖v‖ ^ 2 :=

  by exact UniformLSI.Provider.uniform_labeled_inequalities d hd s a B qlo qhi hs hsd ha hqlo hqlo1 hqhi



end UniformLSI

end

