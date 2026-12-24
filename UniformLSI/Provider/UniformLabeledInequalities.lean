module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.GibbsLaw
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.GradientGraphClosure
public import UniformLSI.Lib.Regular.Main
public import UniformLSI.Lib.CoulombCore.Main
public import UniformLSI.Lib.GlobalPI.Main

/-!
# Proof of `UniformLSI.uniform_labeled_inequalities`

This module supplies the proof of `UniformLSI.uniform_labeled_inequalities`.


-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Provider

/-- The LSI conjunct for every `0 ≤ s ≤ d - 2`: the regular range (`Regular.regular_lsi`) and
the Coulomb case `d ≥ 5, s = d - 2` (`CoulombCore.coulomb_lsi`) are exhaustive. -/
theorem uniform_lsi_all (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ)
    (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (ha : 0 < a)
    (hqlo : 0 < qlo) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, ∀ hβ : 0 ≤ β, β ≤ B → ∀ ε : ℝ≥0,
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
            ENNReal.ofReal (C * ‖v‖ ^ 2) := by
  by_cases hreg : UniformLSI.Lib.Regular.RegularRange d s
  · exact UniformLSI.Lib.Regular.regular_lsi d hd s a B qlo qhi hs hsd hreg ha hqlo
  · have hge : (d : ℝ) - 2 ≤ s := by
      by_contra h
      exact hreg (Or.inl (lt_of_not_ge h))
    have hsc : s = (d : ℝ) - 2 := le_antisymm hsd hge
    have hd5 : 5 ≤ d := by
      by_contra h
      push Not at h
      apply hreg
      unfold UniformLSI.Lib.Regular.RegularRange
      interval_cases d <;> norm_num at hsc ⊢ <;> simp [hsc]
    exact UniformLSI.Lib.CoulombCore.coulomb_lsi d hd s a B qlo qhi hs hsd hd5 hsc ha hqlo

/-- Provider of the frozen root `UniformLSI.uniform_labeled_inequalities`: LSI from
`uniform_lsi_all`, Poincaré from `GlobalPI.gibbsLaw_pi`. -/
theorem uniform_labeled_inequalities (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ)
    (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (ha : 0 < a)
    (hqlo : 0 < qlo) (_hqlo1 : qlo ≤ 1) (_hqhi : 1 ≤ qhi) :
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
          variance (fun X => f X) P ≤ CP * ‖v‖ ^ 2 := by
  obtain ⟨CP, hPI⟩ := UniformLSI.Lib.GlobalPI.gibbsLaw_pi d hd s a B qlo qhi hs hsd ha hqlo
  obtain ⟨C, hC⟩ := uniform_lsi_all d hd s a B qlo qhi hs hsd ha hqlo
  refine ⟨C, CP, fun N hN β hβ hβB ε q hqm hqb hq1 => ?_⟩
  obtain ⟨hP, h1⟩ := hC N hN β hβ hβB ε q hqm hqb hq1
  obtain ⟨_, h2⟩ := hPI N hN β hβ hβB ε q hqm hqb hq1
  exact ⟨hP, fun f v hfv => ⟨h1 f v hfv, h2 f v hfv⟩⟩

end UniformLSI.Provider

end
