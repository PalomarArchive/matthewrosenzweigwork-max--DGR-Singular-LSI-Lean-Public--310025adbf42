module

public import Mathlib
public import UniformLSI.Lib.Regular.Hole
public import UniformLSI.Lib.Regular.KernelForm
public import UniformLSI.Lib.Completion.Main

/-!
# The regular branch (`sec:regular-conditional`): main results

* `regular_hole_lsi` (`cor:regular-arbitrary-charges`, LSI half; `ε > 0`, point charges);
* `regular_core_lsi`: the core defective LSI (`CoreDefectiveLSI` with `D = 0`) in the regular
  range;
* `regular_lsi`: the root's LSI conjunct in the regular range, by composition with
  `completion_lsi`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Regular

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.Completion

theorem regular_hole_lsi (d : ℕ) (hd : 2 ≤ d) (s a : ℝ) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (hreg : RegularRange d s) (B bm bp : ℝ) (hbm : 0 < bm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] (γ : ι → ℝ≥0) (pin : ι → Torus d),
      (∑ l, (γ l : ℝ)) ≤ B → ∀ ε : ℝ≥0, 0 < (ε : ℝ) →
      ∀ b : Torus d → ℝ, Measurable b → (∀ z, bm ≤ b z ∧ b z ≤ bp) →
      ∀ [IsProbabilityMeasure (condRef b fun x =>
          ∑ l, (γ l : ℝ) * kernel d s a hd hs hsd ha ε (x - pin l))]
        (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
        entropyExt (condRef b fun x => ∑ l, (γ l : ℝ) * kernel d s a hd hs hsd ha ε (x - pin l))
            (fun X => (f X ^ 2).toNNReal)
            ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
          ENNReal.ofReal (C * ∫ X, ‖labeledGradient f hf X‖ ^ 2
            ∂condRef b fun x => ∑ l, (γ l : ℝ) * kernel d s a hd hs hsd ha ε (x - pin l)) := by
  exact hole_lsi_of_form s a hd hs hsd ha (kernel_source_form d hd s a hs hsd ha hreg) B bm bp hbm

theorem regular_core_lsi (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ) (hs : 0 ≤ s)
    (hreg : RegularRange d s) (ha : 0 < a) (hqlo : 0 < qlo) (p : ℕ)
    (hp : ((d : ℝ) - s) / 2 < p) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 16 ∧ ∃ A : ℝ, 0 ≤ A ∧
      CoreDefectiveLSI d s a p B qlo qhi R A 0 := by
  have hsd' : s ≤ (d : ℝ) - 2 := regular_le d s hreg
  exact core_of_hole d hd s a B qlo qhi hs hsd' ha hqlo p hp fun bm bp hbm =>
    regular_hole_lsi d hd s a hs (hsd'.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha hreg B bm bp hbm

/-- The root's LSI conjunct in the regular range (composition with `completion_lsi`). -/
theorem regular_lsi (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ)
    (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (hreg : RegularRange d s) (ha : 0 < a)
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
  have hp : ((d : ℝ) - s) / 2 < ((⌊((d : ℝ) - s) / 2⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  obtain ⟨R, hR, -, A, -, hcore⟩ :=
    regular_core_lsi d hd s a B qlo qhi hs hreg ha hqlo (⌊((d : ℝ) - s) / 2⌋₊ + 1) hp
  exact completion_lsi d hd s a B qlo qhi hs hsd ha hqlo _ hp hR hcore

end UniformLSI.Lib.Regular

end
