module

public import Mathlib
public import UniformLSI.Lib.ZeroHeat.Local
public import UniformLSI.Lib.ZeroHeat.ClosureLsi
public import UniformLSI.Lib.ZeroHeat.Smooth
public import UniformLSI.Lib.GlobalPI.Basic

/-!
# The zero-heat closure (`prop:common-completion#zero-heat-closure`)

An entropy inequality `Ent_{P_ε}(f²) ≤ C 𝓔_{P_ε}(f)` valid for all small `ε > 0` passes to `ε = 0`
(smooth tests: convergence of the Gibbs integrals; closure: lower semicontinuity of the entropy).

Exports of this chain (all in `UniformLSI.Lib.ZeroHeat`): `kernel_continuousOn_prod`,
`kernel_tendsto_offDiag` (`Local`), `isClosed_entropy_le`, `entropy_le_of_mem_closure`
(`ClosureLsi`), `zero_heat_smooth`, `zero_heat_closure`, `zero_heat_closure_gibbsLaw` (here).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.ZeroHeat

open UniformLSI UniformLSI.Lib.ReplGap

noncomputable section

/-- The zero-heat limit on smooth tests. -/
theorem zero_heat_smooth (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (N : ℕ) (β : ℝ) (hβ : 0 ≤ β) (q : Fin N → Torus d → ℝ) (hqm : ∀ i, Measurable (q i))
    (Qp : ℝ) (hqb : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x ∧ q i x ≤ Qp)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) (C : ℝ) (ε₀ : ℝ≥0) (hε₀ : 0 < ε₀)
    (hLSI : ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
      ∀ (P : Measure (Config d N)) [IsProbabilityMeasure P],
        P = repLaw (kernel d s a hd hs hsd ha ε) β q →
        ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P), (f, v) ∈ smoothGraph P →
          entropyExt P (fun X => ‖f X‖₊ ^ 2)
              ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
            ENNReal.ofReal (C * ‖v‖ ^ 2)) :
    ∀ (P : Measure (Config d N)) [IsProbabilityMeasure P],
      P = repLaw (kernel d s a hd hs hsd ha 0) β q →
      ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P), (f, v) ∈ smoothGraph P →
        entropyExt P (fun X => ‖f X‖₊ ^ 2)
            ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
          ENNReal.ofReal (C * ‖v‖ ^ 2) := by
  obtain ⟨q', hm, h0, hM, hae, h1⟩ := CoreFact.clamp_facts q hqm Qp hqb hq1
  have hrep : ∀ g : Torus d → ℝ, repLaw g β q = repLaw g β q' := fun g =>
    GlobalPI.repLaw_congr_ae g β hae
  have hLSI' : ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
      ∀ (P : Measure (Config d N)) [IsProbabilityMeasure P],
        P = repLaw (kernel d s a hd hs hsd ha ε) β q' →
        ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P), (f, v) ∈ smoothGraph P →
          entropyExt P (fun X => ‖f X‖₊ ^ 2)
              ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
            ENNReal.ofReal (C * ‖v‖ ^ 2) := by
    intro ε hε hle P _ hP
    exact hLSI ε hε hle P (hP.trans (hrep _).symm)
  intro P _ hP
  exact zero_heat_smooth_pt s a hd hs hsd ha hβ hm h0 hM h1 C ε₀ hε₀ hLSI' P
    (hP.trans (hrep _))

/-- **Zero-heat closure**: the entropy inequality on the gradient-graph closure for all small
`ε > 0` passes to the closure at `ε = 0`, with the same constant. -/
theorem zero_heat_closure (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (N : ℕ) (β : ℝ) (hβ : 0 ≤ β) (q : Fin N → Torus d → ℝ) (hqm : ∀ i, Measurable (q i))
    (Qp : ℝ) (hqb : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x ∧ q i x ≤ Qp)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) (C : ℝ) (ε₀ : ℝ≥0) (hε₀ : 0 < ε₀)
    (hLSI : ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
      ∀ (P : Measure (Config d N)) [IsProbabilityMeasure P],
        P = repLaw (kernel d s a hd hs hsd ha ε) β q →
        ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P), (f, v) ∈ gradientGraphClosure P →
          entropyExt P (fun X => ‖f X‖₊ ^ 2)
              ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
            ENNReal.ofReal (C * ‖v‖ ^ 2)) :
    ∀ (P : Measure (Config d N)) [IsProbabilityMeasure P],
      P = repLaw (kernel d s a hd hs hsd ha 0) β q →
      ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P), (f, v) ∈ gradientGraphClosure P →
        entropyExt P (fun X => ‖f X‖₊ ^ 2)
            ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
          ENNReal.ofReal (C * ‖v‖ ^ 2) := by
  have hsm := zero_heat_smooth d s a hd hs hsd ha N β hβ q hqm Qp hqb hq1 C ε₀ hε₀ (by
    intro ε hε hle P _ hP f v hmem
    have hmem' : (f, v) ∈ closure (smoothGraph P) := subset_closure hmem
    exact hLSI ε hε hle P hP f v hmem')
  intro P _ hP
  exact entropy_le_of_mem_closure P C (hsm P hP)

/-- **Zero-heat closure**, in the form of the frozen `gibbsLaw`. -/
theorem zero_heat_closure_gibbsLaw (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (N : ℕ) (β : ℝ) (hβ : 0 ≤ β) (q : Fin N → Torus d → ℝ)
    (hqm : ∀ i, Measurable (q i)) (Qp : ℝ)
    (hqb : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x ∧ q i x ≤ Qp)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) (C : ℝ) (ε₀ : ℝ≥0) (hε₀ : 0 < ε₀)
    (hLSI : ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
      let P := gibbsLaw s a hd hs hsd ha ε β hβ q hqm (fun i => (hqb i).mono fun _ hx => hx.1) hq1
      ∃ _ : IsProbabilityMeasure P,
        ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P), (f, v) ∈ gradientGraphClosure P →
          entropyExt P (fun X => ‖f X‖₊ ^ 2)
              ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
            ENNReal.ofReal (C * ‖v‖ ^ 2)) :
    let P := gibbsLaw s a hd hs hsd ha 0 β hβ q hqm (fun i => (hqb i).mono fun _ hx => hx.1) hq1
    ∃ _ : IsProbabilityMeasure P,
      ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P), (f, v) ∈ gradientGraphClosure P →
        entropyExt P (fun X => ‖f X‖₊ ^ 2)
            ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
          ENNReal.ofReal (C * ‖v‖ ^ 2) := by
  intro P0
  have hprob : IsProbabilityMeasure P0 :=
    (Gibbs.gibbsLaw_wellDefined' s a hd hs hsd ha 0 β hβ q hqm
      (fun i => (hqb i).mono fun _ hx => hx.1) hq1).2.2
  refine ⟨hprob, ?_⟩
  have h := zero_heat_closure d s a hd hs hsd ha N β hβ q hqm Qp hqb hq1 C ε₀ hε₀ (by
    intro ε hε hle P _ hP f v hmem
    obtain ⟨_, h⟩ := hLSI ε hε hle
    subst hP
    exact h f v hmem)
  exact h P0 rfl

end

end UniformLSI.Lib.ZeroHeat

end
