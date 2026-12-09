module

public import Mathlib

/-!
# Chain rule for relative entropy on standard Borel products

`klDiv_compProd_same`: `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ x, klDiv (κ x) (η x) ∂μ` for Markov kernels into
a countably generated space; and `klDiv_chain`: the unconditional chain rule
`KL(S‖P) = KL(S.fst‖P.fst) + ∫⁻ KL(S.condKernel x‖P.condKernel x) dS.fst`.
No hypothesis beyond those of the fixed statement is needed.  Namespace `UniformLSI.Lib.Chain`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace UniformLSI.Lib.Chain

theorem klDiv_compProd_same {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] (μ : Measure α) [IsProbabilityMeasure μ]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
  by_cases hac : ∀ᵐ x ∂μ, κ x ≪ η x
  · have h_ac : μ ⊗ₘ κ ≪ μ ⊗ₘ η := Measure.absolutelyContinuous_compProd_right_iff.2 hac
    rw [klDiv_eq_lintegral_klFun_of_ac h_ac]
    have hm : Measurable fun p : α × β => ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) := by
      have := Kernel.measurable_rnDeriv κ η
      fun_prop
    rw [lintegral_congr_ae (by
      filter_upwards [ProbabilityTheory.rnDeriv_measure_compProd_right μ κ η] with p hp
      rw [hp] : ∀ᵐ p ∂(μ ⊗ₘ η), ENNReal.ofReal (klFun (((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal)) =
        ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal)),
      Measure.lintegral_compProd hm]
    refine lintegral_congr_ae ?_
    filter_upwards [hac] with x hx
    rw [klDiv_eq_lintegral_klFun_of_ac hx]
    refine lintegral_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)] with y hy
    rw [hy]
  · have hB : MeasurableSet {x | ¬ κ x ≪ η x} :=
      (Kernel.measurableSet_absolutelyContinuous κ η).compl
    have hμB : μ {x | ¬ κ x ≪ η x} ≠ 0 := by
      intro h0
      exact hac (ae_iff.2 h0)
    have hnot : ¬ μ ⊗ₘ κ ≪ μ ⊗ₘ η := fun h =>
      hac (Measure.absolutelyContinuous_compProd_right_iff.1 h)
    rw [klDiv_of_not_ac hnot]
    symm
    rw [eq_top_iff]
    calc (⊤ : ℝ≥0∞) = ∫⁻ x, {x | ¬ κ x ≪ η x}.indicator (fun _ => (⊤ : ℝ≥0∞)) x ∂μ := by
          rw [lintegral_indicator_const hB, ENNReal.top_mul hμB]
      _ ≤ ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : κ x ≪ η x
          · simp [hx]
          · simp [hx]

theorem klDiv_chain {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] (S P : Measure (α × β)) [IsProbabilityMeasure S]
    [IsProbabilityMeasure P] :
    InformationTheory.klDiv S P =
      InformationTheory.klDiv S.fst P.fst +
        ∫⁻ x, InformationTheory.klDiv (S.condKernel x) (P.condKernel x) ∂S.fst := by
  calc klDiv S P = klDiv (S.fst ⊗ₘ S.condKernel) (P.fst ⊗ₘ P.condKernel) := by
        rw [Measure.disintegrate S S.condKernel, Measure.disintegrate P P.condKernel]
    _ = klDiv S.fst P.fst + klDiv (S.fst ⊗ₘ S.condKernel) (S.fst ⊗ₘ P.condKernel) :=
        klDiv_compProd_eq_add _ _ _ _
    _ = _ := by rw [klDiv_compProd_same]

end UniformLSI.Lib.Chain
