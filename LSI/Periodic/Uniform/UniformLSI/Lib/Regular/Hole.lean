module

public import Mathlib
public import UniformLSI.Lib.Regular.Source
public import UniformLSI.Lib.Regular.Cond

/-!
# From the kernel form bound to the hole LSI

The hole potential `∑ γ_l g_ε(x - x_l)` differs from the charge potential of the shifted kernel
`g_0 + c` by the constant `(∑ γ_l) c`, which does not change the one-site law; `source_lsi` then
gives the hole LSI uniformly in the point charges.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace UniformLSI.Lib.Regular

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState

variable {d : ℕ}

theorem integral_pointCharges {ι : Type} [Fintype ι] (γ : ι → ℝ≥0) (pin : ι → Torus d)
    (F : Torus d → ℝ) : ∫ y, F y ∂pointCharges γ pin = ∑ l, (γ l : ℝ) * F (pin l) := by
  have hI : ∀ l, Integrable F ((γ l : ℝ≥0∞) • Measure.dirac (pin l)) := fun l =>
    ((integrable_const (F (pin l))).congr (ae_eq_dirac F).symm).smul_measure ENNReal.coe_ne_top
  unfold pointCharges
  rw [integral_finsetSum_measure fun l _ => hI l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul]
  rfl

theorem chargePotential_shift (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (c : ℝ) {ι : Type} [Fintype ι] (γ : ι → ℝ≥0) (pin : ι → Torus d) (ε : ℝ≥0) :
    chargePotential (fun z => kernel d s a hd hs hsd ha 0 z + c) ε (pointCharges γ pin) =
      fun x => (∑ l, (γ l : ℝ) * kernel d s a hd hs hsd ha ε (x - pin l)) +
        (∑ l, (γ l : ℝ)) * c := by
  funext x
  unfold chargePotential
  rw [integral_pointCharges]
  simp_rw [← kernel_add_const_eq_heatSmooth, mul_add, Finset.sum_add_distrib, Finset.sum_mul]

/-- The hole LSI from a kernel form bound (the conclusion shape of `kernel_source_form`). -/
theorem hole_lsi_of_form (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (hK : ∃ c M A θ C₀ : ℝ, 0 ≤ M ∧ 0 ≤ A ∧ 0 ≤ θ ∧ 0 ≤ C₀ ∧
      (∀ x, 0 ≤ kernel d s a hd hs hsd ha 0 x + c) ∧
      (∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
        ∫ X, (kernel d s a hd hs hsd ha 0 (X 0) + c) * covLap φ X ∂configHaar d 1 ≤
          M * ∫ X, φ X ∂configHaar d 1) ∧
      SourceForm (fun x => kernel d s a hd hs hsd ha 0 x + c) M A θ C₀)
    (B bm bp : ℝ) (hbm : 0 < bm) :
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
  obtain ⟨c, M, A, θ, C₀, hM, hA, hθ, hC₀, hc, hμ, hF⟩ := hK
  have hGm : Measurable fun z => kernel d s a hd hs hsd ha 0 z + c :=
    (Kernel.measurable_kernel d s a hd hs hsd ha 0).add_const c
  have hGi : Integrable (fun z => kernel d s a hd hs hsd ha 0 z + c) (torusHaar d) :=
    (Kernel.integrable_kernel d s a hd hs hsd ha 0).add (integrable_const c)
  obtain ⟨C, hC0, hC⟩ := source_lsi d hGm hc hGi hM hA hθ hC₀ hμ hF B bm bp hbm
  refine ⟨C, hC0, ?_⟩
  intro ι _ γ pin hγ ε hε b hb hbb
  have e : (condRef b fun x => ∑ l, (γ l : ℝ) * kernel d s a hd hs hsd ha ε (x - pin l)) =
      condRef b (chargePotential (fun z => kernel d s a hd hs hsd ha 0 z + c) ε
        (pointCharges γ pin)) := by
    rw [chargePotential_shift, condRef_add_const]
  rw [e]
  intro _ f hf
  exact hC γ pin hγ ε hε b hb hbb f hf

end UniformLSI.Lib.Regular

end
