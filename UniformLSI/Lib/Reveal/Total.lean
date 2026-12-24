module

public import Mathlib
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Lib.Chain.EntropyBridge
public import UniformLSI.Lib.LSI.Entropy

/-!
# Law of total entropy (the normalized, bounded case)

For a probability `ρ` on `α × β`, measurable `0 ≤ G ≤ M` with `ρ(G) = 1`:
`H(Gρ ‖ ρ) = H((Gρ)₁ ‖ ρ₁) + ∫ Ent_{ρ(·|x)}(G(x, ·)) dρ₁`.
Namespace `UniformLSI.Lib.Reveal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Reveal

open UniformLSI UniformLSI.Lib

section Total

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

lemma fst_withDensity (ρ : Measure (α × β)) [IsFiniteMeasure ρ] {G : α × β → ℝ≥0∞}
    (hG : Measurable G) :
    (ρ.withDensity G).fst =
      ρ.fst.withDensity (fun x => ∫⁻ y, G (x, y) ∂(ρ.condKernel x)) := by
  ext s hs
  rw [Measure.fst_apply hs, withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs,
    ← Set.prod_univ, ← Measure.setLIntegral_condKernel_univ_right hG hs]

theorem total_abstract (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (G : α × β → ℝ≥0)
    (hG : Measurable G) (M : ℝ≥0) (hGM : ∀ p, G p ≤ M) (hG1 : ∫ p, (G p : ℝ) ∂ρ = 1) :
    klDiv (ρ.withDensity fun p => (G p : ℝ≥0∞)) ρ =
      klDiv (ρ.withDensity fun p => (G p : ℝ≥0∞)).fst ρ.fst +
        ∫⁻ x, entropyExt (ρ.condKernel x) (fun y => G (x, y))
          (hG.comp measurable_prodMk_left).aemeasurable ∂ρ.fst := by
  set κ := ρ.condKernel with hκ
  have hGe : Measurable fun p => (G p : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hG
  have hGr : Measurable fun p => (G p : ℝ) := hG.coe_nnreal_real
  have hGM' : ∀ p, (G p : ℝ) ≤ M := fun p => by exact_mod_cast hGM p
  have hGlog : Integrable (fun p => (G p : ℝ) * Real.log (G p)) ρ :=
    LSI.integrable_mul_log_of_bdd hGr (fun p => (G p).2) hGM'
  have hGi : Integrable (fun p => (G p : ℝ)) ρ :=
    LSI.integrable_of_bdd_meas hGr (C := M) fun p => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact hGM' p
  -- Step a
  have hA : klDiv (ρ.withDensity fun p => (G p : ℝ≥0∞)) ρ =
      ENNReal.ofReal (∫ p, (G p : ℝ) * Real.log (G p) ∂ρ) := by
    rw [← Chain.entropyExt_eq_klDiv ρ G hG hG1, Ext.entropyExt_of_integrable ρ G _ hGlog, hG1]
    simp
  -- the fibre densities
  set Mt : α → ℝ≥0∞ := fun x => ∫⁻ y, (G (x, y) : ℝ≥0∞) ∂(κ x) with hMt
  have hMtm : Measurable Mt := Measurable.lintegral_kernel_prod_right' hGe
  have hMtle : ∀ x, Mt x ≤ M := fun x => by
    calc Mt x ≤ ∫⁻ _y, (M : ℝ≥0∞) ∂(κ x) := lintegral_mono fun y => ENNReal.coe_le_coe.mpr (hGM _)
      _ = M := by simp
  set m : α → ℝ≥0 := fun x => (Mt x).toNNReal with hm
  have hmm : Measurable m := hMtm.ennreal_toNNReal
  have hMtm' : Mt = fun x => (m x : ℝ≥0∞) := funext fun x =>
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (hMtle x))).symm
  have hmM : ∀ x, m x ≤ M := fun x =>
    ENNReal.coe_le_coe.mp (by rw [← congrFun hMtm' x]; exact hMtle x)
  have hlint1 : ∫⁻ p, (G p : ℝ≥0∞) ∂ρ = 1 := by
    have := ofReal_integral_eq_lintegral_ofReal hGi (Filter.Eventually.of_forall fun p => (G p).2)
    rw [hG1] at this
    simp only [ENNReal.ofReal_coe_nnreal] at this
    rw [← this]; simp
  have hlm : ∫⁻ x, (m x : ℝ≥0∞) ∂ρ.fst = 1 := by
    rw [← hMtm']
    simp only [hMt]
    rw [Measure.lintegral_condKernel hGe, hlint1]
  have hm1 : ∫ x, (m x : ℝ) ∂ρ.fst = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => NNReal.coe_nonneg (m x))
      (hmm.coe_nnreal_real.aestronglyMeasurable)]
    simp only [ENNReal.ofReal_coe_nnreal]
    rw [hlm]; simp
  have hmr : Measurable fun x => (m x : ℝ) := hmm.coe_nnreal_real
  have hmlog : Integrable (fun x => (m x : ℝ) * Real.log (m x)) ρ.fst :=
    LSI.integrable_mul_log_of_bdd hmr (fun x => (m x).2) (K := M) fun x => by
      exact_mod_cast hmM x
  -- Step c
  have hfst : (ρ.withDensity fun p => (G p : ℝ≥0∞)).fst =
      ρ.fst.withDensity (fun x => (m x : ℝ≥0∞)) := by
    rw [fst_withDensity ρ hGe, ← hMtm']
  have hC : klDiv (ρ.withDensity fun p => (G p : ℝ≥0∞)).fst ρ.fst =
      ENNReal.ofReal (∫ x, (m x : ℝ) * Real.log (m x) ∂ρ.fst) := by
    rw [hfst, ← Chain.entropyExt_eq_klDiv ρ.fst m hmm hm1,
      Ext.entropyExt_of_integrable ρ.fst m _ hmlog, hm1]
    simp
  have hb0 : 0 ≤ ∫ x, (m x : ℝ) * Real.log (m x) ∂ρ.fst := by
    have := (Port.entropy_formula_nonneg' ρ.fst m hmm.aemeasurable hmlog).2
    rw [hm1] at this; simpa using this
  -- fibre entropies
  have hmx : ∀ x, ∫ y, (G (x, y) : ℝ) ∂(κ x) = (m x : ℝ) := fun x => by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => NNReal.coe_nonneg (G (x, y)))
      (hGr.comp measurable_prodMk_left).aestronglyMeasurable]
    simp only [ENNReal.ofReal_coe_nnreal]
    show (Mt x).toReal = _
    rw [hMtm']; simp
  have hGy : ∀ x, Measurable fun y => G (x, y) := fun x => hG.comp measurable_prodMk_left
  have hlogx : ∀ x, Integrable (fun y => (G (x, y) : ℝ) * Real.log (G (x, y))) (κ x) := fun x =>
    LSI.integrable_mul_log_of_bdd (hGy x).coe_nnreal_real (fun y => (G _).2) (fun y => hGM' _)
  set L : α → ℝ := fun x => ∫ y, (G (x, y) : ℝ) * Real.log (G (x, y)) ∂(κ x) with hL
  have hcond : ∀ x, entropyExt (κ x) (fun y => G (x, y)) (hG.comp measurable_prodMk_left).aemeasurable =
      ENNReal.ofReal (L x - (m x : ℝ) * Real.log (m x)) := fun x => by
    rw [Ext.entropyExt_of_integrable (κ x) _ _ (hlogx x), hmx x]
  have hnn : ∀ x, 0 ≤ L x - (m x : ℝ) * Real.log (m x) := fun x => by
    have := (Port.entropy_formula_nonneg' (κ x) (fun y => G (x, y))
      (hGy x).aemeasurable (hlogx x)).2
    rw [hmx x] at this; exact this
  have hLm : AEStronglyMeasurable L ρ.fst :=
    AEStronglyMeasurable.integral_condKernel (f := fun p => (G p : ℝ) * Real.log (G p))
      (hGr.mul (Real.measurable_log.comp hGr)).aestronglyMeasurable
  obtain ⟨C, hCb⟩ : ∃ C : ℝ, ∀ p, |(G p : ℝ) * Real.log (G p)| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
      (f := fun t : ℝ => t * Real.log t)
      (Real.continuous_mul_log.continuousOn)
    exact ⟨C, fun p => by
      have := hC (G p) ⟨(G p).2, hGM' p⟩
      simpa [Real.norm_eq_abs] using this⟩
  have hLb : ∀ x, ‖L x‖ ≤ C := fun x => by
    have := norm_integral_le_of_norm_le_const (μ := κ x)
      (f := fun y => (G (x, y) : ℝ) * Real.log (G (x, y))) (C := C)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hCb _)
    simpa using this
  have hLi : Integrable L ρ.fst := Integrable.of_bound hLm C (Filter.Eventually.of_forall hLb)
  have hEi : Integrable (fun x => L x - (m x : ℝ) * Real.log (m x)) ρ.fst := hLi.sub hmlog
  have hlin : ∫⁻ x, entropyExt (κ x) (fun y => G (x, y))
      (hG.comp measurable_prodMk_left).aemeasurable ∂ρ.fst =
      ENNReal.ofReal (∫ x, (L x - (m x : ℝ) * Real.log (m x)) ∂ρ.fst) := by
    rw [ofReal_integral_eq_lintegral_ofReal hEi (Filter.Eventually.of_forall hnn)]
    exact lintegral_congr hcond
  have hLint : ∫ x, L x ∂ρ.fst = ∫ p, (G p : ℝ) * Real.log (G p) ∂ρ :=
    Measure.integral_condKernel hGlog
  have hEint : ∫ x, (L x - (m x : ℝ) * Real.log (m x)) ∂ρ.fst =
      ∫ p, (G p : ℝ) * Real.log (G p) ∂ρ - ∫ x, (m x : ℝ) * Real.log (m x) ∂ρ.fst := by
    rw [integral_sub hLi hmlog, hLint]
  have hE0 : 0 ≤ ∫ x, (L x - (m x : ℝ) * Real.log (m x)) ∂ρ.fst := integral_nonneg hnn
  rw [hA, hC, hlin, ← ENNReal.ofReal_add hb0 hE0, hEint]
  congr 1; ring

end Total

end UniformLSI.Lib.Reveal
