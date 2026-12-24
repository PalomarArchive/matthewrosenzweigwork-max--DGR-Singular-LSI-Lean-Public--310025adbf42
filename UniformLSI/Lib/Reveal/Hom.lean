module

public import Mathlib
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Lib.LSI.Entropy

/-!
# Homogeneity of the extended entropy

`entropyExt_smul`: `Ent(cF) = c Ent(F)` for `c > 0`; `entropyExt_zero_ae`: `Ent(F) = 0` for `F = 0` a.e.
Namespace `UniformLSI.Lib.Reveal`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Reveal

open UniformLSI UniformLSI.Lib

lemma smul_mul_log (c f : ℝ) (hc : 0 < c) (hf : 0 ≤ f) :
    (c * f) * Real.log (c * f) = c * (f * Real.log f) + (c * Real.log c) * f := by
  rcases hf.eq_or_lt with rfl | hf
  · simp
  · rw [Real.log_mul hc.ne' hf.ne']; ring

theorem entropyExt_smul {Ω : Type*} [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (F : Ω → ℝ≥0) (hF : AEMeasurable F σ) {c : ℝ≥0} (hc : c ≠ 0) :
    entropyExt σ (fun x => c * F x) (hF.const_mul c) = (c : ℝ≥0∞) * entropyExt σ F hF := by
  have hcpos : 0 < (c : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hc
  by_cases hlog : Integrable (fun x => (F x : ℝ) * Real.log (F x)) σ
  · obtain ⟨hFi, _⟩ := Port.entropy_formula_nonneg' σ F hF hlog
    have hlog' : Integrable (fun x => ((c * F x : ℝ≥0) : ℝ) *
        Real.log ((c * F x : ℝ≥0) : ℝ)) σ := by
      have := (hlog.const_mul (c : ℝ)).add (hFi.const_mul ((c : ℝ) * Real.log c))
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [NNReal.coe_mul]
      exact (smul_mul_log c (F x) hcpos (NNReal.coe_nonneg _)).symm
    rw [Ext.entropyExt_of_integrable σ _ _ hlog', Ext.entropyExt_of_integrable σ F hF hlog,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hcpos.le]
    congr 1
    simp only [NNReal.coe_mul]
    have e1 : ∫ x, (c : ℝ) * F x * Real.log ((c : ℝ) * F x) ∂σ =
        (c : ℝ) * ∫ x, (F x : ℝ) * Real.log (F x) ∂σ +
          (c : ℝ) * Real.log c * ∫ x, (F x : ℝ) ∂σ := by
      have h1 : ∀ x, (c : ℝ) * F x * Real.log ((c : ℝ) * F x) =
          (c : ℝ) * ((F x : ℝ) * Real.log (F x)) + ((c : ℝ) * Real.log c) * F x := fun x =>
        smul_mul_log c (F x) hcpos (NNReal.coe_nonneg _)
      simp_rw [h1]
      rw [integral_add (hlog.const_mul _) (hFi.const_mul _), integral_const_mul, integral_const_mul]
    have e2 : ∫ x, (c : ℝ) * F x ∂σ = (c : ℝ) * ∫ x, (F x : ℝ) ∂σ := integral_const_mul _ _
    rw [e1, e2]
    set m := ∫ x, (F x : ℝ) ∂σ with hm
    have hm0 : 0 ≤ m := integral_nonneg fun x => NNReal.coe_nonneg _
    rcases hm0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [Real.log_mul hcpos.ne' h0.ne']; ring
  · have hlog' : ¬ Integrable (fun x => ((c * F x : ℝ≥0) : ℝ) *
        Real.log ((c * F x : ℝ≥0) : ℝ)) σ := by
      intro h'
      obtain ⟨hFi', _⟩ := Port.entropy_formula_nonneg' σ (fun x => c * F x) (hF.const_mul c) h'
      apply hlog
      have hFi : Integrable (fun x => (F x : ℝ)) σ := by
        have := hFi'.const_mul ((c : ℝ)⁻¹)
        refine this.congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [NNReal.coe_mul]; field_simp
      have := (h'.const_mul ((c : ℝ)⁻¹)).sub (hFi.const_mul (Real.log c))
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      have h1 := smul_mul_log c (F x) hcpos (NNReal.coe_nonneg _)
      simp only [NNReal.coe_mul, Pi.sub_apply]
      rw [h1]; field_simp; ring
    rw [Ext.entropyExt_of_not_integrable σ _ _ hlog', Ext.entropyExt_of_not_integrable σ F hF hlog,
      ENNReal.mul_top (by exact_mod_cast hc)]

theorem entropyExt_zero_ae {Ω : Type*} [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (F : Ω → ℝ≥0) (hF : AEMeasurable F σ) (h0 : ∀ᵐ x ∂σ, F x = 0) :
    entropyExt σ F hF = 0 := by
  rw [Ext.entropyExt_congr_ae σ F (fun _ => 0) hF aemeasurable_const (h0.mono fun x hx => hx)]
  rw [Ext.entropyExt_of_integrable σ _ _ (by simp)]
  simp

end UniformLSI.Lib.Reveal
