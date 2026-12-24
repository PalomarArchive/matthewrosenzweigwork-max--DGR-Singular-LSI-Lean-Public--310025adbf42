module

public import Mathlib
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Lib.Port.Entropy
public import UniformLSI.Lib.Ext.EntropyDuality
public import UniformLSI.Lib.Ext.EntropyDualitySup

/-!
# Real-valued entropy of bounded nonnegative functions

`entR μ F = ∫ F log F - (∫ F) log ∫ F` for real `F`; bridge to the frozen `entropyExt`, the dual
(Donsker-Varadhan) bound, the sup characterisation in real terms and the chi-square bound
`Ent(F) ≤ Var(F) / E F`.  Namespace `UniformLSI.Lib.LSI`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.LSI

open UniformLSI

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real entropy `∫ F log F - (∫ F) log (∫ F)`. -/
noncomputable def entR (μ : Measure Ω) (F : Ω → ℝ) : ℝ :=
  ∫ x, F x * Real.log (F x) ∂μ - (∫ x, F x ∂μ) * Real.log (∫ x, F x ∂μ)

theorem integrable_of_bdd_meas {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

theorem integrable_mul_log_of_bdd {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → ℝ}
    (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x) {K : ℝ} (hK : ∀ x, F x ≤ K) :
    Integrable (fun x => F x * Real.log (F x)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := K)).exists_bound_of_continuousOn
    (f := fun y : ℝ => y * Real.log y) Real.continuous_mul_log.continuousOn
  refine integrable_of_bdd_meas (hFm.mul (Real.measurable_log.comp hFm)) (C := C) fun x => ?_
  have := hC (F x) ⟨h0 x, hK x⟩
  rwa [Real.norm_eq_abs] at this

theorem entropyExt_eq_ofReal_entR (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℝ)
    (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x) {K : ℝ} (hK : ∀ x, F x ≤ K)
    (hFm' : AEMeasurable (fun x => (F x).toNNReal) μ) :
    entropyExt μ (fun x => (F x).toNNReal) hFm' = ENNReal.ofReal (entR μ F) := by
  have hc : ∀ x, (((F x).toNNReal : ℝ≥0) : ℝ) = F x := fun x => Real.coe_toNNReal _ (h0 x)
  have hI := integrable_mul_log_of_bdd (μ := μ) hFm h0 hK
  have hI' : Integrable (fun x => (((F x).toNNReal : ℝ≥0) : ℝ) *
      Real.log (((F x).toNNReal : ℝ≥0) : ℝ)) μ := by simpa only [hc] using hI
  rw [Ext.entropyExt_of_integrable μ _ hFm' hI']
  simp only [hc, entR]

theorem entR_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℝ}
    (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x) {K : ℝ} (hK : ∀ x, F x ≤ K) : 0 ≤ entR μ F := by
  have hc : ∀ x, (((F x).toNNReal : ℝ≥0) : ℝ) = F x := fun x => Real.coe_toNNReal _ (h0 x)
  have hI := integrable_mul_log_of_bdd (μ := μ) hFm h0 hK
  have hI' : Integrable (fun x => (((F x).toNNReal : ℝ≥0) : ℝ) *
      Real.log (((F x).toNNReal : ℝ≥0) : ℝ)) μ := by simpa only [hc] using hI
  have := (Port.entropy_formula_nonneg' μ (fun x => (F x).toNNReal)
    (hFm.real_toNNReal.aemeasurable) hI').2
  simpa only [hc, entR] using this

/-- Dual (Donsker-Varadhan) lower bound for the real entropy. -/
theorem integral_mul_le_entR (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℝ}
    (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x) {K : ℝ} (hK : ∀ x, F x ≤ K)
    (h : Ω → ℝ) (hhm : Measurable h) (hhb : ∃ C, ∀ x, |h x| ≤ C)
    (hh1 : ∫ x, Real.exp (h x) ∂μ ≤ 1) :
    ∫ x, F x * h x ∂μ ≤ entR μ F := by
  have hc : ∀ x, (((F x).toNNReal : ℝ≥0) : ℝ) = F x := fun x => Real.coe_toNNReal _ (h0 x)
  have hI := integrable_mul_log_of_bdd (μ := μ) hFm h0 hK
  have hI' : Integrable (fun x => (((F x).toNNReal : ℝ≥0) : ℝ) *
      Real.log (((F x).toNNReal : ℝ≥0) : ℝ)) μ := by simpa only [hc] using hI
  have h1 := Ext.entropyExt_ge_integral_mul μ (fun x => (F x).toNNReal)
    hFm.real_toNNReal.aemeasurable hI' h hhm hhb hh1
  rw [entropyExt_eq_ofReal_entR μ F hFm h0 hK hFm.real_toNNReal.aemeasurable,
    ENNReal.toReal_ofReal (entR_nonneg μ hFm h0 hK)] at h1
  simpa only [hc] using h1

/-- Sup characterisation: if every admissible dual test function gives at most `S`, then
`Ent(F) ≤ S`. -/
theorem entR_le_of_dual (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℝ}
    (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x) {K : ℝ} (hK : ∀ x, F x ≤ K) {S : ℝ}
    (hS : ∀ h : Ω → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) → ∫ x, Real.exp (h x) ∂μ ≤ 1 →
      ∫ x, F x * h x ∂μ ≤ S) : entR μ F ≤ S := by
  have hc : ∀ x, (((F x).toNNReal : ℝ≥0) : ℝ) = F x := fun x => Real.coe_toNNReal _ (h0 x)
  have hFi : Integrable (fun x => (((F x).toNNReal : ℝ≥0) : ℝ)) μ := by
    simp only [hc]
    exact integrable_of_bdd_meas hFm (C := |K|) fun x => by
      rw [abs_of_nonneg (h0 x)]; exact (hK x).trans (le_abs_self K)
  have hS0 : 0 ≤ S := by
    have := hS (fun _ => 0) measurable_const ⟨0, by simp⟩ (by simp)
    simpa using this
  have hsup := Ext.entropyExt_eq_iSup μ (fun x => (F x).toNNReal) hFm.real_toNNReal.aemeasurable hFi
  rw [entropyExt_eq_ofReal_entR μ F hFm h0 hK hFm.real_toNNReal.aemeasurable] at hsup
  have : ENNReal.ofReal (entR μ F) ≤ ENNReal.ofReal S := by
    rw [hsup]
    refine iSup_le fun h => iSup_le fun hm => iSup_le fun hb => iSup_le fun h1 => ?_
    exact ENNReal.ofReal_le_ofReal (by simpa only [hc] using hS h hm hb h1)
  exact (ENNReal.ofReal_le_ofReal_iff hS0).1 this

/-- Chi-square bound: `Ent(F) ≤ (∫ F² - (∫ F)²) / ∫ F` when `∫ F > 0`. -/
theorem entR_le_chisq (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℝ}
    (hFm : Measurable F) (h0 : ∀ x, 0 ≤ F x) {K : ℝ} (hK : ∀ x, F x ≤ K)
    (hc : 0 < ∫ x, F x ∂μ) :
    entR μ F ≤ ((∫ x, F x ^ 2 ∂μ) - (∫ x, F x ∂μ) ^ 2) / ∫ x, F x ∂μ := by
  set c := ∫ x, F x ∂μ with hcdef
  have hFi : Integrable F μ := integrable_of_bdd_meas hFm (C := |K|) fun x => by
    rw [abs_of_nonneg (h0 x)]; exact (hK x).trans (le_abs_self K)
  have hF2 : Integrable (fun x => F x ^ 2) μ :=
    integrable_of_bdd_meas (hFm.pow_const 2) (C := K ^ 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (h0 x) (hK x) 2
  have hI := integrable_mul_log_of_bdd (μ := μ) hFm h0 hK
  have hpt : ∀ x, F x * Real.log (F x) - Real.log c * F x ≤ F x ^ 2 / c - F x := by
    intro x
    rcases (h0 x).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 : Real.log (F x / c) ≤ F x / c - 1 := Real.log_le_sub_one_of_pos (div_pos h hc)
      rw [Real.log_div h.ne' hc.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      calc F x * Real.log (F x) - Real.log c * F x = F x * (Real.log (F x) - Real.log c) := by ring
        _ ≤ F x * (F x / c - 1) := h2
        _ = F x ^ 2 / c - F x := by ring
  have hint : ∫ x, (F x * Real.log (F x) - Real.log c * F x) ∂μ ≤
      ∫ x, (F x ^ 2 / c - F x) ∂μ :=
    integral_mono (hI.sub (hFi.const_mul _)) ((hF2.div_const c).sub hFi) hpt
  rw [integral_sub hI (hFi.const_mul _), integral_const_mul,
    integral_sub (hF2.div_const c) hFi, integral_div] at hint
  have hent : entR μ F = ∫ x, F x * Real.log (F x) ∂μ - Real.log c * c := by
    simp only [entR, ← hcdef]; ring
  rw [hent]
  have : (∫ x, F x ^ 2 ∂μ) / c - c = ((∫ x, F x ^ 2 ∂μ) - c ^ 2) / c := by
    field_simp
  rw [← this]
  linarith

end UniformLSI.Lib.LSI
