module

public import Mathlib
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Lib.Port.Entropy
public import UniformLSI.Lib.Ext.EntropyDuality

/-!
# Bounded change of reference measure

If `a • ρ ≤ ν ≤ b • ρ` for probability measures, then `Var_ν ≤ b Var_ρ` and
`Ent_ν ≤ b Ent_ρ` (variational characterisations with nonnegative integrands), and
`∫⁻ G dρ ≤ a⁻¹ ∫⁻ G dν`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.GroundState

open UniformLSI

theorem entropyExt_eq_top_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ≥0) (hFm : AEMeasurable F μ) :
    entropyExt μ F hFm = ⊤ ↔ ¬ Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ := by
  by_cases h : Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ
  · rw [Ext.entropyExt_of_integrable μ F hFm h]
    simp [h]
  · rw [Ext.entropyExt_of_not_integrable μ F hFm h]
    simp [h]

theorem entropyExt_toReal_of_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ≥0) (hFm : AEMeasurable F μ)
    (h : Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ) :
    (entropyExt μ F hFm).toReal = ∫ x, (F x : ℝ) * Real.log (F x) ∂μ -
      (∫ x, (F x : ℝ) ∂μ) * Real.log (∫ x, (F x : ℝ) ∂μ) := by
  rw [Ext.entropyExt_of_integrable μ F hFm h,
    ENNReal.toReal_ofReal (Port.entropy_formula_nonneg' μ F hFm h).2]

section Comparison

variable {Ω : Type*} [MeasurableSpace Ω] {ρ ν : Measure Ω}

theorem lintegral_le_of_smul_le {a : ℝ≥0} (ha : 0 < a) (h : a • ρ ≤ ν) (G : Ω → ℝ≥0∞) :
    ∫⁻ x, G x ∂ρ ≤ a⁻¹ * ∫⁻ x, G x ∂ν := by
  have h1 : (a : ℝ≥0∞) * ∫⁻ x, G x ∂ρ ≤ ∫⁻ x, G x ∂ν := by
    have := lintegral_mono' h (le_refl G)
    rwa [lintegral_smul_measure] at this
  have ha0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
  calc ∫⁻ x, G x ∂ρ = (a : ℝ≥0∞)⁻¹ * ((a : ℝ≥0∞) * ∫⁻ x, G x ∂ρ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 ENNReal.coe_ne_top, one_mul]
    _ ≤ (a : ℝ≥0∞)⁻¹ * ∫⁻ x, G x ∂ν := by gcongr
    _ = ((a⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, G x ∂ν := by rw [ENNReal.coe_inv ha.ne']

theorem one_le_of_le_smul [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] {b : ℝ≥0}
    (hb : ν ≤ b • ρ) : 1 ≤ b := by
  have h := Measure.le_iff'.1 hb Set.univ
  simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at h
  exact_mod_cast h

theorem integrable_of_le_smul {b : ℝ≥0} (hb : ν ≤ b • ρ) {g : Ω → ℝ} (hg : Integrable g ρ) :
    Integrable g ν :=
  (hg.smul_measure_nnreal (c := b)).mono_measure hb

theorem integral_le_of_le_smul {b : ℝ≥0} (hb : ν ≤ b • ρ) {g : Ω → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg : Integrable g ρ) : ∫ x, g x ∂ν ≤ b * ∫ x, g x ∂ρ := by
  have h := integral_mono_measure hb (Filter.Eventually.of_forall hg0)
    (hg.smul_measure_nnreal (c := b))
  rwa [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at h

theorem var_le_of_le_smul [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] {a b : ℝ≥0}
    (_ha : a • ρ ≤ ν) (hb : ν ≤ b • ρ) {f : Ω → ℝ} (hf : Measurable f) :
    evariance f ν ≤ b * evariance f ρ := by
  have hb1 := one_le_of_le_smul hb
  by_cases hL : MemLp f 2 ρ
  · have hLν : MemLp f 2 ν := by
      have h2 : Integrable (fun x => f x ^ 2) ν :=
        integrable_of_le_smul hb ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hL)
      exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 h2
    set c := ∫ x, f x ∂ρ
    have hsq : Integrable (fun x => (f x - c) ^ 2) ρ :=
      (memLp_two_iff_integrable_sq (hf.sub_const c).aestronglyMeasurable).1
        (hL.sub (memLp_const c))
    have h1 : variance f ν ≤ ∫ x, (f x - c) ^ 2 ∂ν := by
      rw [← variance_sub_const hf.aestronglyMeasurable c]
      exact variance_le_expectation_sq (hf.sub_const c).aestronglyMeasurable
    have h2 : ∫ x, (f x - c) ^ 2 ∂ν ≤ b * variance f ρ := by
      rw [variance_eq_integral hf.aemeasurable]
      exact integral_le_of_le_smul hb (fun x => sq_nonneg _) hsq
    rw [← ofReal_variance hLν, ← ofReal_variance hL]
    calc ENNReal.ofReal (variance f ν) ≤ ENNReal.ofReal (b * variance f ρ) :=
          ENNReal.ofReal_le_ofReal (h1.trans h2)
      _ = b * ENNReal.ofReal (variance f ρ) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg b), ENNReal.ofReal_coe_nnreal]
  · rw [evariance_eq_top hf.aestronglyMeasurable hL, ENNReal.mul_top]
    · exact le_top
    · exact_mod_cast (zero_lt_one.trans_le hb1).ne'

theorem xlogx_sub_le (x m : ℝ) (hx : 0 ≤ x) (hm : 0 < m) :
    0 ≤ x * Real.log x - x * Real.log m - x + m := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using hm.le
  · have h := Real.log_le_sub_one_of_pos (div_pos hm hx)
    rw [Real.log_div hm.ne' hx.ne'] at h
    have h2 : x * (Real.log m - Real.log x) ≤ x * (m / x - 1) := mul_le_mul_of_nonneg_left h hx.le
    have h3 : x * (m / x - 1) = m - x := by field_simp
    nlinarith

theorem entropyExt_le_of_le_smul_aux [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {b : ℝ≥0} (hb : ν ≤ b • ρ) (F : Ω → ℝ≥0) (hFm : Measurable F) :
    entropyExt ν F hFm.aemeasurable ≤ b * entropyExt ρ F hFm.aemeasurable := by
  have hb1 := one_le_of_le_smul hb
  by_cases hI : Integrable (fun x => (F x : ℝ) * Real.log (F x)) ρ
  swap
  · rw [Ext.entropyExt_of_not_integrable ρ F _ hI, ENNReal.mul_top]
    · exact le_top
    · exact_mod_cast (zero_lt_one.trans_le hb1).ne'
  obtain ⟨hF1, -⟩ := Port.entropy_formula_nonneg' ρ F hFm.aemeasurable hI
  have hIν := integrable_of_le_smul hb hI
  have hF1ν := integrable_of_le_smul hb hF1
  rw [Ext.entropyExt_of_integrable ρ F _ hI, Ext.entropyExt_of_integrable ν F _ hIν]
  set m := ∫ x, (F x : ℝ) ∂ρ with hm
  set mν := ∫ x, (F x : ℝ) ∂ν with hmν
  have hm0 : 0 ≤ m := integral_nonneg fun x => (F x).2
  rcases hm0.eq_or_lt with hm0 | hmpos
  · -- `F = 0` a.e.
    have hae : (fun x => (F x : ℝ)) =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => (F x).2) hF1).1 hm0.symm
    have hac : ν ≪ ρ := (Measure.absolutelyContinuous_of_le hb).trans
      (Measure.smul_absolutelyContinuous)
    have haeν : (fun x => (F x : ℝ)) =ᵐ[ν] 0 := hac.ae_le hae
    have h1 : ∫ x, (F x : ℝ) * Real.log (F x) ∂ν = 0 :=
      integral_eq_zero_of_ae (haeν.mono fun x hx => by simp only [Pi.zero_apply] at hx ⊢; simp [hx])
    have h2 : mν = 0 := integral_eq_zero_of_ae haeν
    rw [h1, h2]
    simp
  · set φ : Ω → ℝ := fun x => (F x : ℝ) * Real.log (F x) - (F x : ℝ) * Real.log m - F x + m
    have hφ0 : ∀ x, 0 ≤ φ x := fun x => xlogx_sub_le _ _ (F x).2 hmpos
    have hφi : Integrable φ ρ :=
      ((hI.sub (hF1.mul_const _)).sub hF1).add (integrable_const m)
    have hint : ∀ μ : Measure Ω, [IsProbabilityMeasure μ] →
        Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ → Integrable (fun x => (F x : ℝ)) μ →
        ∫ x, φ x ∂μ = ∫ x, (F x : ℝ) * Real.log (F x) ∂μ - (∫ x, (F x : ℝ) ∂μ) * Real.log m -
          ∫ x, (F x : ℝ) ∂μ + m := by
      intro μ _ h1 h2
      have e1 : Integrable (fun x => (F x : ℝ) * Real.log (F x) - (F x : ℝ) * Real.log m) μ :=
        h1.sub (h2.mul_const _)
      have e2 : Integrable
          (fun x => (F x : ℝ) * Real.log (F x) - (F x : ℝ) * Real.log m - (F x : ℝ)) μ :=
        e1.sub h2
      simp only [φ]
      rw [integral_add e2 (integrable_const m), integral_sub e1 h2,
        integral_sub h1 (h2.mul_const _), integral_mul_const, integral_const]
      simp
    have hρφ : ∫ x, φ x ∂ρ = ∫ x, (F x : ℝ) * Real.log (F x) ∂ρ - m * Real.log m := by
      rw [hint ρ hI hF1, ← hm]; ring
    have hνφ : ∫ x, φ x ∂ν = ∫ x, (F x : ℝ) * Real.log (F x) ∂ν - mν * Real.log m - mν + m := by
      rw [hint ν hIν hF1ν]
    have hmν0 : 0 ≤ mν := integral_nonneg fun x => (F x).2
    have hkey := xlogx_sub_le mν m hmν0 hmpos
    have hcmp := integral_le_of_le_smul hb hφ0 hφi
    rw [hρφ, hνφ] at hcmp
    calc ENNReal.ofReal (∫ x, (F x : ℝ) * Real.log (F x) ∂ν - mν * Real.log mν)
        ≤ ENNReal.ofReal (b * (∫ x, (F x : ℝ) * Real.log (F x) ∂ρ - m * Real.log m)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = b * ENNReal.ofReal (∫ x, (F x : ℝ) * Real.log (F x) ∂ρ - m * Real.log m) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg b), ENNReal.ofReal_coe_nnreal]

theorem ent_le_of_le_smul [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] {a b : ℝ≥0}
    (_ha : a • ρ ≤ ν) (hb : ν ≤ b • ρ) {f : Ω → ℝ} (hf : Measurable f) :
    entropyExt ν (fun x => (f x ^ 2).toNNReal) (hf.pow_const 2).real_toNNReal.aemeasurable ≤
      b * entropyExt ρ (fun x => (f x ^ 2).toNNReal) (hf.pow_const 2).real_toNNReal.aemeasurable :=
  entropyExt_le_of_le_smul_aux hb _ (hf.pow_const 2).real_toNNReal

end Comparison

end UniformLSI.Lib.GroundState

end
