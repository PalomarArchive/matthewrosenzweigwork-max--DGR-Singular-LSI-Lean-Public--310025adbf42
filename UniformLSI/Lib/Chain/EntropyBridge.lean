module

public import Mathlib
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Lib.Ext.EntropyDuality

/-!
# Bridge: frozen `entropyExt` = relative entropy of the tilted measure

`entropyExt_eq_klDiv`: for measurable `F ≥ 0` with `∫ F dP = 1`,
`Ent_P(F) = KL(F·P ‖ P)` (both sides in `[0, ∞]`).  Namespace `UniformLSI.Lib.Chain`.
-/

@[expose] public section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Chain

open UniformLSI

theorem entropyExt_eq_klDiv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Ω → ℝ≥0) (hFm : Measurable F)
    (hF1 : ∫ x, (F x : ℝ) ∂P = 1) :
    entropyExt P F hFm.aemeasurable = klDiv (P.withDensity fun x => (F x : ℝ≥0∞)) P := by
  set Q : Measure Ω := P.withDensity fun x => (F x : ℝ≥0∞) with hQ
  have hFe : Measurable fun x => (F x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hFm
  have hFi : Integrable (fun x => (F x : ℝ)) P := by
    by_contra h
    rw [integral_undef h] at hF1
    exact zero_ne_one hF1
  have hQuniv : Q Set.univ = 1 := by
    rw [hQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have : ∫⁻ x, (F x : ℝ≥0∞) ∂P = ENNReal.ofReal (∫ x, (F x : ℝ) ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall fun x => (F x).2)]
      refine lintegral_congr fun x => ?_
      simp
    rw [this, hF1]; simp
  have : IsProbabilityMeasure Q := ⟨hQuniv⟩
  have hQac : Q ≪ P := withDensity_absolutelyContinuous P _
  have hrn : ∀ᵐ x ∂P, Q.rnDeriv P x = (F x : ℝ≥0∞) := Measure.rnDeriv_withDensity P hFe
  have hrn' : ∀ᵐ x ∂P, (Q.rnDeriv P x).toReal * Real.log (Q.rnDeriv P x).toReal =
      (F x : ℝ) * Real.log (F x) := by
    filter_upwards [hrn] with x hx
    rw [hx]; simp
  by_cases hI : Integrable (fun x => (F x : ℝ) * Real.log (F x)) P
  · have hI' : Integrable (llr Q P) Q := by
      rw [← integrable_rnDeriv_mul_log_iff hQac]
      exact hI.congr (hrn'.mono fun x hx => hx.symm)
    rw [klDiv_of_ac_of_integrable hQac hI', Ext.entropyExt_of_integrable P F _ hI]
    have h2 : ∫ x, llr Q P x ∂Q = ∫ x, (F x : ℝ) * Real.log (F x) ∂P := by
      rw [← integral_rnDeriv_mul_log hQac]
      exact integral_congr_ae hrn'
    rw [h2, hF1]
    simp [measureReal_def, hQuniv]
  · have hI' : ¬ Integrable (llr Q P) Q := by
      rw [← integrable_rnDeriv_mul_log_iff hQac]
      intro h
      exact hI (h.congr hrn')
    rw [klDiv_of_not_integrable hI', Ext.entropyExt_of_not_integrable P F _ hI]

end UniformLSI.Lib.Chain
