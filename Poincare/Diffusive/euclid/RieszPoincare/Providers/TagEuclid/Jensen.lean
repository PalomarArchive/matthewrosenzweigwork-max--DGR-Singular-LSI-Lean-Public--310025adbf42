import Tablet.Preamble

/-!
# Jensen's inequality for `exp (-f)` in Lebesgue-integral form

Used for both Jensen steps of `pr:tag` (`pr:tag#partition-jensen`, `pr:tag#marginal-lower`).
-/

set_option autoImplicit false

open MeasureTheory

namespace RieszPoincare.Providers.TagEuclid

/-- Jensen for the convex function `t ↦ exp (-t)` on a finite measure, with the mean of `f`
bounded by `M` in Lebesgue-integral form (no integrability hypothesis needed). -/
theorem exp_neg_jensen {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (f : Ω → ℝ) (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (M : ℝ) (hM : 0 ≤ M)
    (hint : ∫⁻ ω, ENNReal.ofReal (f ω) ∂ρ ≤ ENNReal.ofReal M * ρ Set.univ) :
    ENNReal.ofReal (Real.exp (-M)) * ρ Set.univ ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-f ω)) ∂ρ := by
  have hfi : Integrable f ρ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)]
    exact lt_of_le_of_lt hint (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  have hexp_int : Integrable (fun ω => Real.exp (-f ω)) ρ := by
    refine Integrable.of_bound (C := 1) (hf.neg.exp).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [hf0 ω])
  have hm : ρ Set.univ = ENNReal.ofReal (ρ.real Set.univ) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ρ Set.univ)]
  set m := ρ.real Set.univ with hm_def
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hfint : ∫ ω, f ω ∂ρ ≤ M * m := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf0)
    rw [← h1, hm, ← ENNReal.ofReal_mul hM] at hint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hint
  have hpt : ∀ ω, Real.exp (-M) * (1 + M - f ω) ≤ Real.exp (-f ω) := by
    intro ω
    have h2 := Real.add_one_le_exp (M - f ω)
    calc Real.exp (-M) * (1 + M - f ω) ≤ Real.exp (-M) * Real.exp (M - f ω) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = Real.exp (-f ω) := by rw [← Real.exp_add]; ring_nf
  have hle : Real.exp (-M) * m ≤ ∫ ω, Real.exp (-f ω) ∂ρ := by
    have hlin : Integrable (fun ω => Real.exp (-M) * (1 + M - f ω)) ρ :=
      ((integrable_const (1 + M)).sub hfi).const_mul _
    have h1 := integral_mono hlin hexp_int hpt
    have h3 : ∫ ω, Real.exp (-M) * (1 + M - f ω) ∂ρ
        = Real.exp (-M) * (m * (1 + M) - ∫ ω, f ω ∂ρ) := by
      rw [integral_const_mul, integral_sub (integrable_const _) hfi, integral_const,
        smul_eq_mul]
    rw [h3] at h1
    have hE := (Real.exp_pos (-M)).le
    nlinarith
  rw [← ofReal_integral_eq_lintegral_ofReal hexp_int
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le), hm,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hle

end RieszPoincare.Providers.TagEuclid
