module

public import RieszPoincare.Providers.TorusKernel.KernelRegularity

@[expose] public section

/-!
# The torus canonical law is a probability measure (minimal premises)

For the frozen periodic Riesz kernel `RieszKernel d s a 0` with `2 ≤ d`, `0 ≤ s < d`, `0 < a`,
`β ≥ 0`, and any pointwise-nonnegative `q` with `0 < ∫ q` (no normalization, no measurability,
no continuity: integrability of `q` follows from `0 < ∫ q`), the frozen `CanonicalLaw` is a
probability measure. Re-proves the auditor probe `AudT5.canonical_isProb` without `q > 0`
continuous.
-/

open MeasureTheory

namespace RieszPoincare.Providers.Misc

open RieszPoincare.Providers.TorusKernel

/-- Generic version: a measurable kernel bounded below, `q ≥ 0`, `0 < ∫ q`, `β ≥ 0`. -/
theorem gibbsWeight_normalizer_of_pos {d N : ℕ} (g q : UnitAddTorus (Fin d) → ℝ)
    (hg : Measurable g) (c : ℝ) (hc : 0 ≤ c) (hgl : ∀ x, -c ≤ g x)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : 0 < ∫ x, q x) (β : ℝ) (hβ : 0 ≤ β) :
    Integrable (GibbsWeight (N := N) g q β) (volume : Measure (Configuration d N)) ∧
    0 < ∫ X, GibbsWeight (N := N) g q β X ∂(volume : Measure (Configuration d N)) ∧
    IsProbabilityMeasure (CanonicalLaw (N := N) g q β) := by
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra h
    rw [integral_undef h] at hq1
    exact lt_irrefl _ hq1
  have hPi := productDensity_integrable (N := N) q hqi
  have hP0 : ∀ X : Configuration d N, 0 ≤ ProductDensity q X := fun X =>
    Finset.prod_nonneg fun i _ => hq0 _
  have hEm : Measurable (fun X : Configuration d N => Real.exp (-β * PairEnergy g X)) :=
    (measurable_const.mul (pairEnergy_measurable g hg)).exp
  have hmeas : AEStronglyMeasurable (GibbsWeight (N := N) g q β)
      (volume : Measure (Configuration d N)) := by
    have : (GibbsWeight (N := N) g q β) =
        fun X => Real.exp (-β * PairEnergy g X) * ProductDensity q X := rfl
    rw [this]
    exact hEm.aestronglyMeasurable.mul hPi.aestronglyMeasurable
  have hW0 : ∀ X : Configuration d N, 0 ≤ GibbsWeight g q β X := fun X =>
    mul_nonneg (Real.exp_nonneg _) (hP0 X)
  have hint : Integrable (GibbsWeight (N := N) g q β) (volume : Measure (Configuration d N)) := by
    refine Integrable.mono' (hPi.const_mul (Real.exp (β * c * N))) hmeas
      (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (hW0 X)]
    have hA := pairEnergy_lower g c hc hgl X
    have hex : Real.exp (-β * PairEnergy g X) ≤ Real.exp (β * c * N) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hA hβ]
    exact mul_le_mul_of_nonneg_right hex (hP0 X)
  have hpos : 0 < ∫ X, GibbsWeight (N := N) g q β X ∂(volume : Measure (Configuration d N)) := by
    rw [integral_pos_iff_support_of_nonneg hW0 hint]
    have hsupp : Function.support (GibbsWeight (N := N) g q β) =
        Function.support (ProductDensity (N := N) q) := by
      ext X
      simp [GibbsWeight, Function.mem_support, (Real.exp_pos _).ne']
    rw [hsupp, ← integral_pos_iff_support_of_nonneg hP0 hPi, productDensity_integral]
    exact pow_pos hq1 N
  refine ⟨hint, hpos, ⟨?_⟩⟩
  unfold CanonicalLaw NormalizedTilt
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (Filter.Eventually.of_forall fun X => div_nonneg (hW0 X) hpos.le),
    integral_div, div_self hpos.ne', ENNReal.ofReal_one]

/-- The frozen torus canonical law `CanonicalLaw (RieszKernel d s a 0) q β` is a probability
measure for `2 ≤ d`, `0 ≤ s < d`, `0 < a`, `0 ≤ β`, `q ≥ 0` with `0 < ∫ q`. -/
theorem canonicalLaw_isProbability {d N : ℕ} (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 ≤ s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) (hβ : 0 ≤ β) (q : UnitAddTorus (Fin d) → ℝ)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : 0 < ∫ x, q x) :
    IsProbabilityMeasure (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) := by
  obtain ⟨c, hc, h⟩ := RieszL1Foundation d hd s a hs hsd ha
  obtain ⟨hm, -, -, -, hl, -⟩ := h 0 le_rfl
  exact (gibbsWeight_normalizer_of_pos _ q hm c hc hl hq0 hq1 β hβ).2.2

end RieszPoincare.Providers.Misc
