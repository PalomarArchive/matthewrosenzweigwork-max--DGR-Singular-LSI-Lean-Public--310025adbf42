import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import RieszPoincare.Providers.TagEuclid.Model
import RieszPoincare.Providers.EuclidIBP.GibbsDensity

/-!
# Normalization of the frozen Euclidean Gibbs laws

`GibbsLaw μ s coupling 0` is a probability measure, with partition function in `(0, 1]`,
whenever the one-particle reference `μ` is an atomless probability measure, `s > 0` and
`coupling ≥ 0`. Instances: `ReferenceLaw V 1` with `e^{-V}` integrable, `ReferenceLaw 0 q` with
`q ≥ 0`, `∫ q = 1`, and `ReferenceLaw (-m) 1` with `∫ e^m = 1` (all for `d > 0`).
-/

set_option autoImplicit false

open MeasureTheory

namespace RieszPoincare.Providers.Norm

variable {d N : ℕ}

theorem measurable_pairInteraction (s coupling ε : ℝ) :
    Measurable (PairInteraction (d := d) (N := N) s coupling ε) := by
  unfold PairInteraction
  refine measurable_const.mul
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)
  have hij : Measurable fun X : ParticleConfig d N =>
      ParticlePosition X i - ParticlePosition X j :=
    (TagEuclid.measurable_particlePosition i).sub (TagEuclid.measurable_particlePosition j)
  by_cases h : i < j
  · simp only [h, if_true]
    unfold RieszKernel
    by_cases hε : ε = 0
    · simp only [hε, if_true]
      exact (hij.norm.pow_const _).div_const _
    · simp only [hε, if_false]
      exact (((hij.norm.pow_const 2).add_const _).pow_const _).div_const _
  · simp only [h, if_false]
    exact measurable_const

theorem measurable_interactionWeight (s coupling : ℝ) :
    Measurable (InteractionWeight (d := d) (N := N) s coupling 0) := by
  by_cases hc : coupling = 0
  · have : InteractionWeight (d := d) (N := N) s coupling 0 = fun _ => 1 := by
      funext X; simp [InteractionWeight, hc]
    rw [this]; exact measurable_const
  · classical
    have : InteractionWeight (d := d) (N := N) s coupling 0 = fun X =>
        if X ∈ CollisionSet d N then 0 else Real.exp (-PairInteraction s coupling 0 X) := by
      funext X; simp [InteractionWeight, hc]
    rw [this]
    exact Measurable.ite EuclidIBP.isClosed_collisionSet.measurableSet measurable_const
      (Real.measurable_exp.comp (measurable_pairInteraction s coupling 0).neg)

theorem interactionWeight_le_one {s coupling : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    (X : ParticleConfig d N) : InteractionWeight s coupling 0 X ≤ 1 := by
  unfold InteractionWeight
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · rw [Real.exp_le_one_iff, neg_nonpos]
    unfold PairInteraction
    refine mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    split_ifs
    · unfold RieszKernel; simp only [if_true]; positivity
    · exact le_rfl

theorem interactionWeight_pos_of_notMem {s coupling : ℝ} {X : ParticleConfig d N}
    (hX : X ∉ CollisionSet d N) : 0 < InteractionWeight s coupling 0 X := by
  unfold InteractionWeight
  split_ifs with h1 h2
  · exact one_pos
  · exact absurd h2.2 hX
  · exact Real.exp_pos _

/-- **General normalization.** For an atomless one-particle probability law `μ`, `s > 0` and
`coupling ≥ 0`, the Gibbs law is a probability measure and `0 < Z ≤ 1`. -/
theorem gibbsLaw_isProbability_of_reference (μ : Measure (OneParticle d))
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) :
    IsProbabilityMeasure (GibbsLaw (N := N) μ s coupling 0) ∧
      0 < GibbsPartition (N := N) μ s coupling 0 ∧ GibbsPartition (N := N) μ s coupling 0 ≤ 1 := by
  set Q := ConfigurationReference d N μ with hQdef
  have hQ : IsProbabilityMeasure Q := by
    rw [hQdef, TagEuclid.configurationReference_eq]
    exact Measure.isProbabilityMeasure_map (TagEuclid.configEquiv d N).measurable.aemeasurable
  have hIWm := measurable_interactionWeight (d := d) (N := N) s coupling
  have hIWint : Integrable (InteractionWeight (d := d) (N := N) s coupling 0) Q :=
    (integrable_const (1 : ℝ)).mono' hIWm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (TagEuclid.interactionWeight_nonneg s coupling 0 X)]
        exact interactionWeight_le_one hs hc X)
  have hQcoll : Q (CollisionSet d N) = 0 := by
    rw [hQdef, TagEuclid.configurationReference_eq,
      Measure.map_apply (TagEuclid.configEquiv d N).measurable
        EuclidIBP.isClosed_collisionSet.measurableSet]
    exact TagEuclid.collision_null μ
  have hZg : 0 < GibbsPartition (N := N) μ s coupling 0 := by
    unfold GibbsPartition
    rw [integral_pos_iff_support_of_nonneg (TagEuclid.interactionWeight_nonneg s coupling 0)
      hIWint]
    have hsupp : (CollisionSet d N)ᶜ ⊆
        Function.support (InteractionWeight (d := d) (N := N) s coupling 0) :=
      fun X hX => (interactionWeight_pos_of_notMem hX).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsupp)
    rw [measure_compl EuclidIBP.isClosed_collisionSet.measurableSet (measure_ne_top _ _),
      hQcoll, measure_univ]
    simp
  have hZle : GibbsPartition (N := N) μ s coupling 0 ≤ 1 := by
    unfold GibbsPartition
    calc ∫ X, InteractionWeight s coupling 0 X ∂Q ≤ ∫ _X, (1 : ℝ) ∂Q :=
          integral_mono hIWint (integrable_const _) (interactionWeight_le_one hs hc)
      _ = 1 := by simp
  refine ⟨⟨?_⟩, hZg, hZle⟩
  show (Q.withDensity _) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_const_mul]
    show ENNReal.ofReal ((GibbsPartition (N := N) μ s coupling 0)⁻¹ *
      GibbsPartition (N := N) μ s coupling 0) = 1
    rw [inv_mul_cancel₀ hZg.ne', ENNReal.ofReal_one]
  · exact hIWint.const_mul _
  · exact Filter.Eventually.of_forall fun X =>
      mul_nonneg (inv_nonneg.mpr hZg.le) (TagEuclid.interactionWeight_nonneg s coupling 0 X)

/-- A reference law with integrable nonnegative unnormalized density and positive partition
function is a probability measure. -/
theorem referenceLaw_isProbability_of (V b : OneParticle d → ℝ)
    (hb : ∀ x, 0 ≤ b x * Real.exp (-V x)) (hint : Integrable fun x => b x * Real.exp (-V x))
    (hZ : 0 < ReferencePartition V b) : IsProbabilityMeasure (ReferenceLaw V b) := by
  constructor
  rw [ReferenceLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_const_mul]
    show ENNReal.ofReal ((ReferencePartition V b)⁻¹ * ReferencePartition V b) = 1
    rw [inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]
  · exact hint.const_mul _
  · exact Filter.Eventually.of_forall fun x => mul_nonneg (inv_nonneg.mpr hZ.le) (hb x)

theorem referenceLaw_nullSingleton (hd : 0 < d) (V b : OneParticle d → ℝ) :
    NullSingletonClass (ReferenceLaw V b) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  constructor
  intro x
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

/-- **Deliverable 1.** Potential reference `e^{-V} dx` with `e^{-V}` integrable. No regularity
of `V` is needed. -/
theorem gibbsLaw_isProbability (hd : 0 < d) {s coupling : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    (V : OneParticle d → ℝ) (hint : Integrable fun x => Real.exp (-V x)) :
    IsProbabilityMeasure (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0) ∧
      0 < GibbsPartition (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0 ∧
      GibbsPartition (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0 ≤ 1 ∧
      IsProbabilityMeasure (ReferenceLaw V (fun _ => 1)) ∧
      0 < ReferencePartition V (fun _ => 1) := by
  have hZ : 0 < ReferencePartition V (fun _ : OneParticle d => (1 : ℝ)) := by
    unfold ReferencePartition; simp only [one_mul]; exact integral_exp_pos hint
  have := referenceLaw_isProbability_of V (fun _ => 1)
    (fun x => by simp only [one_mul]; positivity) (by simpa only [one_mul] using hint) hZ
  have := referenceLaw_nullSingleton hd V (fun _ => 1)
  exact ⟨(gibbsLaw_isProbability_of_reference _ hs hc).1,
    (gibbsLaw_isProbability_of_reference _ hs hc).2.1,
    (gibbsLaw_isProbability_of_reference _ hs hc).2.2, inferInstance, hZ⟩

theorem referencePartition_density (q : OneParticle d → ℝ) :
    ReferencePartition (fun _ => 0) q = ∫ x, q x := by
  simp [ReferencePartition]

/-- **Deliverable 2a.** Density reference `q dx`, `q ≥ 0`, `∫ q = 1` (the `pr:tag` form). -/
theorem gibbsLaw_density_isProbability (hd : 0 < d) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (q : OneParticle d → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1) :
    IsProbabilityMeasure (GibbsLaw (N := N) (ReferenceLaw (fun _ => 0) q) s coupling 0) ∧
      0 < GibbsPartition (N := N) (ReferenceLaw (fun _ => 0) q) s coupling 0 ∧
      GibbsPartition (N := N) (ReferenceLaw (fun _ => 0) q) s coupling 0 ≤ 1 ∧
      IsProbabilityMeasure (ReferenceLaw (fun _ => 0) q) ∧
      ReferencePartition (fun _ => 0) q = 1 := by
  have hZ : ReferencePartition (fun _ : OneParticle d => (0 : ℝ)) q = 1 := by
    rw [referencePartition_density, hq1]
  have hqi : Integrable q := Integrable.of_integral_ne_zero (by rw [hq1]; norm_num)
  have := referenceLaw_isProbability_of (fun _ => 0) q
    (fun x => by simp only [neg_zero, Real.exp_zero, mul_one]; exact hq0 x)
    (by simpa only [neg_zero, Real.exp_zero, mul_one] using hqi) (by rw [hZ]; exact one_pos)
  have := referenceLaw_nullSingleton hd (fun _ => 0) q
  exact ⟨(gibbsLaw_isProbability_of_reference _ hs hc).1,
    (gibbsLaw_isProbability_of_reference _ hs hc).2.1,
    (gibbsLaw_isProbability_of_reference _ hs hc).2.2, inferInstance, hZ⟩

/-- **Deliverable 2b.** Reference `e^{m} dx` written as `ReferenceLaw (-m) 1`, with `∫ e^m = 1`
(the `thm:boundedprofile` / `cor:prescribed` form). -/
theorem gibbsLaw_expRef_isProbability (hd : 0 < d) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (m : OneParticle d → ℝ) (hm1 : ∫ x, Real.exp (m x) = 1) :
    IsProbabilityMeasure
        (GibbsLaw (N := N) (ReferenceLaw (fun x => -m x) (fun _ => 1)) s coupling 0) ∧
      0 < GibbsPartition (N := N) (ReferenceLaw (fun x => -m x) (fun _ => 1)) s coupling 0 ∧
      GibbsPartition (N := N) (ReferenceLaw (fun x => -m x) (fun _ => 1)) s coupling 0 ≤ 1 ∧
      IsProbabilityMeasure (ReferenceLaw (fun x => -m x) (fun _ => 1)) ∧
      ReferencePartition (fun x => -m x) (fun _ => 1) = 1 := by
  have hint : Integrable fun x => Real.exp (- -m x) := by
    simp only [neg_neg]
    exact Integrable.of_integral_ne_zero (by rw [hm1]; norm_num)
  obtain ⟨h1, h2, h3, h4, -⟩ := gibbsLaw_isProbability (N := N) hd hs hc (fun x => -m x) hint
  refine ⟨h1, h2, h3, h4, ?_⟩
  simp [ReferencePartition, hm1]

end RieszPoincare.Providers.Norm
