import RieszPoincare.Providers.BPCompact.Sphere

set_option autoImplicit false

/-!
# `thm:boundedprofile#tagged-profile-compactness` (E-52)

Source L3765–L3774: the positive measures of mass at most one are vaguely compact and metrizable,
so the laws of `μ̃_{N_k}` under probability laws `ν_k` have a subsequential vague limit `Π`.


one-point compactification of `ℝ^d`; `PMB d = ProbabilityMeasure (Sph d)` is compact metrizable
(Prokhorov + Lévy–Prokhorov), hence so is `ProbabilityMeasure (PMB d)`, and the laws have a
weakly convergent subsequence with limit `Q`.  The limit `Θ` is the image of `Q` under the
(Giry-measurable) restriction `sphPull` to `ℝ^d`, which loses exactly the escaped mass.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace RieszPoincare.Providers.BPCompact

open RieszPoincare.Providers.BPFixed RieszPoincare.Providers.EuclidBulk

variable {d : ℕ}

theorem isProbabilityMeasure_tagMeasure {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N) :
    IsProbabilityMeasure (tagMeasure X) := by
  constructor
  unfold tagMeasure
  rw [dif_pos hN]
  have hN' : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  simp [ENNReal.inv_mul_cancel hN' (ENNReal.natCast_ne_top N)]

/-- `μ̃_N`, pushed to the sphere, as a point of `PMB d`. -/
def tagPush {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N) : PMB d :=
  (⟨(tagMeasure X).map (sphEmb d), by
    have := isProbabilityMeasure_tagMeasure hN X
    exact Measure.isProbabilityMeasure_map (measurableEmbedding_sphEmb d).measurable.aemeasurable⟩ :
    ProbabilityMeasure (Sph d))

theorem sphPull_tagPush {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N) :
    sphPull (tagPush hN X) = tagMeasure X :=
  (measurableEmbedding_sphEmb d).comap_map _

theorem continuous_tagPush {N : ℕ} (hN : 0 < N) :
    Continuous (tagPush (d := d) hN) := by
  have h : Continuous fun X : ParticleConfig d N => (tagPush hN X).toPM := by
    refine ProbabilityMeasure.continuous_iff_forall_continuous_lintegral.2 fun f => ?_
    have e : ∀ X : ParticleConfig d N,
        ∫⁻ ω, (f ω : ℝ≥0∞) ∂(tagPush hN X).toMeasure =
          (N : ℝ≥0∞)⁻¹ * ∑ j : Fin N,
            (f (sphEmb d (ParticlePosition X j - ParticlePosition X ⟨0, hN⟩)) : ℝ≥0∞) := by
      intro X
      change ∫⁻ ω, (f ω : ℝ≥0∞) ∂((tagMeasure X).map (sphEmb d)) = _
      rw [(measurableEmbedding_sphEmb d).lintegral_map, lintegral_tagMeasure hN]
    simp_rw [e]
    refine (ENNReal.continuous_const_mul (by simp [hN.ne'])).comp
      (continuous_finsetSum _ fun j _ => ENNReal.continuous_coe.comp
        (f.continuous.comp ((isOpenEmbedding_sphEmb d).continuous.comp ?_)))
    exact (RieszPoincare.WholeTail.contDiff_particlePosition j).continuous.sub
      (RieszPoincare.WholeTail.contDiff_particlePosition _).continuous
  exact h

theorem measurable_tagPush {N : ℕ} (hN : 0 < N) : Measurable (tagPush (d := d) hN) :=
  (continuous_tagPush hN).measurable

/-- **`thm:boundedprofile#tagged-profile-compactness`** (L3765–L3774). -/
theorem bpTaggedCompactness : BPTaggedCompactnessStep := by
  intro d N ν hν hN
  let Q : ℕ → ProbabilityMeasure (PMB d) := fun k =>
    ⟨(ν k).map (tagPush (hN k)), Measure.isProbabilityMeasure_map (measurable_tagPush (hN k)).aemeasurable⟩
  obtain ⟨Qlim, τ, hτ, hlim⟩ := CompactSpace.tendsto_subseq Q
  have hpull : AEMeasurable (sphPull (d := d)) (Qlim : Measure (PMB d)) :=
    measurable_sphPull.aemeasurable
  refine ⟨τ, hτ, (Qlim : Measure (PMB d)).map sphPull, Measure.isProbabilityMeasure_map hpull, ?_, ?_⟩
  · have hs : MeasurableSet {μ : Measure (OneParticle d) | μ univ ≤ 1} :=
      (Measure.measurable_coe MeasurableSet.univ) measurableSet_Iic
    rw [ae_map_iff hpull hs]
    exact ae_of_all _ fun P => sphPull_univ_le P
  · intro n φ hφ Φ
    have hc : Continuous fun P : PMB d => Φ (fun i => tagPairing (sphPull P) (φ i)) :=
      Φ.continuous.comp (continuous_pi fun i => continuous_tagPairing_sphPull (hφ i))
    let F : PMB d →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) F
    have hmeas : Measurable fun μ : Measure (OneParticle d) =>
        Φ (fun i => tagPairing μ (φ i)) :=
      Φ.continuous.measurable.comp
        (measurable_pi_lambda _ fun i => measurable_tagPairing _ (hφ i).1.measurable)
    rw [integral_map hpull hmeas.aestronglyMeasurable]
    refine h.congr fun k => ?_
    change ∫ P, F P ∂((ν (τ k)).map (tagPush (hN (τ k)))) = _
    rw [integral_map (measurable_tagPush _).aemeasurable F.continuous.aestronglyMeasurable]
    simp only [F, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
      sphPull_tagPush]

end RieszPoincare.Providers.BPCompact

end
