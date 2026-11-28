import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import RieszPoincare.Providers.TagEuclid.GasBounds

/-!
# Bridge from the frozen Tablet definitions to the abstract gas

The frozen `GibbsLaw ν s (s * bds * β) 0` is the `N`-particle gas with pair kernel
`bds ‖x - y‖^{-s}` and pair coefficient `θ = β / N` (`pr:tag#insertion-density`), up to the
collision set, which is null for an atomless reference.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace RieszPoincare.Providers.TagEuclid

/-- Labelled configurations as `ParticleConfig`. -/
noncomputable def configEquiv (d N : ℕ) : (Fin N → OneParticle d) ≃ᵐ ParticleConfig d N where
  toFun Y := WithLp.toLp 2 (fun ik : Fin N × Fin d => Y ik.1 ik.2)
  invFun X := fun i => ParticlePosition X i
  left_inv Y := by funext i; ext k; simp [ParticlePosition]
  right_inv X := by ext ik; simp [ParticlePosition]
  measurable_toFun := by
    change Measurable fun Y : Fin N → OneParticle d =>
      (WithLp.toLp 2 (fun ik : Fin N × Fin d => Y ik.1 ik.2) : ParticleConfig d N)
    exact (by fun_prop : Continuous _).measurable
  measurable_invFun := by
    change Measurable fun X : ParticleConfig d N => fun i => ParticlePosition X i
    refine measurable_pi_iff.mpr fun i => ?_
    exact (by unfold ParticlePosition; fun_prop : Continuous _).measurable

theorem configEquiv_apply {d N : ℕ} (Y : Fin N → OneParticle d) :
    configEquiv d N Y = WithLp.toLp 2 (fun ik : Fin N × Fin d => Y ik.1 ik.2) := rfl

theorem particlePosition_configEquiv {d N : ℕ} (Y : Fin N → OneParticle d) (i : Fin N) :
    ParticlePosition (configEquiv d N Y) i = Y i := by
  ext k; simp [ParticlePosition, configEquiv_apply]

theorem measurable_particlePosition {d N : ℕ} (i : Fin N) :
    Measurable fun X : ParticleConfig d N => ParticlePosition X i :=
  (by unfold ParticlePosition; fun_prop : Continuous _).measurable

theorem configurationReference_eq {d N : ℕ} (μ : Measure (OneParticle d)) :
    ConfigurationReference d N μ = (Measure.pi fun _ : Fin N => μ).map (configEquiv d N) := rfl

theorem referenceLaw_eq {d : ℕ} (q : OneParticle d → ℝ) (hq1 : ∫ x, q x = 1) :
    ReferenceLaw (fun _ => 0) q = volume.withDensity (fun x => ENNReal.ofReal (q x)) := by
  unfold ReferenceLaw ReferencePartition
  simp [hq1]

/-- The Euclidean pair kernel `bds ‖x - y‖^{-s}`. -/
noncomputable def rieszG {d : ℕ} (s bds : ℝ) (x y : OneParticle d) : ℝ := bds * ‖x - y‖ ^ (-s)

theorem measurable_rieszG {d : ℕ} (s bds : ℝ) :
    Measurable (Function.uncurry (rieszG (d := d) s bds)) := by
  unfold rieszG
  exact measurable_const.mul ((measurable_fst.sub measurable_snd).norm.pow_const _)

theorem rieszG_symm {d : ℕ} (s bds : ℝ) (x y : OneParticle d) :
    rieszG s bds x y = rieszG s bds y x := by
  unfold rieszG; rw [norm_sub_rev]

theorem rieszG_nonneg {d : ℕ} {s bds : ℝ} (hb : 0 ≤ bds) (x y : OneParticle d) :
    0 ≤ rieszG s bds x y :=
  mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _)

theorem interactionWeight_nonneg {d N : ℕ} (s c ε : ℝ) (X : ParticleConfig d N) :
    0 ≤ InteractionWeight s c ε X := by
  unfold InteractionWeight
  split_ifs <;> positivity

/-- Off collisions, `InteractionWeight` is the abstract gas weight. -/
theorem pairInteraction_configEquiv {d N : ℕ} {s bds β : ℝ} (hs : s ≠ 0)
    (Y : Fin N → OneParticle d) :
    PairInteraction s (s * bds * β) 0 (configEquiv d N Y) =
      β / N * pairSum (rieszG s bds) Y := by
  unfold PairInteraction pairSum RieszKernel rieszG
  simp only [particlePosition_configEquiv, if_true]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · field_simp
  · simp

theorem collision_null {d N : ℕ} (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    (Measure.pi fun _ : Fin N => μ) {Y | configEquiv d N Y ∈ CollisionSet d N} = 0 := by
  have hsub : {Y | configEquiv d N Y ∈ CollisionSet d N} ⊆
      ⋃ a : Fin N, ⋃ b : Fin N, ⋃ (_ : a ≠ b), {Y : Fin N → OneParticle d | Y a = Y b} := by
    intro Y hY
    obtain ⟨a, b, hab, he⟩ := hY
    simp only [particlePosition_configEquiv] at he
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨a, b, hab.ne, he⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun a => measure_iUnion_null fun b => measure_iUnion_null fun hab => ?_
  cases N with
  | zero => exact a.elim0
  | succ n =>
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hab)
    have e := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) a
    set T : Set (OneParticle d × (Fin n → OneParticle d)) := {p | p.1 = p.2 b'}
    have hT : MeasurableSet T :=
      measurableSet_eq_fun measurable_fst ((measurable_pi_apply b').comp measurable_snd)
    have hpre : {Y : Fin (n + 1) → OneParticle d | Y a = Y (a.succAbove b')} =
        MeasurableEquiv.piFinSuccAbove (fun _ => OneParticle d) a ⁻¹' T := rfl
    rw [hpre, e.measure_preimage hT.nullMeasurableSet, Measure.prod_apply_symm hT]
    have h0 : ∀ y : Fin n → OneParticle d, μ ((fun x => (x, y)) ⁻¹' T) = 0 := by
      intro y
      have : (fun x => (x, y)) ⁻¹' T = {y b'} := by ext x; simp [T]
      rw [this, measure_singleton]
    simp [h0]

/-- The frozen weight agrees a.e. with the abstract gas weight. -/
theorem interactionWeight_ae {d N : ℕ} {s bds β : ℝ} (hs : 0 < s) (hb : 0 < bds) (hβ : 0 ≤ β)
    (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ Y ∂(Measure.pi fun _ : Fin N => μ),
      ENNReal.ofReal (InteractionWeight s (s * bds * β) 0 (configEquiv d N Y)) =
        gasW (rieszG s bds) (β / N) Y := by
  rcases hβ.eq_or_lt with h0 | hpos
  · subst h0
    refine Filter.Eventually.of_forall fun Y => ?_
    simp [InteractionWeight, gasW]
  · have hc : s * bds * β ≠ 0 := by positivity
    have hnull := collision_null (N := N) μ
    rw [← compl_mem_ae_iff] at hnull
    filter_upwards [hnull] with Y hY
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hY
    unfold InteractionWeight gasW
    rw [if_neg hc, if_neg (by tauto), pairInteraction_configEquiv hs.ne']

end RieszPoincare.Providers.TagEuclid

namespace RieszPoincare.Providers.TagEuclid

theorem gibbsPartition_eq {d N : ℕ} {s bds β : ℝ} (hs : 0 < s) (hb : 0 < bds) (hβ : 0 ≤ β)
    (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    GibbsPartition (N := N) μ s (s * bds * β) 0 = (gasZ μ (rieszG s bds) (β / N) N).toReal := by
  unfold GibbsPartition gasZ
  rw [configurationReference_eq, (configEquiv d N).measurableEmbedding.integral_map,
    ← integral_toReal (measurable_gasW _ (measurable_rieszG s bds) _ N).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((interactionWeight_ae hs hb hβ μ).mono fun Y hY => ?_)
  dsimp only
  rw [← hY, ENNReal.toReal_ofReal (interactionWeight_nonneg _ _ _ _)]

/-- One-label marginal of the frozen Gibbs law in terms of the abstract gas. -/
theorem gibbsLaw_map_apply {d N : ℕ} {s bds β : ℝ} (hs : 0 < s) (hb : 0 < bds) (hβ : 0 ≤ β)
    (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hZ0 : gasZ μ (rieszG s bds) (β / N) N ≠ 0) (i : Fin N) {A : Set (OneParticle d)}
    (hA : MeasurableSet A) :
    (GibbsLaw (N := N) μ s (s * bds * β) 0).map (fun X => ParticlePosition X i) A =
      (gasZ μ (rieszG s bds) (β / N) N)⁻¹ *
        ∫⁻ Y, A.indicator 1 (Y i) * gasW (rieszG s bds) (β / N) Y
          ∂(Measure.pi fun _ : Fin N => μ) := by
  have hθ : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg _)
  have hZtop : gasZ μ (rieszG s bds) (β / N) N ≠ ⊤ :=
    ((gasZ_le_one μ _ (rieszG_nonneg hb.le) hθ N).trans_lt ENNReal.one_lt_top).ne
  have hpm := measurable_particlePosition (d := d) i hA
  rw [Measure.map_apply (measurable_particlePosition i) hA]
  unfold GibbsLaw
  rw [withDensity_apply _ hpm, ← lintegral_indicator hpm, configurationReference_eq,
    lintegral_map_equiv, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hZ0)]
  refine lintegral_congr_ae ((interactionWeight_ae hs hb hβ μ).mono fun Y hY => ?_)
  have hmem : configEquiv d N Y ∈ (fun X => ParticlePosition X i) ⁻¹' A ↔ Y i ∈ A := by
    simp [particlePosition_configEquiv]
  dsimp only
  by_cases h : Y i ∈ A
  · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
    rw [gibbsPartition_eq hs hb hβ μ, ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
      hY, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hZ0 hZtop), ENNReal.ofReal_toReal hZtop]
    simp
  · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]
    simp

end RieszPoincare.Providers.TagEuclid
