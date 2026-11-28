import Tablet.GibbsLaw

/-!
# The configuration reference measure as a density against a Haar measure

`ConfigurationReference d N (volume.withDensity q)` equals `configHaar d N` with density
`X ↦ ∏ i, q (x_i)`, where `configHaar d N` (the image of `volume^{⊗N}` under the coordinate
identification) is an additive Haar measure on `ParticleConfig d N`.
-/

open MeasureTheory Measure

namespace RieszPoincare.EuclidIBP

variable {d N : ℕ}

/-- `X ↦ x_i` as a continuous linear map. -/
noncomputable def posCLM (d N : ℕ) (i : Fin N) : ParticleConfig d N →L[ℝ] OneParticle d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ParticlePosition X i
      map_add' := fun X Y => by ext k; simp [ParticlePosition]
      map_smul' := fun c X => by ext k; simp [ParticlePosition] }

@[simp] lemma posCLM_apply (i : Fin N) (X : ParticleConfig d N) :
    posCLM d N i X = ParticlePosition X i := rfl

/-- The coordinate identification `(R^d)^N ≃ R^{N×d}`. -/
noncomputable def configEquiv (d N : ℕ) : (Fin N → OneParticle d) ≃L[ℝ] ParticleConfig d N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun Y => WithLp.toLp 2 (fun ik : Fin N × Fin d => Y ik.1 ik.2)
      invFun := fun X i => ParticlePosition X i
      map_add' := fun X Y => by ext ik; simp
      map_smul' := fun c X => by ext ik; simp
      left_inv := fun Y => by funext i; ext k; simp [ParticlePosition]
      right_inv := fun X => by ext ik; simp [ParticlePosition] }

@[simp] lemma configEquiv_symm_apply (X : ParticleConfig d N) (i : Fin N) :
    (configEquiv d N).symm X i = ParticlePosition X i := rfl

/-- The Haar measure on configuration space used as base measure. -/
noncomputable def configHaar (d N : ℕ) : Measure (ParticleConfig d N) :=
  Measure.map (configEquiv d N) (Measure.pi fun _ : Fin N => (volume : Measure (OneParticle d)))

instance (d N : ℕ) : (configHaar d N).IsAddHaarMeasure := by
  unfold configHaar; exact (configEquiv d N).isAddHaarMeasure_map _

lemma configurationReference_eq_map (μ : Measure (OneParticle d)) :
    ConfigurationReference d N μ = Measure.map (configEquiv d N) (Measure.pi fun _ => μ) := rfl

/-- Tonelli for products of one-variable functions over a finite power. -/
lemma lintegral_pi_fin_prod {α : Type*} [MeasurableSpace α] :
    ∀ (n : ℕ) (μ : Fin n → Measure α) [∀ i, SigmaFinite (μ i)] (f : Fin n → α → ENNReal),
      (∀ i, Measurable (f i)) →
      ∫⁻ y, ∏ i, f i (y i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i)
  | 0, μ, _, f, _ => by simp
  | n + 1, μ, _, f, hf => by
    have hp := measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) => μ i) 0
    rw [← hp.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin n → α => ∏ x, f x.succ (y x))
      (hf 0).aemeasurable (Measurable.aemeasurable (Finset.measurable_prod _ fun i _ =>
      (hf i.succ).comp (measurable_pi_apply i))), lintegral_pi_fin_prod n _ _ (fun i => hf i.succ)]

lemma pi_withDensity_eq {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : Measure α) [SigmaFinite μ]
    (q : α → ENNReal) (hq : Measurable q) [SigmaFinite (μ.withDensity q)] :
    Measure.pi (fun _ : Fin n => μ.withDensity q) =
      (Measure.pi fun _ : Fin n => μ).withDensity (fun y => ∏ i, q (y i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_pi_fin_prod n _ (fun _ => q) (fun _ => hq)]
  simp_rw [withDensity_apply _ (hs _)]

lemma map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (ν : Measure α) (G : β → ENNReal) (hG : Measurable G) :
    Measure.map e (ν.withDensity (fun y => G (e y))) = (Measure.map e ν).withDensity G := by
  ext A hA
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (e.measurable hA),
    withDensity_apply _ hA, setLIntegral_map hA hG e.measurable]

/-- The configuration reference of a continuous nonnegative density. -/
theorem configurationReference_withDensity (q : OneParticle d → ℝ) (hq : Continuous q)
    (hq0 : ∀ x, 0 ≤ q x) :
    ConfigurationReference d N (volume.withDensity fun x => ENNReal.ofReal (q x)) =
      (configHaar d N).withDensity
        (fun X => ENNReal.ofReal (∏ i, q (ParticlePosition X i))) := by
  rw [configurationReference_eq_map,
    pi_withDensity_eq N _ (fun x => ENNReal.ofReal (q x))
      (ENNReal.measurable_ofReal.comp hq.measurable)]
  let e : (Fin N → OneParticle d) ≃ᵐ ParticleConfig d N :=
    (configEquiv d N).toHomeomorph.toMeasurableEquiv
  have hG : Measurable (fun X : ParticleConfig d N =>
      ENNReal.ofReal (∏ i, q (ParticlePosition X i))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (continuous_finsetProd _ fun i _ => hq.comp (posCLM d N i).continuous).measurable
  have := map_withDensity_equiv e (Measure.pi fun _ : Fin N => (volume : Measure (OneParticle d)))
    _ hG
  have he : (⇑e : (Fin N → OneParticle d) → ParticleConfig d N) = configEquiv d N := rfl
  rw [he] at this
  rw [configHaar, ← this]
  congr 2
  funext y
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hq0 _)]
  simp only [← configEquiv_symm_apply, ContinuousLinearEquiv.symm_apply_apply]

end RieszPoincare.EuclidIBP
