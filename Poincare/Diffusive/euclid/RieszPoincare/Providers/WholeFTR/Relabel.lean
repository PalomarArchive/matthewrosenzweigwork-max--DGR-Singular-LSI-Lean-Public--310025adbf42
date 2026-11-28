import RieszPoincare.Providers.WholeFTR.Basic
import RieszPoincare.Providers.WholeMain.Translation

set_option autoImplicit false

/-!
# Permutation invariance of the whole-space Gibbs law (L319, L3338)

`relabel σ` is a linear isometry of `ParticleConfig d N`; the configuration reference (a product
law) and the interaction weight (an even kernel summed over unordered pairs) are invariant, so
`wholeLaw` is invariant under relabeling.  Gradients transform isometrically.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.WholeFTR

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain

variable {d N : ℕ}

/-- `relabel σ` as a linear isometry equivalence. -/
noncomputable def relabelLIE (σ : Equiv.Perm (Fin N)) :
    ParticleConfig d N ≃ₗᵢ[ℝ] ParticleConfig d N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodCongr σ (Equiv.refl (Fin d))).symm

theorem relabelLIE_apply (σ : Equiv.Perm (Fin N)) (X : ParticleConfig d N) :
    relabelLIE σ X = relabel σ X := by
  ext ⟨i, k⟩
  simp [relabelLIE, relabel, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

theorem coe_relabelLIE (σ : Equiv.Perm (Fin N)) :
    (relabelLIE (d := d) σ : ParticleConfig d N → ParticleConfig d N) = relabel σ :=
  funext (relabelLIE_apply σ)

theorem norm_relabel (σ : Equiv.Perm (Fin N)) (X : ParticleConfig d N) :
    ‖relabel σ X‖ = ‖X‖ := by
  rw [← relabelLIE_apply]; exact (relabelLIE σ).norm_map X

theorem relabel_relabel (σ τ : Equiv.Perm (Fin N)) (X : ParticleConfig d N) :
    relabel σ (relabel τ X) = relabel (τ * σ) X := by
  ext ⟨i, k⟩; simp [relabel]

theorem contDiff_comp_relabel {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f)
    (σ : Equiv.Perm (Fin N)) : ContDiff ℝ ∞ fun X => f (relabel σ X) := by
  rw [← coe_relabelLIE]
  exact hf.comp (relabelLIE σ).contDiff

/-- `‖∇(f ∘ relabel σ)(X)‖ = ‖∇f(relabel σ X)‖`. -/
theorem norm_gradient_comp_relabel {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ ∞ f)
    (σ : Equiv.Perm (Fin N)) (X : ParticleConfig d N) :
    ‖gradient (fun Y => f (relabel σ Y)) X‖ = ‖gradient f (relabel σ X)‖ := by
  have hfd : HasFDerivAt f (fderiv ℝ f (relabelLIE σ X)) (relabelLIE σ X) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  have h := hfd.comp X ((relabelLIE (d := d) σ).hasFDerivAt (x := X))
  have e : (fun Y => f (relabel σ Y)) = f ∘ (relabelLIE (d := d) σ) := by
    rw [coe_relabelLIE]; rfl
  simp only [gradient, LinearIsometryEquiv.norm_map]
  rw [e, h.fderiv, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, relabelLIE_apply]

/-! ### The pair sum over unordered pairs -/

theorem sum_lt_eq_half_sum_ne (H : Fin N → Fin N → ℝ) (hH : ∀ i j, H i j = H j i) :
    (∑ i, ∑ j, if i < j then H i j else 0) =
      (1 / 2) * ∑ i, ∑ j, if i ≠ j then H i j else 0 := by
  have hsplit : (∑ i, ∑ j, if i ≠ j then H i j else 0) =
      (∑ i, ∑ j, if i < j then H i j else 0) + ∑ i, ∑ j, if j < i then H i j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have hswap : (∑ i, ∑ j, if j < i then H i j else 0) =
      ∑ i, ∑ j, if i < j then H i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hH]
  rw [hsplit, hswap]; ring

theorem sum_lt_perm (H : Fin N → Fin N → ℝ) (hH : ∀ i j, H i j = H j i)
    (σ : Equiv.Perm (Fin N)) :
    (∑ i, ∑ j, if i < j then H (σ i) (σ j) else 0) = ∑ i, ∑ j, if i < j then H i j else 0 := by
  rw [sum_lt_eq_half_sum_ne _ (fun i j => hH _ _), sum_lt_eq_half_sum_ne H hH]
  congr 1
  have : ∀ i, (∑ j, if i ≠ j then H (σ i) (σ j) else 0) =
      ∑ j, if σ i ≠ j then H (σ i) j else 0 := by
    intro i
    rw [← Equiv.sum_comp σ (fun j => if σ i ≠ j then H (σ i) j else 0)]
    simp [σ.injective.ne_iff]
  simp_rw [this]
  exact Equiv.sum_comp σ (fun i => ∑ j, if i ≠ j then H i j else 0)

theorem interactionWeight_relabel (s coupling : ℝ) (σ : Equiv.Perm (Fin N))
    (X : ParticleConfig d N) :
    InteractionWeight s coupling 0 (relabel σ X) = InteractionWeight s coupling 0 X := by
  have hcoll : relabel σ X ∈ CollisionSet d N ↔ X ∈ CollisionSet d N := by
    have key : ∀ Y : ParticleConfig d N, Y ∈ CollisionSet d N ↔
        ∃ i j : Fin N, i ≠ j ∧ ParticlePosition Y i = ParticlePosition Y j := by
      intro Y
      simp only [CollisionSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, j, h, he⟩; exact ⟨i, j, h.ne, he⟩
      · rintro ⟨i, j, h, he⟩
        rcases lt_or_gt_of_ne h with h' | h'
        · exact ⟨i, j, h', he⟩
        · exact ⟨j, i, h', he.symm⟩
    rw [key, key]
    simp only [particlePosition_relabel]
    constructor
    · rintro ⟨i, j, h, he⟩; exact ⟨σ i, σ j, σ.injective.ne h, he⟩
    · rintro ⟨i, j, h, he⟩
      exact ⟨σ.symm i, σ.symm j, σ.symm.injective.ne h, by simpa using he⟩
  have hpair : PairInteraction s coupling 0 (relabel σ X) = PairInteraction s coupling 0 X := by
    unfold PairInteraction
    congr 1
    simp only [particlePosition_relabel]
    refine sum_lt_perm (fun i j => RieszKernel s 0 (ParticlePosition X i - ParticlePosition X j))
      (fun i j => ?_) σ
    simp only [RieszKernel, if_true, norm_sub_rev]
  unfold InteractionWeight
  rw [hpair]
  split_ifs <;> simp_all

/-! ### Invariance of the law -/

theorem configurationReference_map_relabel (μ : Measure (OneParticle d)) [SigmaFinite μ]
    (σ : Equiv.Perm (Fin N)) :
    (ConfigurationReference d N μ).map (relabelLIE σ).toMeasurableEquiv =
      ConfigurationReference d N μ := by
  rw [TagEuclid.configurationReference_eq, Measure.map_map
    (relabelLIE σ).toMeasurableEquiv.measurable (TagEuclid.configEquiv d N).measurable]
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin N => μ) σ.symm
  have e : ((relabelLIE (d := d) σ).toMeasurableEquiv : ParticleConfig d N → ParticleConfig d N) ∘
      (TagEuclid.configEquiv d N) =
      (TagEuclid.configEquiv d N) ∘ (MeasurableEquiv.piCongrLeft (fun _ : Fin N => OneParticle d)
        σ.symm) := by
    funext Y
    simp only [Function.comp_apply, LinearIsometryEquiv.coe_toMeasurableEquiv, relabelLIE_apply]
    ext ⟨i, k⟩
    have := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin N => OneParticle d) σ.symm Y (σ i)
    simp only [Equiv.symm_apply_apply] at this
    simp [relabel, TagEuclid.configEquiv_apply, this]
  rw [e, ← Measure.map_map (TagEuclid.configEquiv d N).measurable
    (MeasurableEquiv.piCongrLeft _ σ.symm).measurable, hmp.map_eq]

theorem gibbsLaw_map_relabel (μ : Measure (OneParticle d)) [SigmaFinite μ] (s coupling : ℝ)
    (σ : Equiv.Perm (Fin N)) :
    (GibbsLaw (N := N) μ s coupling 0).map (relabelLIE σ).toMeasurableEquiv =
      GibbsLaw (N := N) μ s coupling 0 := by
  unfold GibbsLaw
  rw [map_withDensity_equiv, configurationReference_map_relabel]
  congr 1
  funext X
  simp only [Function.comp_apply, LinearIsometryEquiv.coe_symm_toMeasurableEquiv]
  rw [← interactionWeight_relabel s coupling σ ((relabelLIE σ).symm X), ← relabelLIE_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem measurePreserving_relabel_wholeLaw {s b β : ℝ} {V : OneParticle d → ℝ}
    [SigmaFinite (ReferenceLaw V (fun _ => 1))] (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (relabelLIE σ).toMeasurableEquiv (wholeLaw d N s b β V)
      (wholeLaw d N s b β V) :=
  ⟨(relabelLIE σ).toMeasurableEquiv.measurable, gibbsLaw_map_relabel _ _ _ σ⟩

theorem integral_relabel_wholeLaw {s b β : ℝ} {V : OneParticle d → ℝ}
    [SigmaFinite (ReferenceLaw V (fun _ => 1))] (σ : Equiv.Perm (Fin N))
    (h : ParticleConfig d N → ℝ) :
    ∫ X, h (relabel σ X) ∂wholeLaw d N s b β V = ∫ X, h X ∂wholeLaw d N s b β V := by
  have := (measurePreserving_relabel_wholeLaw (N := N) (s := s) (b := b) (β := β) (V := V) σ).integral_comp'
    (f := (relabelLIE σ).toMeasurableEquiv) h
  simpa [relabelLIE_apply] using this

theorem setIntegral_relabel_wholeLaw {s b β : ℝ} {V : OneParticle d → ℝ}
    [SigmaFinite (ReferenceLaw V (fun _ => 1))] (σ : Equiv.Perm (Fin N))
    {A : Set (ParticleConfig d N)} (hA : MeasurableSet A)
    (hAinv : ∀ X, relabel σ X ∈ A ↔ X ∈ A) (h : ParticleConfig d N → ℝ) :
    ∫ X in A, h (relabel σ X) ∂wholeLaw d N s b β V = ∫ X in A, h X ∂wholeLaw d N s b β V := by
  rw [← integral_indicator hA, ← integral_indicator hA]
  have e : A.indicator (fun X => h (relabel σ X)) = fun X => A.indicator h (relabel σ X) := by
    funext X
    by_cases hX : X ∈ A
    · rw [Set.indicator_of_mem hX, Set.indicator_of_mem ((hAinv X).2 hX)]
    · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem (fun h' => hX ((hAinv X).1 h'))]
  rw [e]
  exact integral_relabel_wholeLaw σ _

end RieszPoincare.Providers.WholeFTR
