import RieszPoincare.Providers.WholeMain.Interfaces
import RieszPoincare.Providers.EuclidIBP.GibbsDensity

set_option autoImplicit false

/-!
# Translation invariance of the labeled inequality (bridge `WholeLawTranslationStmt`)


Translating the well by `x₀` (`V' = V(· + x₀)`) pushes the whole-space Gibbs law forward under
`X ↦ X − (x₀,…,x₀)`; hence variance and energy of the translated test are unchanged.

Route: the configuration reference of `q(x) dx` is `configHaar` with density `∏ q(xᵢ)`
(`configurationReference_withDensity`); Haar measure is translation invariant and the
interaction weight depends only on differences.
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WholeMain

open RieszPoincare.EuclidIBP (configHaar refDensity referenceLaw_eq
  configurationReference_withDensity)

variable {d : ℕ}

@[simp] theorem subRight_apply' {N : ℕ} (c X : ParticleConfig d N) :
    MeasurableEquiv.subRight c X = X - c := rfl

@[simp] theorem subRight_symm_apply' {N : ℕ} (c X : ParticleConfig d N) :
    (MeasurableEquiv.subRight c).symm X = X + c := rfl

/-- Pushing a density measure forward under a measurable equivalence. -/
theorem map_withDensity_equiv {α : Type*} [MeasurableSpace α] (ν : Measure α) (e : α ≃ᵐ α)
    (f : α → ℝ≥0∞) :
    (ν.withDensity f).map e = (ν.map e).withDensity (f ∘ e.symm) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS, e.restrict_map, lintegral_map_equiv]
  congr 1
  funext x
  simp

theorem particlePosition_add_shift {N : ℕ} (Y : ParticleConfig d N) (x₀ : OneParticle d)
    (i : Fin N) : ParticlePosition (Y + shiftConfig N x₀) i = ParticlePosition Y i + x₀ := by
  ext k
  simp [ParticlePosition, shiftConfig]

theorem interactionWeight_add_shift {N : ℕ} (s coupling : ℝ) (Y : ParticleConfig d N)
    (x₀ : OneParticle d) :
    InteractionWeight s coupling 0 (Y + shiftConfig N x₀) = InteractionWeight s coupling 0 Y := by
  have hcoll : (Y + shiftConfig N x₀ ∈ CollisionSet d N) ↔ Y ∈ CollisionSet d N := by
    simp only [CollisionSet, Set.mem_ofPred_eq, particlePosition_add_shift, add_left_inj]
  have hpair : PairInteraction s coupling 0 (Y + shiftConfig N x₀) =
      PairInteraction s coupling 0 Y := by
    simp only [PairInteraction, particlePosition_add_shift, add_sub_add_right_eq_sub]
  unfold InteractionWeight
  rw [hpair]
  split_ifs <;> simp_all

theorem refDensity_shift (V : OneParticle d → ℝ) (x₀ y : OneParticle d) :
    refDensity (fun y => V (y + x₀)) y = refDensity V (y + x₀) := by
  unfold refDensity ReferencePartition
  have h := integral_add_right_eq_self (μ := (volume : Measure (OneParticle d)))
    (fun y => (1 : ℝ) * Real.exp (-V y)) x₀
  rw [h]

/-- The configuration reference of the translated well is the translate. -/
theorem configurationReference_shift {N : ℕ} (V : OneParticle d → ℝ) (hV : Continuous V)
    (x₀ : OneParticle d) :
    ConfigurationReference d N (ReferenceLaw (fun y => V (y + x₀)) (fun _ => 1)) =
      (ConfigurationReference d N (ReferenceLaw V (fun _ => 1))).map
        (MeasurableEquiv.subRight (shiftConfig N x₀)) := by
  have hq : Continuous (refDensity V) := by unfold refDensity; fun_prop
  have hq' : Continuous (refDensity (fun y => V (y + x₀))) := by unfold refDensity; fun_prop
  rw [referenceLaw_eq, referenceLaw_eq,
    configurationReference_withDensity _ hq (RieszPoincare.EuclidIBP.refDensity_nonneg V),
    configurationReference_withDensity _ hq'
      (RieszPoincare.EuclidIBP.refDensity_nonneg _),
    map_withDensity_equiv]
  have hH : (configHaar d N).map (MeasurableEquiv.subRight (shiftConfig N x₀)) = configHaar d N := by
    have : ⇑(MeasurableEquiv.subRight (shiftConfig N x₀)) =
        fun X : ParticleConfig d N => X + (-shiftConfig N x₀) := by
      funext X; simp [sub_eq_add_neg]
    rw [this]
    exact map_add_right_eq_self _ _
  rw [hH]
  congr 1
  funext Y
  simp only [Function.comp_apply, refDensity_shift, subRight_symm_apply',
    particlePosition_add_shift]

/-- **Translation of the whole-space Gibbs law.** -/
theorem wholeLaw_shift {N : ℕ} (s b β : ℝ) (V : OneParticle d → ℝ) (hV : Continuous V)
    (x₀ : OneParticle d) :
    wholeLaw d N s b β (fun y => V (y + x₀)) =
      (wholeLaw d N s b β V).map (MeasurableEquiv.subRight (shiftConfig N x₀)) := by
  set e := MeasurableEquiv.subRight (shiftConfig N x₀) with he
  have hW : ∀ X, InteractionWeight (N := N) (d := d) s (s * b * β) 0 (e X) =
      InteractionWeight s (s * b * β) 0 X := by
    intro X
    have := interactionWeight_add_shift (N := N) s (s * b * β) (e X) x₀
    rw [← this]
    congr 1
    simp [he]
  have hZ : GibbsPartition (N := N) (ReferenceLaw (fun y => V (y + x₀)) (fun _ => 1)) s
      (s * b * β) 0 = GibbsPartition (N := N) (ReferenceLaw V (fun _ => 1)) s (s * b * β) 0 := by
    unfold GibbsPartition
    rw [configurationReference_shift V hV x₀, integral_map_equiv]
    exact congrArg _ (funext hW)
  simp only [wholeLaw, GibbsLaw]
  rw [configurationReference_shift V hV x₀, hZ, map_withDensity_equiv]
  congr 1
  funext Y
  simp only [Function.comp_apply]
  rw [← hW (e.symm Y), MeasurableEquiv.apply_symm_apply]

/-- **Bridge `WholeLawTranslationStmt`** (proved). -/
theorem wholeLawTranslation : WholeLawTranslationStmt := by
  intro d N s b β V x₀ f hV _hf _hfc
  set e := MeasurableEquiv.subRight (shiftConfig N x₀) with he
  have hfe : (fun Y => f (Y + shiftConfig N x₀)) ∘ e = f := by
    funext X; simp [he]
  have hgrad : ∀ X, gradient (fun Y => f (Y + shiftConfig N x₀)) (e X) = gradient f X := by
    intro X
    simp only [gradient, fderiv_comp_add_right]
    congr 2
    simp [he]
  rw [wholeLaw_shift s b β V hV x₀]
  constructor
  · unfold LawVariance
    rw [variance_map_equiv, hfe]
  · unfold PhysicalEnergy EuclideanGradient
    rw [integral_map_equiv]
    exact congrArg _ (funext fun X => by rw [hgrad])

end RieszPoincare.Providers.WholeMain
