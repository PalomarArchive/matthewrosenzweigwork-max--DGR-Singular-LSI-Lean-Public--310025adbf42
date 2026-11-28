import RieszPoincare.Providers.EuclidBulkCore.Basic
import RieszPoincare.Providers.TagEuclid.Marginal

/-!
# Gibbs form of `P^Ω` (E-13)

`cubeLaw_eq_smul`: `P^Ω = P(· | Ω_N^N)` is a multiple of `σ^{⊗N}` with density the abstract gas
weight `gasW (rieszG s b) (β/N)` (`= e^{-a ∑_{i<j} G(x_i - x_j)}` off collisions, L2255 with
`σ = q dx / q(Ω_N)`).  The constant is left implicit; the consumers only use monotonicity.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RieszPoincare.Providers.EuclidBulkCore

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.TagEuclid

variable {d N : ℕ}

lemma map_withDensity_equiv' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (ν : Measure α) (G : β → ℝ≥0∞) (hG : Measurable G) :
    Measure.map e (ν.withDensity (fun y => G (e y))) = (Measure.map e ν).withDensity G := by
  ext A hA
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (e.measurable hA),
    withDensity_apply _ hA, setLIntegral_map hA hG e.measurable]

lemma ofCfg_configEquiv (Y : Fin N → OneParticle d) : ofCfg (configEquiv d N Y) = Y := by
  funext i; exact particlePosition_configEquiv Y i

/-- `P` on labelled positions is `Z^{-1} gasW · (q dx)^{⊗N}`. -/
lemma piLaw_eq_withDensity (hd : 1 ≤ d) {s b β : ℝ} (hs : 0 < s) (hb : 0 < b) (hβ : 0 ≤ β)
    {q : OneParticle d → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1) :
    piLaw d N s b β q = (Measure.pi fun _ : Fin N => refLaw q).withDensity fun Y =>
      ENNReal.ofReal (GibbsPartition (N := N) (refLaw q) s (s * b * β) 0)⁻¹ *
        gasW (rieszG s b) (β / N) Y := by
  have := referenceLaw_isProbability q hq0 hq1
  have := referenceLaw_nullSingleton hd q hq1
  set e := configEquiv d N
  set ρ : ParticleConfig d N → ℝ≥0∞ := fun X => ENNReal.ofReal
    ((GibbsPartition (N := N) (refLaw q) s (s * b * β) 0)⁻¹ *
      InteractionWeight s (s * b * β) 0 X) with hρ
  have hρm : Measurable ρ := ENNReal.measurable_ofReal.comp (measurable_const.mul
    (RieszPoincare.Providers.Norm.measurable_interactionWeight _ _))
  have hbulk : bulkLaw d N s b β q =
      Measure.map e ((Measure.pi fun _ : Fin N => refLaw q).withDensity fun Y => ρ (e Y)) := by
    rw [map_withDensity_equiv' e _ ρ hρm]
    rfl
  have hid : (ofCfg ∘ e : (Fin N → OneParticle d) → Fin N → OneParticle d) = id := by
    funext Y; exact ofCfg_configEquiv Y
  have hm : Measurable (ofCfg : ParticleConfig d N → Fin N → OneParticle d) :=
    measurable_pi_lambda _ fun i => measurable_particlePosition i
  rw [piLaw, hbulk, Measure.map_map hm e.measurable, hid, Measure.map_id]
  refine withDensity_congr_ae ?_
  filter_upwards [interactionWeight_ae (N := N) hs hb hβ (refLaw q)] with Y hY
  rw [hρ]
  dsimp only
  rw [ENNReal.ofReal_mul (inv_nonneg.2 (GibbsPartition_nonneg' hq0)), hY]
where
  GibbsPartition_nonneg' {q : OneParticle d → ℝ} (_hq0 : ∀ x, 0 ≤ q x) {s c : ℝ} :
      0 ≤ GibbsPartition (N := N) (refLaw q) s c 0 :=
    integral_nonneg fun X => interactionWeight_nonneg _ _ _ X

lemma measurable_cfgOf_local : Measurable (cfgOf : (Fin N → OneParticle d) → ParticleConfig d N) :=
  (by unfold cfgOf; fun_prop : Continuous _).measurable

/-- `(c • σ)^{⊗N} = c^N • σ^{⊗N}`. -/
lemma pi_smul_const {α : Type*} [MeasurableSpace α] (σ : Measure α) [IsFiniteMeasure σ] (c : ℝ≥0∞)
    (hc : c ≠ ∞) : Measure.pi (fun _ : Fin N => c • σ) = c ^ N • Measure.pi fun _ : Fin N => σ := by
  have : IsFiniteMeasure (c • σ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hc) (measure_lt_top σ _)⟩
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

lemma measurable_gasW' (s b θ : ℝ) :
    Measurable (gasW (rieszG (d := d) s b) θ : (Fin N → OneParticle d) → ℝ≥0∞) :=
  measurable_gasW _ (measurable_rieszG s b) θ N

/-- **Gibbs form of `P^Ω`**: `P^Ω = κ • (σ^{⊗N}).withDensity (gasW G (β/N))` for some `κ`. -/
theorem cubeLaw_eq_smul (hd : 1 ≤ d) {s b β : ℝ} (hs : 0 < s) (hb : 0 < b) (hβ : 0 ≤ β)
    {q : OneParticle d → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1)
    (hΩ : refLaw q (openCube d (bulkRadius N)) ≠ 0) :
    ∃ κ : ℝ≥0∞, cubeLaw d N s b β q =
      κ • (Measure.pi fun _ : Fin N => bulkSigma d N q).withDensity (gasW (rieszG s b) (β / N)) := by
  have := referenceLaw_isProbability q hq0 hq1
  set Ω := openCube d (bulkRadius N)
  set c := refLaw q Ω
  have hc : c ≠ ∞ := measure_ne_top _ _
  have hrestr : (refLaw q).restrict Ω = c • bulkSigma d N q := by
    rw [bulkSigma, ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hΩ hc, one_smul]
  have hcube : cubePi d N = Set.univ.pi fun _ : Fin N => Ω := by
    ext Y; simp [cubePi, Ω]
  have hσ : IsFiniteMeasure (bulkSigma d N q) := by unfold bulkSigma; infer_instance
  set Z := GibbsPartition (N := N) (refLaw q) s (s * b * β) 0
  have hP : (piLaw d N s b β q).restrict (cubePi d N) = (c ^ N * ENNReal.ofReal Z⁻¹) •
      (Measure.pi fun _ : Fin N => bulkSigma d N q).withDensity (gasW (rieszG s b) (β / N)) := by
    have hcm : MeasurableSet (cubePi d N) := by
      rw [hcube]; exact MeasurableSet.univ_pi (fun _ => measurableSet_openCube _)
    rw [piLaw_eq_withDensity hd hs hb hβ hq0 hq1, restrict_withDensity hcm, hcube, Measure.restrict_pi_pi, hrestr,
      pi_smul_const _ c hc, withDensity_smul_measure]
    have hfun : (fun Y => ENNReal.ofReal Z⁻¹ * gasW (rieszG s b) (β / N) Y) =
        ENNReal.ofReal Z⁻¹ • gasW (rieszG (d := d) s b) (β / N) (n := N) := rfl
    rw [hfun, withDensity_smul _ (measurable_gasW' s b _), smul_smul]
  refine ⟨(piLaw d N s b β q (cubePi d N))⁻¹ * (c ^ N * ENNReal.ofReal Z⁻¹), ?_⟩
  rw [cubeLaw, ProbabilityTheory.cond, hP, smul_smul]

end RieszPoincare.Providers.EuclidBulkCore
