import RieszPoincare.Providers.EuclidMobile.BlockAlg
import RieszPoincare.Providers.EuclidBulkCore.SmallN
import RieszPoincare.Providers.EuclidBulkCore.GibbsForm
import RieszPoincare.Providers.EuclidCondVar.CellBounds
import RieszPoincare.Providers.EuclidMobile.Tools

/-!
# Block disintegration of `P^Ω` (E-22)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart). Source L2494: "Conditional on `X_{S^c}` …
let `μ` be the full mobile conditional probability, retaining the probability of the restriction
as a prefactor."

* `lintegral_pi_blkIns`: `∫ H dσ^{⊗N} = ∫ ∫ H(X^{S←y}) dσ_S(y) dσ^{⊗N}(X)`, `σ_S` the law of
  `|S|` independent `σ`-particles in configuration coordinates;
* `lintegral_sigmaS`: `σ_S = κ' · 1_{Ω^S} ∏_a q(y_a) dy` (Lebesgue density);
* `setLIntegral_box`: on `Ω^S ∩ (supCube c ρ)^S` the integral equals the one over the closed
  box `∏ [max(c_k - ρ, -R), min(c_k + ρ, R)]` (null boundary).
-/

set_option autoImplicit false

open MeasureTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore
  RieszPoincare.Providers.TagEuclid

variable {d N : ℕ}

lemma particlePosition_cfgOf {n : ℕ} (Y : Fin n → OneParticle d) (a : Fin n) :
    ParticlePosition (cfgOf Y) a = Y a := congrFun (ofCfg_cfgOf Y) a

/-- **Block disintegration** of a product law. -/
lemma lintegral_pi_blkIns (σ : Measure (OneParticle d)) [IsProbabilityMeasure σ]
    (S : Finset (Fin N)) {H : (Fin N → OneParticle d) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ X, H X ∂(Measure.pi fun _ : Fin N => σ) =
      ∫⁻ X, ∫⁻ y, H (blkIns S X y) ∂((Measure.pi fun _ : Fin S.card => σ).map cfgOf)
        ∂(Measure.pi fun _ : Fin N => σ) := by
  letI instS : Fintype {k // k ∈ S} := Subtype.fintype (fun k => k ∈ S)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => σ) (fun k => k ∈ S)
  set φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => OneParticle d)
    (fun k => k ∈ S) with hφ
  set μS := Measure.pi fun _ : {k // k ∈ S} => σ with hμS
  set μC := Measure.pi fun _ : {k // ¬ k ∈ S} => σ with hμC
  set e := (blkEquiv S).toEquiv with he
  have hmpe := MeasurePreserving.symm _
    (measurePreserving_piCongrLeft (fun _ : {k // k ∈ S} => σ) e)
  have hfib : ∀ X, ∫⁻ y, H (blkIns S X y) ∂((Measure.pi fun _ : Fin S.card => σ).map cfgOf) =
      ∫⁻ Z, H (φ.symm (Z, (φ X).2)) ∂μS := by
    intro X
    have hm : Measurable fun y : ParticleConfig d S.card => H (blkIns S X y) :=
      hH.comp ((measurable_blkIns S).comp (measurable_const.prodMk measurable_id))
    have hm2 : Measurable fun Y : Fin S.card → OneParticle d => H (blkIns S X (cfgOf Y)) :=
      hm.comp continuous_cfgOf.measurable
    rw [lintegral_map hm continuous_cfgOf.measurable,
      ← hmpe.lintegral_comp (f := fun Y : Fin S.card → OneParticle d => H (blkIns S X (cfgOf Y))) hm2]
    refine lintegral_congr fun Z => ?_
    congr 1
    funext k
    by_cases hk : k ∈ S
    · rw [blkIns, dif_pos hk, particlePosition_cfgOf]
      show (Equiv.piCongrLeft (fun _ : {k // k ∈ S} => OneParticle d) e).symm Z
        ((blkEquiv S).symm ⟨k, hk⟩) = _
      rw [Equiv.piCongrLeft_symm_apply]
      simp [hφ, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hk, he]
    · rw [blkIns_of_notMem _ _ hk]
      simp [hφ, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hk]
  set G : ({k // ¬ k ∈ S} → OneParticle d) → ℝ≥0∞ := fun W => ∫⁻ Z, H (φ.symm (Z, W)) ∂μS
    with hG
  have hHφ : Measurable fun p => H (φ.symm p) := hH.comp φ.symm.measurable
  have hGm : Measurable G := hHφ.lintegral_prod_left'
  have hG2 : Measurable fun p : ({k // k ∈ S} → OneParticle d) × ({k // ¬ k ∈ S} → OneParticle d) =>
      G p.2 := hGm.comp measurable_snd
  calc ∫⁻ X, H X ∂(Measure.pi fun _ : Fin N => σ)
      = ∫⁻ p, H (φ.symm p) ∂(μS.prod μC) :=
        ((MeasurePreserving.symm φ hmp).lintegral_comp hH).symm
    _ = ∫⁻ W, G W ∂μC := lintegral_prod_symm _ hHφ.aemeasurable
    _ = ∫⁻ p, G p.2 ∂(μS.prod μC) := by
        rw [lintegral_prod (fun p => G p.2) hG2.aemeasurable]
        dsimp only
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ X, G (φ X).2 ∂(Measure.pi fun _ : Fin N => σ) :=
        (hmp.lintegral_comp (f := fun p => G p.2) hG2).symm
    _ = _ := lintegral_congr fun X => (hfib X).symm

/-- `Ω^n` in configuration coordinates. -/
def cfgBox (d n : ℕ) (R : ℝ) : Set (ParticleConfig d n) :=
  {y | ∀ a, ParticlePosition y a ∈ openCube d R}

lemma measurableSet_cfgBox (n : ℕ) (R : ℝ) : MeasurableSet (cfgBox d n R) := by
  have : cfgBox d n R = ⋂ a, (fun y : ParticleConfig d n => ParticlePosition y a) ⁻¹'
      openCube d R := by ext y; simp [cfgBox]
  rw [this]
  exact MeasurableSet.iInter fun a => measurable_particlePosition a (measurableSet_openCube _)

/-- **`σ_S` against Lebesgue measure**. -/
lemma lintegral_sigmaS {q : OneParticle d → ℝ} (hq0 : ∀ x, 0 < q x) (hqc : Continuous q)
    (hq1 : ∫ x, q x = 1) (hΩ : refLaw q (openCube d (bulkRadius N)) ≠ 0) (n : ℕ) :
    ∃ κ' : ℝ≥0∞, ∀ g : ParticleConfig d n → ℝ≥0∞, Measurable g →
      ∫⁻ y, g y ∂((Measure.pi fun _ : Fin n => bulkSigma d N q).map cfgOf) =
        κ' * ∫⁻ y in cfgBox d n (bulkRadius N),
          ENNReal.ofReal (∏ a, q (ParticlePosition y a)) * g y := by
  have := referenceLaw_isProbability q (fun x => (hq0 x).le) hq1
  set Ω := openCube d (bulkRadius N : ℝ)
  have hΩm : MeasurableSet Ω := measurableSet_openCube _
  set c₀ := (refLaw q Ω)⁻¹
  have hc₀ : c₀ ≠ (⊤ : ℝ≥0∞) := ENNReal.inv_ne_top.2 hΩ
  have hσ : bulkSigma d N q = c₀ • (refLaw q).restrict Ω := rfl
  have hpi : Measure.pi (fun _ : Fin n => bulkSigma d N q) =
      c₀ ^ n • (Measure.pi fun _ : Fin n => refLaw q).restrict (Set.univ.pi fun _ => Ω) := by
    rw [hσ, pi_smul_const _ c₀ hc₀, Measure.restrict_pi_pi]
  obtain ⟨cH, -, -, hcH⟩ := configHaar_eq_smul (d := d) (N := n)
  set ρq : ParticleConfig d n → ℝ≥0∞ := fun y => ENNReal.ofReal (∏ a, q (ParticlePosition y a))
  have hρm : Measurable ρq := ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun a _ =>
    hqc.measurable.comp (measurable_particlePosition a))
  have hCR : (Measure.pi fun _ : Fin n => refLaw q).map cfgOf =
      (cH • (volume : Measure (ParticleConfig d n))).withDensity ρq := by
    have h1 : (Measure.pi fun _ : Fin n => refLaw q).map cfgOf =
        ConfigurationReference d n (refLaw q) := rfl
    rw [h1, refLaw, referenceLaw_eq q hq1,
      RieszPoincare.EuclidIBP.configurationReference_withDensity q hqc (fun x => (hq0 x).le), hcH]
  have hpre : cfgOf ⁻¹' cfgBox d n (bulkRadius N) = Set.univ.pi fun _ : Fin n => Ω := by
    ext Y; simp [cfgBox, particlePosition_cfgOf, Ω]
  refine ⟨c₀ ^ n * cH, fun g hg => ?_⟩
  rw [hpi, Measure.map_smul, lintegral_smul_measure, ← hpre,
    ← Measure.restrict_map continuous_cfgOf.measurable (measurableSet_cfgBox n _), hCR,
    restrict_withDensity (measurableSet_cfgBox n _), lintegral_withDensity_eq_lintegral_mul _ hρm hg,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, mul_assoc]
  rfl

/-- The lower corner `max(c_k - ρ, -R)` of the clipped cube. -/
noncomputable def boxLo (c : OneParticle d) (ρ R : ℝ) : Fin d → ℝ := fun k => max (c k - ρ) (-R)

/-- The side `min(c_k + ρ, R) - max(c_k - ρ, -R)` of the clipped cube. -/
noncomputable def boxLen (c : OneParticle d) (ρ R : ℝ) : Fin d → ℝ :=
  fun k => min (c k + ρ) R - max (c k - ρ) (-R)

lemma mem_cfgBox_blk_iff {n : ℕ} (c : OneParticle d) (ρ R : ℝ) (y : ParticleConfig d n) :
    (y ∈ cfgBox d n R ∧ ∀ a, ParticlePosition y a ∈ supCube c ρ) ↔
      ∀ p : Fin n × Fin d, y p ∈ Set.Ioo (boxLo c ρ R p.2) (boxLo c ρ R p.2 + boxLen c ρ R p.2) := by
  simp only [cfgBox, openCube, supCube, Set.mem_ofPred_eq, Set.mem_Ioo, boxLo, boxLen,
    add_sub_cancel, max_lt_iff, lt_min_iff, ParticlePosition, PiLp.toLp_apply, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩ p
    have a1 := h1 p.1 p.2
    have a2 := h2 p.1 p.2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · intro h
    refine ⟨fun a k => ?_, fun a k => ?_⟩
    · have := h (a, k); exact ⟨by linarith [this.1.2], by linarith [this.2.2]⟩
    · have := h (a, k); exact ⟨by linarith [this.1.1], by linarith [this.2.1]⟩

/-- **Null boundary**: the integral over `Ω^n ∩ (supCube c ρ)^n` is the one over the closed box. -/
lemma setLIntegral_box {n : ℕ} (c : OneParticle d) (ρ R : ℝ) (g : ParticleConfig d n → ℝ≥0∞) :
    ∫⁻ y in cfgBox d n R, {y : ParticleConfig d n | ∀ a, ParticlePosition y a ∈ supCube c ρ}.indicator
        g y =
      ∫⁻ y in BulkCube.boxConfig (boxLo c ρ R) (boxLen c ρ R), g y := by
  have hBm : MeasurableSet {y : ParticleConfig d n | ∀ a, ParticlePosition y a ∈ supCube c ρ} := by
    have : {y : ParticleConfig d n | ∀ a, ParticlePosition y a ∈ supCube c ρ} =
        ⋂ a, (fun y : ParticleConfig d n => ParticlePosition y a) ⁻¹' supCube c ρ := by
      ext y; simp
    rw [this]
    exact MeasurableSet.iInter fun a => measurable_particlePosition a (measurableSet_supCube c ρ)
  rw [lintegral_indicator hBm, Measure.restrict_restrict hBm]
  refine setLIntegral_congr ?_
  set O := {y : ParticleConfig d n | ∀ a, ParticlePosition y a ∈ supCube c ρ} ∩ cfgBox d n R
  set Bx := BulkCube.boxConfig (n := n) (boxLo c ρ R) (boxLen c ρ R)
  have hO : ∀ y, y ∈ O ↔ ∀ p : Fin n × Fin d,
      y p ∈ Set.Ioo (boxLo c ρ R p.2) (boxLo c ρ R p.2 + boxLen c ρ R p.2) := fun y => by
    rw [← mem_cfgBox_blk_iff]; exact And.comm
  have hsub : O ⊆ Bx := fun y hy p => Set.Ioo_subset_Icc_self ((hO y).1 hy p)
  have hdiff : Bx \ O ⊆ ⋃ p : Fin n × Fin d, ({y : ParticleConfig d n | y p = boxLo c ρ R p.2} ∪
      {y | y p = boxLo c ρ R p.2 + boxLen c ρ R p.2}) := by
    rintro y ⟨hy, hy'⟩
    rw [hO, not_forall] at hy'
    obtain ⟨p, hp⟩ := hy'
    have hb := hy p
    simp only [Set.mem_Icc] at hb
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hp
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨p, ?_⟩
    rcases hp with h | h
    · left; linarith
    · right; linarith
  rw [ae_eq_set]
  refine ⟨by rw [Set.sdiff_eq_empty.2 hsub, measure_empty], measure_mono_null hdiff ?_⟩
  exact measure_iUnion_null fun p => measure_union_null (volume_coord_eq_null p _)
    (volume_coord_eq_null p _)

end RieszPoincare.Providers.EuclidMobile
