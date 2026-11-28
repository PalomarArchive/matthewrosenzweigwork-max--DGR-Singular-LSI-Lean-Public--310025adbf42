import RieszPoincare.Providers.EuclidBulkCore.Basic
import RieszPoincare.Providers.EuclidBulkCore.Upstream.BulkCube.Main
import RieszPoincare.Providers.EuclidIBP.Density
import RieszPoincare.Providers.TagEuclid.Marginal

/-!
# Small `N` (E-13): `SmallNStmt` from the fixed-number cube lemma

Source L2511: "At the finitely many smaller `N`, the fixed-number rectangle estimate applies to
the entire bounded `Ω_N`, with bounded one-body ratio there."  For a fixed `N`, `P^Ω` has Lebesgue
density `∝ e^{-a ∑_{i<j} G(x_i - x_j)} ∏_i q(x_i)` on the closed box `[-R_N, R_N]^{dN}` (up to null
sets), the multiplier `∏_i q(x_i)` has ratio `≤ e^{NΔ}` on the box by the oscillation lemma
(`LocLipOscillationStmt`, lane E-14, a premise here) and `|∇ log q| ≤ C(1+|x|)`, and the coupling
`a b (2R_N)^{-s}` is bounded; `lem:periodic-bulk-cube` (`BulkCube.periodic_bulk_cube`, copied
byte-identically from the audited torus root) gives `Var_{P^Ω} f ≤ C (2R_N)² ℰ_{P^Ω}(f)`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidBulkCore

open RieszPoincare.Providers.EuclidBulk

variable {d N : ℕ}

/-! ### Null sets of Lebesgue measure on configurations -/

lemma volume_coord_eq_null (p : Fin N × Fin d) (c : ℝ) :
    volume {X : ParticleConfig d N | X p = c} = 0 := by
  set e : ParticleConfig d N := EuclideanSpace.single p 1
  have hker : {X : ParticleConfig d N | X p = 0} =
      ((LinearMap.ker (EuclideanSpace.proj p : ParticleConfig d N →L[ℝ] ℝ).toLinearMap :
        Submodule ℝ (ParticleConfig d N)) : Set (ParticleConfig d N)) := by
    ext X; simp
  have hne : LinearMap.ker (EuclideanSpace.proj p : ParticleConfig d N →L[ℝ] ℝ).toLinearMap ≠ ⊤ := by
    intro h
    have : e ∈ LinearMap.ker (EuclideanSpace.proj p : ParticleConfig d N →L[ℝ] ℝ).toLinearMap := by
      rw [h]; trivial
    simp [e] at this
  have h0 : volume {X : ParticleConfig d N | X p = 0} = 0 := by
    rw [hker]; exact Measure.addHaar_submodule volume _ hne
  have htr : {X : ParticleConfig d N | X p = c} = (fun X => X + (-c) • e) ⁻¹' {X | X p = 0} := by
    ext X; simp [e]; constructor <;> intro h <;> linarith
  rw [htr, measure_preimage_add_right]
  exact h0

lemma volume_collision_null (hd : 1 ≤ d) : volume (CollisionSet d N) = 0 := by
  have hsub : CollisionSet d N ⊆ ⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_ : i ≠ j),
      {X : ParticleConfig d N | X (i, ⟨0, hd⟩) = X (j, ⟨0, hd⟩)} := by
    rintro X ⟨i, j, hij, he⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨i, j, hij.ne, ?_⟩
    have := congrArg (fun x : OneParticle d => x ⟨0, hd⟩) he
    simpa [ParticlePosition] using this
  refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => ?_)
  set p : Fin N × Fin d := (i, ⟨0, hd⟩)
  set e : ParticleConfig d N := EuclideanSpace.single p 1
  set L : ParticleConfig d N →L[ℝ] ℝ :=
    EuclideanSpace.proj (i, ⟨0, hd⟩) - EuclideanSpace.proj (j, ⟨0, hd⟩)
  have hker : {X : ParticleConfig d N | X (i, ⟨0, hd⟩) = X (j, ⟨0, hd⟩)} =
      ((LinearMap.ker L.toLinearMap : Submodule ℝ (ParticleConfig d N)) :
        Set (ParticleConfig d N)) := by
    ext X; simp [L, sub_eq_zero]
  have hne : LinearMap.ker L.toLinearMap ≠ ⊤ := by
    intro h
    have : e ∈ LinearMap.ker L.toLinearMap := by rw [h]; trivial
    have hji : (j, (⟨0, hd⟩ : Fin d)) ≠ (i, ⟨0, hd⟩) := fun h' => hij (Prod.ext_iff.1 h').1.symm
    simp [L, e, p, hji] at this
  rw [hker]
  exact Measure.addHaar_submodule volume _ hne

/-! ### The Gibbs density of `P^Ω` against Lebesgue measure on the box -/

open RieszPoincare.Providers.BulkCube (boxConfig rieszInteraction particle) in
/-- The unnormalised Lebesgue density `e^{-A ∑_{i<j} |x_i - x_j|^{-s}} ∏_i q(x_i)`, `A = bβ/N`. -/
noncomputable def boxDensity (d N : ℕ) (s b β : ℝ) (q : OneParticle d → ℝ)
    (X : ParticleConfig d N) : ℝ :=
  Real.exp (-rieszInteraction (b * β / N) s X) * ∏ i, q (ParticlePosition X i)

open RieszPoincare.Providers.BulkCube (boxConfig) in
/-- The closed box `[-R_N, R_N]^{dN}`. -/
def cubeBox (d N : ℕ) : Set (ParticleConfig d N) :=
  boxConfig (n := N) (fun _ : Fin d => -(bulkRadius N : ℝ)) (fun _ => 2 * (bulkRadius N : ℝ))

/-- `Ω_N^N` as a set of configurations. -/
def cubeCfg (d N : ℕ) : Set (ParticleConfig d N) :=
  {X | ∀ i, ParticlePosition X i ∈ openCube d (bulkRadius N)}

lemma cubeCfg_eq_preimage : cubeCfg d N = ofCfg ⁻¹' cubePi d N := rfl

lemma measurableSet_cubeCfg : MeasurableSet (cubeCfg d N) := by
  rw [cubeCfg_eq_preimage]; exact measurable_ofCfg measurableSet_cubePi

lemma measurableSet_cubeBox : MeasurableSet (cubeBox d N) :=
  RieszPoincare.Providers.BulkCube.measurableSet_boxConfig' _ _

lemma cubeCfg_ae_eq_cubeBox : (cubeCfg d N : Set (ParticleConfig d N)) =ᵐ[volume] cubeBox d N := by
  set R : ℝ := ((bulkRadius N : ℕ) : ℝ)
  have hsub : cubeCfg d N ⊆ cubeBox d N := by
    intro X hX p
    have := hX p.1 p.2
    simp only [ParticlePosition, PiLp.toLp_apply] at this
    rw [abs_lt] at this
    exact ⟨this.1.le, by linarith [this.2]⟩
  have hdiff : cubeBox d N \ cubeCfg d N ⊆ ⋃ p : Fin N × Fin d,
      ({X : ParticleConfig d N | X p = -R} ∪ {X | X p = R}) := by
    rintro X ⟨hX, hX'⟩
    simp only [cubeCfg, Set.mem_ofPred_eq, not_forall] at hX'
    obtain ⟨i, hi⟩ := hX'
    simp only [openCube, Set.mem_ofPred_eq, not_forall] at hi
    obtain ⟨k, hik⟩ := hi
    have hb := hX (i, k)
    simp only [Set.mem_Icc] at hb
    simp only [ParticlePosition, PiLp.toLp_apply, abs_lt, not_and_or, not_lt] at hik
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨(i, k), ?_⟩
    rcases hik with h | h
    · left; linarith
    · right; linarith
  rw [ae_eq_set]
  refine ⟨by rw [Set.sdiff_eq_empty.2 hsub, measure_empty], measure_mono_null hdiff ?_⟩
  exact measure_iUnion_null fun p => measure_union_null (volume_coord_eq_null p _)
    (volume_coord_eq_null p _)

lemma isOpen_openCube (R : ℝ) : IsOpen (openCube d R) := by
  have : openCube d R = ⋂ k, (fun x : OneParticle d => x k) ⁻¹' Set.Ioo (-R) R := by
    ext x; simp [openCube, abs_lt]
  rw [this]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_Ioo.preimage ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))

lemma isOpen_cubeCfg : IsOpen (cubeCfg d N) := by
  have : cubeCfg d N = ⋂ i, (fun X : ParticleConfig d N => ParticlePosition X i) ⁻¹'
      openCube d (bulkRadius N) := by
    ext X; simp [cubeCfg]
  rw [this]
  exact isOpen_iInter_of_finite fun i => (isOpen_openCube _).preimage
    (by unfold ParticlePosition; fun_prop)

lemma volume_cubeBox_pos : 0 < volume (cubeBox (d := d) (N := N)) := by
  rw [← measure_congr cubeCfg_ae_eq_cubeBox]
  refine isOpen_cubeCfg.measure_pos volume ⟨0, fun i k => ?_⟩
  have : (0 : ℝ) < bulkRadius N := by unfold bulkRadius; positivity
  simpa [ParticlePosition] using this

lemma volume_cubeBox_lt_top : volume (cubeBox (d := d) (N := N)) < (⊤ : ℝ≥0∞) := by
  set R : ℝ := ((bulkRadius N : ℕ) : ℝ)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  refine lt_of_le_of_lt (measure_mono fun X hX => ?_)
    (measure_closedBall_lt_top (x := (0 : ParticleConfig d N))
      (r := (Fintype.card (Fin N × Fin d) : ℝ) * R))
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (RieszPoincare.Providers.BulkCube.norm_le_sum_abs X).trans ?_
  calc ∑ p : Fin N × Fin d, |X p| ≤ ∑ _p : Fin N × Fin d, R := Finset.sum_le_sum fun p _ => by
        have := hX p
        simp only [Set.mem_Icc] at this
        rw [abs_le]; constructor <;> linarith [this.1, this.2]
    _ = _ := by simp

lemma configHaar_eq_smul :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ (⊤ : ℝ≥0∞) ∧
      RieszPoincare.EuclidIBP.configHaar d N = c • (volume : Measure (ParticleConfig d N)) :=
  ⟨(Measure.addHaarScalarFactor (RieszPoincare.EuclidIBP.configHaar d N) volume : ℝ≥0∞),
    ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne',
    ENNReal.coe_ne_top, Measure.isAddLeftInvariant_eq_smul _ _⟩

/-- `P` against Lebesgue measure. -/
lemma bulkLaw_eq_volume {s b β : ℝ} {q : OneParticle d → ℝ} (hq0 : ∀ x, 0 ≤ q x)
    (hqc : Continuous q) (hq1 : ∫ x, q x = 1) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ (⊤ : ℝ≥0∞) ∧ bulkLaw d N s b β q =
      c • (volume : Measure (ParticleConfig d N)).withDensity (fun X =>
        ENNReal.ofReal (∏ i, q (ParticlePosition X i)) *
          ENNReal.ofReal ((GibbsPartition (N := N) (refLaw q) s (s * b * β) 0)⁻¹ *
            InteractionWeight s (s * b * β) 0 X)) := by
  obtain ⟨c, hc0, hct, hc⟩ := configHaar_eq_smul (d := d) (N := N)
  refine ⟨c, hc0, hct, ?_⟩
  set Z := GibbsPartition (N := N) (refLaw q) s (s * b * β) 0
  have hm1 : Measurable fun X : ParticleConfig d N =>
      ENNReal.ofReal (∏ i, q (ParticlePosition X i)) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      hqc.measurable.comp (TagEuclid.measurable_particlePosition i))
  have hm2 : Measurable fun X : ParticleConfig d N =>
      ENNReal.ofReal (Z⁻¹ * InteractionWeight s (s * b * β) 0 X) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (RieszPoincare.Providers.Norm.measurable_interactionWeight _ _))
  have hCR : ConfigurationReference d N (refLaw q) = (c • (volume : Measure (ParticleConfig d N))).withDensity
      fun X => ENNReal.ofReal (∏ i, q (ParticlePosition X i)) := by
    rw [refLaw, TagEuclid.referenceLaw_eq q hq1,
      RieszPoincare.EuclidIBP.configurationReference_withDensity q hqc hq0, hc]
  have hb : bulkLaw d N s b β q = (ConfigurationReference d N (refLaw q)).withDensity
      fun X => ENNReal.ofReal (Z⁻¹ * InteractionWeight s (s * b * β) 0 X) := rfl
  rw [hb, hCR, ← withDensity_mul _ hm1 hm2, withDensity_smul_measure]
  rfl

lemma pairInteraction_eq_riesz {s b β : ℝ} (hs : 0 < s) (X : ParticleConfig d N) :
    PairInteraction s (s * b * β) 0 X =
      RieszPoincare.Providers.BulkCube.rieszInteraction (b * β / N) s X := by
  unfold PairInteraction RieszPoincare.Providers.BulkCube.rieszInteraction RieszKernel
  simp only [if_true]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · have hs' : s ≠ 0 := hs.ne'
    have : RieszPoincare.Providers.BulkCube.particle X i = ParticlePosition X i := rfl
    have h2 : RieszPoincare.Providers.BulkCube.particle X j = ParticlePosition X j := rfl
    rw [this, h2]
    field_simp
  · simp

lemma interactionWeight_eq_exp {s b β : ℝ} (hs : 0 < s) {X : ParticleConfig d N}
    (hX : X ∉ CollisionSet d N) :
    InteractionWeight s (s * b * β) 0 X =
      Real.exp (-RieszPoincare.Providers.BulkCube.rieszInteraction (b * β / N) s X) := by
  unfold InteractionWeight
  split_ifs with h1 h2
  · have hbβ : b * β = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hs.ne'
        · rw [h', zero_mul]
      · rw [h, mul_zero]
    simp [RieszPoincare.Providers.BulkCube.rieszInteraction, hbβ]
  · exact absurd h2.2 hX
  · rw [pairInteraction_eq_riesz hs]

lemma boxDensity_pos {s b β : ℝ} {q : OneParticle d → ℝ} (hq0 : ∀ x, 0 < q x)
    (X : ParticleConfig d N) : 0 < boxDensity d N s b β q X :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ => hq0 _)

lemma boxDensity_le {s b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) {q : OneParticle d → ℝ}
    (hq0 : ∀ x, 0 < q x) {qh : ℝ} (hqh : ∀ x, q x ≤ qh) (X : ParticleConfig d N) :
    boxDensity d N s b β q X ≤ qh ^ N := by
  unfold boxDensity
  have h1 : Real.exp (-RieszPoincare.Providers.BulkCube.rieszInteraction (b * β / N) s X) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (RieszPoincare.Providers.BulkCube.rieszInteraction_nonneg
      (div_nonneg (mul_nonneg hb hβ) (Nat.cast_nonneg _)) s X))
  have h2 : ∏ i, q (ParticlePosition X i) ≤ qh ^ N := by
    calc ∏ i, q (ParticlePosition X i) ≤ ∏ _i : Fin N, qh :=
          Finset.prod_le_prod (fun _ _ => (hq0 _).le) fun _ _ => hqh _
      _ = qh ^ N := by simp
  calc _ ≤ 1 * ∏ i, q (ParticlePosition X i) :=
        mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun i _ => (hq0 _).le)
    _ ≤ qh ^ N := by rw [one_mul]; exact h2

lemma measurable_boxDensity {s b β : ℝ} {q : OneParticle d → ℝ} (hqm : Measurable q) :
    Measurable (boxDensity d N s b β q) :=
  (RieszPoincare.Providers.BulkCube.measurable_rieszInteraction _ _).neg.exp.mul
    (Finset.measurable_prod _ fun i _ => hqm.comp (TagEuclid.measurable_particlePosition i))

/-- **Expectations under `P^Ω` as box ratios**: `E_{P^Ω}[g] = ∫_{box} g ρ / ∫_{box} ρ`. -/
lemma cubeLaw_integral_eq (hd : 1 ≤ d) {s b β : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hβ : 0 ≤ β)
    {q : OneParticle d → ℝ} (hq0 : ∀ x, 0 < q x) (hqc : Continuous q) (hq1 : ∫ x, q x = 1)
    {qh : ℝ} (hqh : ∀ x, q x ≤ qh) (g : ParticleConfig d N → ℝ) :
    ∫ Y, g (cfgOf Y) ∂cubeLaw d N s b β q =
      (∫ X in cubeBox d N, g X * boxDensity d N s b β q X) /
        ∫ X in cubeBox d N, boxDensity d N s b β q X := by
  obtain ⟨c, hc0, hct, hP⟩ := bulkLaw_eq_volume (N := N) (s := s) (b := b) (β := β)
    (fun x => (hq0 x).le) hqc hq1
  set Z := GibbsPartition (N := N) (refLaw q) s (s * b * β) 0 with hZdef
  have hZ : 0 < Z := (RieszPoincare.Providers.Norm.gibbsLaw_density_isProbability (N := N)
    (by omega) hs (by positivity) q (fun x => (hq0 x).le) hq1).2.1
  have hPprob : IsProbabilityMeasure (bulkLaw d N s b β q) :=
    (RieszPoincare.Providers.Norm.gibbsLaw_density_isProbability (N := N)
      (by omega) hs (by positivity) q (fun x => (hq0 x).le) hq1).1
  have hfin : IsFiniteMeasure (volume.restrict (cubeBox (d := d) (N := N))) :=
    isFiniteMeasure_restrict.2 volume_cubeBox_lt_top.ne
  have hρm := measurable_boxDensity (d := d) (N := N) (s := s) (b := b) (β := β)
    hqc.measurable
  have hcoll : ∀ᵐ X ∂(volume : Measure (ParticleConfig d N)), X ∉ CollisionSet d N :=
    measure_eq_zero_iff_ae_notMem.1 (volume_collision_null hd)
  have hdm : Measurable fun X : ParticleConfig d N =>
      ENNReal.ofReal (∏ i, q (ParticlePosition X i)) *
        ENNReal.ofReal (Z⁻¹ * InteractionWeight s (s * b * β) 0 X) :=
    (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      hqc.measurable.comp (TagEuclid.measurable_particlePosition i))).mul
      (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (RieszPoincare.Providers.Norm.measurable_interactionWeight _ _)))
  -- set integrals against `P`
  have hA : ∀ h : ParticleConfig d N → ℝ, ∫ X in cubeCfg d N, h X ∂bulkLaw d N s b β q =
      c.toReal * Z⁻¹ * ∫ X in cubeBox d N, h X * boxDensity d N s b β q X := by
    intro h
    have hfun : ∫ X in cubeBox d N, (ENNReal.ofReal (∏ i, q (ParticlePosition X i)) *
        ENNReal.ofReal (Z⁻¹ * InteractionWeight s (s * b * β) 0 X)).toReal • h X =
        Z⁻¹ * ∫ X in cubeBox d N, h X * boxDensity d N s b β q X := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_cubeBox ?_
      filter_upwards [hcoll] with X hX _
      rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (Finset.prod_nonneg fun i _ => (hq0 _).le), ENNReal.toReal_ofReal
        (mul_nonneg (inv_nonneg.2 hZ.le) (TagEuclid.interactionWeight_nonneg _ _ _ _)),
        interactionWeight_eq_exp hs hX, boxDensity]
      ring
    rw [hP, Measure.restrict_smul, integral_smul_measure,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hdm
        (Filter.Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ENNReal.ofReal_lt_top) _ measurableSet_cubeCfg,
      setIntegral_congr_set cubeCfg_ae_eq_cubeBox, hfun, smul_eq_mul]
    ring
  -- the mean
  set E := ∫ Y, g (cfgOf Y) ∂cubeLaw d N s b β q
  have hPfin : IsFiniteMeasure (piLaw d N s b β q) := by rw [piLaw]; infer_instance
  have h1 := real_mul_integral_cond (piLaw d N s b β q) (cubePi d N) (fun Y => g (cfgOf Y))
  change (piLaw d N s b β q).real (cubePi d N) * E = _ at h1
  have hmapI : ∫ Y in cubePi d N, g (cfgOf Y) ∂piLaw d N s b β q =
      ∫ X in cubeCfg d N, g X ∂bulkLaw d N s b β q := by
    rw [piLaw_eq, setIntegral_map_equiv]; rfl
  have hmapR : (piLaw d N s b β q).real (cubePi d N) = (bulkLaw d N s b β q).real (cubeCfg d N) := by
    rw [piLaw_eq, measureReal_def, measureReal_def, MeasurableEquiv.map_apply]; rfl
  have hreal : (bulkLaw d N s b β q).real (cubeCfg d N) =
      c.toReal * Z⁻¹ * ∫ X in cubeBox d N, boxDensity d N s b β q X := by
    have := hA fun _ => 1
    simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul] at this
    exact this
  have hIpos : 0 < ∫ X in cubeBox d N, boxDensity d N s b β q X := by
    have hint : IntegrableOn (boxDensity d N s b β q) (cubeBox d N) volume :=
      Integrable.of_bound hρm.aestronglyMeasurable (qh ^ N) (Filter.Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_pos (boxDensity_pos hq0 X)]
        exact boxDensity_le hb hβ hq0 hqh X)
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun X =>
      (boxDensity_pos hq0 X).le) hint]
    have : Function.support (boxDensity d N s b β q) = Set.univ :=
      Set.eq_univ_of_forall fun X => (boxDensity_pos hq0 X).ne'
    rw [this, Set.univ_inter]
    exact volume_cubeBox_pos
  have hK : 0 < c.toReal * Z⁻¹ :=
    mul_pos (ENNReal.toReal_pos hc0 hct) (inv_pos.2 hZ)
  rw [hmapI, hmapR, hreal, hA] at h1
  rw [eq_div_iff hIpos.ne']
  have h1' : (c.toReal * Z⁻¹) * ((∫ X in cubeBox d N, boxDensity d N s b β q X) * E) =
      (c.toReal * Z⁻¹) * ∫ X in cubeBox d N, g X * boxDensity d N s b β q X := by
    rw [← h1]; ring
  have := mul_left_cancel₀ hK.ne' h1'
  linarith

/-! ### The small-`N` Poincaré inequality -/

lemma norm_le_sum_abs' (x : OneParticle d) : ‖x‖ ≤ ∑ k, |x k| := by
  have h1 : ‖x‖ ^ 2 ≤ (∑ k, |x k|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ k, ‖x.ofLp k‖ ^ 2 = ∑ k, |x k| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => abs_nonneg _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun k _ => abs_nonneg _)
    two_ne_zero).1 h1

lemma norm_le_of_coord {x : OneParticle d} {r : ℝ} (hx : ∀ k, |x k| ≤ r) : ‖x‖ ≤ d * r :=
  (norm_le_sum_abs' x).trans ((Finset.sum_le_sum fun k _ => hx k).trans (by simp))

lemma convex_openCube (R : ℝ) : Convex ℝ (openCube d R) := by
  intro x hx y hy a c ha hc hac k
  have h1 := hx k
  have h2 := hy k
  rw [abs_lt] at h1 h2
  show |(a • x + c • y) k| < R
  rw [abs_lt]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    have : c = 1 := by linarith
    subst this
    constructor <;> linarith
  · constructor <;> nlinarith

/-- **Small `N`** (L2511), from the oscillation lemma (lane E-14 premise). -/
theorem smallN_of_osc (hosc : LocLipOscillationStmt) : SmallNStmt := by
  intro d s b B u 𝒬 qh Cg CP m hset N hN
  obtain ⟨hd, hs, _hsd, hb, _hsu, _hud, _hm, hF⟩ := hset
  set R : ℝ := ((bulkRadius N : ℕ) : ℝ) with hRdef
  have hR0 : 0 < R := by rw [hRdef]; unfold bulkRadius; positivity
  set l : ℝ := 2 * R with hldef
  have hl : 0 < l := by positivity
  set Lg : ℝ := |Cg| * (1 + d * (R + 1)) with hLgdef
  have hLg : 0 ≤ Lg := by positivity
  set Δ : ℝ := Lg * (2 * (d * R)) with hΔdef
  set D : ℝ := max (Real.exp Δ ^ N) (b * max B 0 / N * l ^ (-s)) with hDdef
  obtain ⟨C, hC0, hC⟩ := RieszPoincare.Providers.BulkCube.periodic_bulk_cube hd hs N D
  refine ⟨C * l ^ 2, by positivity, fun β hβ hβB q hq F hFs hFc => ?_⟩
  obtain ⟨hq0, hq1, hqL⟩ := hF.1 q hq
  have hqh := hF.2.1 q hq
  have hqc : Continuous q := by
    have h : Continuous fun x => Real.exp (Real.log (q x)) := hqL.continuous.rexp
    have : (fun x => Real.exp (Real.log (q x))) = q := funext fun x => Real.exp_log (hq0 x)
    rwa [this] at h
  -- the one-body ratio on the closed cube
  have hratio : ∀ x y : OneParticle d, (∀ k, |x k| ≤ R) → (∀ k, |y k| ≤ R) →
      q x ≤ Real.exp Δ * q y := by
    intro x y hx hy
    have hS : ∀ z : OneParticle d, (∀ k, |z k| ≤ R) → z ∈ openCube d (R + 1) :=
      fun z hz k => (hz k).trans_lt (by linarith)
    have hae : ∀ᵐ z, z ∈ openCube d (R + 1) →
        ‖gradient (fun w => Real.log (q w)) z‖ ≤ Lg := by
      filter_upwards [hF.2.2.2.1 q hq] with z hz hzS
      have hn : ‖z‖ ≤ d * (R + 1) := norm_le_of_coord fun k => (hzS k).le
      calc _ ≤ Cg * (1 + ‖z‖) := hz
        _ ≤ |Cg| * (1 + ‖z‖) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ Lg := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h := hosc d (fun w => Real.log (q w)) hqL (openCube d (R + 1)) (isOpen_openCube _)
      (convex_openCube _) Lg hae x (hS x hx) y (hS y hy)
    have hxy : ‖x - y‖ ≤ 2 * (d * R) := by
      have := norm_sub_le x y
      linarith [norm_le_of_coord hx, norm_le_of_coord hy]
    have hlog : Real.log (q x) ≤ Δ + Real.log (q y) := by
      have h3 : Lg * ‖x - y‖ ≤ Δ := mul_le_mul_of_nonneg_left hxy hLg
      linarith [le_abs_self (Real.log (q x) - Real.log (q y))]
    calc q x = Real.exp (Real.log (q x)) := (Real.exp_log (hq0 x)).symm
      _ ≤ Real.exp (Δ + Real.log (q y)) := Real.exp_le_exp.2 hlog
      _ = Real.exp Δ * q y := by rw [Real.exp_add, Real.exp_log (hq0 y)]
  -- the cube lemma on `[-R, R]^{dN}`
  set A : ℝ := b * β / N with hAdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hb.le hβ) hNpos.le
  have hAD : A * l ^ (-s) ≤ D := by
    refine le_trans ?_ (le_max_right _ _)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hl _).le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hβB.trans (le_max_left _ _))
      hb.le) hNpos.le
  set mq : ParticleConfig d N → ℝ := fun X => ∏ i, q (ParticlePosition X i) with hmqdef
  have hmq_m : Measurable mq := Finset.measurable_prod _ fun i _ =>
    hqc.measurable.comp (TagEuclid.measurable_particlePosition i)
  have hbox : ∀ X ∈ cubeBox d N, ∀ i, ∀ k, |ParticlePosition X i k| ≤ R := by
    intro X hX i k
    have := hX (i, k)
    simp only [Set.mem_Icc] at this
    simp only [ParticlePosition, PiLp.toLp_apply]
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hmq_pos : ∀ X ∈ cubeBox d N, 0 < mq X := fun X _ => Finset.prod_pos fun i _ => hq0 _
  have hmq_rat : ∀ X ∈ cubeBox d N, ∀ Y ∈ cubeBox d N, mq X ≤ D * mq Y := by
    intro X hX Y hY
    calc mq X ≤ ∏ i, (Real.exp Δ * q (ParticlePosition Y i)) :=
          Finset.prod_le_prod (fun i _ => (hq0 _).le) fun i _ =>
            hratio _ _ (hbox X hX i) (hbox Y hY i)
      _ = Real.exp Δ ^ N * mq Y := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ D * mq Y := mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.prod_nonneg fun i _ => (hq0 _).le)
  have hcube := hC N le_rfl l hl (fun _ => -R) A hA hAD mq hmq_m hmq_pos hmq_rat F
    (hFs.of_le (by exact_mod_cast le_top))
  -- back to `P^Ω`
  have hd1 : 1 ≤ d := by omega
  have hE := cubeLaw_integral_eq (N := N) hd1 hs hb.le hβ hq0 hqc hq1 hqh F
  set Iρ := ∫ X in cubeBox d N, boxDensity d N s b β q X
  set mρ := (∫ X in cubeBox d N, F X * boxDensity d N s b β q X) / Iρ
  have hV : Var[F ∘ cfgOf; cubeLaw d N s b β q] =
      (∫ X in cubeBox d N, (F X - mρ) ^ 2 * boxDensity d N s b β q X) / Iρ := by
    rw [variance_eq_integral (hFs.continuous.comp continuous_cfgOf).measurable.aemeasurable]
    have h1 : ∫ Y, (F ∘ cfgOf) Y ∂cubeLaw d N s b β q = mρ := hE
    rw [h1]
    exact cubeLaw_integral_eq (N := N) hd1 hs hb.le hβ hq0 hqc hq1 hqh (fun X => (F X - mρ) ^ 2)
  have hEn : cubeEnergy d N s b β q F =
      (∫ X in cubeBox d N, ‖gradient F X‖ ^ 2 * boxDensity d N s b β q X) / Iρ :=
    cubeLaw_integral_eq (N := N) hd1 hs hb.le hβ hq0 hqc hq1 hqh
      (fun X => ‖EuclideanGradient F X‖ ^ 2)
  have hIρ : 0 ≤ Iρ := setIntegral_nonneg measurableSet_cubeBox fun X _ =>
    (boxDensity_pos hq0 X).le
  rw [hV, hEn, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hcube hIρ

end RieszPoincare.Providers.EuclidBulkCore
