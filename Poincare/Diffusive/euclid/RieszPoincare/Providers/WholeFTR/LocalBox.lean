import RieszPoincare.Providers.WholeFTR.CubeUniform
import RieszPoincare.Providers.EuclidBulkCore.SmallN

set_option autoImplicit false

/-!
# Fixed-number Poincaré inequality on `D_R = (-R,R)^{dN}` (source L2514–L2515)

"Apply the fixed-number lemma to all `N` labels on `D_R = (-R,R)^{dN}`": for fixed `N` and `R`,
`lem:periodic-bulk-cube` (`BulkCube.periodic_bulk_cube`, audited, already in this root) on the
box `[-R,R]^{dN}` with coupling `A = bβ/N`, `A(2R)^{-s} ≤ bB(2R)^{-s}/N`, and multiplier
`∏ᵢ q(xᵢ)`, whose ratio on the box is at most `e^{NΔ}` with
`Δ = A₁ + G R√d + Λ dR²/2` (`eq:wellbounds`, `V(0) = 0`), gives the centred inequality on `D_R`
uniformly in `β ∈ [0,B]` and the centred class.  The Lebesgue form of `P` on the box follows
`EuclidBulkCore.SmallN` (`bulkLaw_eq_volume`, `boxDensity`), with `Ω_N` replaced by `(-R,R)^d`.
-/

open MeasureTheory Filter Topology Metric Set ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.WholeFTR

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain
open RieszPoincare.Providers.EuclidBulkCore (boxDensity bulkLaw_eq_volume volume_coord_eq_null
  volume_collision_null interactionWeight_eq_exp boxDensity_pos measurable_boxDensity)
open RieszPoincare.EuclidMacro (refDensity wellA1 neg_wellA1_le le_quadratic)

variable {d N : ℕ}

/-- `D_R`: all particles in `(-R,R)^d`. -/
def cfgR (d N : ℕ) (R : ℝ) : Set (ParticleConfig d N) :=
  {X | ∀ i, ParticlePosition X i ∈ openCube d R}

/-- The closed box `[-R,R]^{dN}`. -/
def boxR (d N : ℕ) (R : ℝ) : Set (ParticleConfig d N) :=
  BulkCube.boxConfig (n := N) (fun _ : Fin d => -R) (fun _ => 2 * R)

theorem measurableSet_cfgR (R : ℝ) : MeasurableSet (cfgR d N R) := by
  have : cfgR d N R = ⋂ i, (fun X : ParticleConfig d N => ParticlePosition X i) ⁻¹'
      openCube d R := by ext X; simp [cfgR]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    TagEuclid.measurable_particlePosition i (measurableSet_openCube R)

theorem measurableSet_boxR (R : ℝ) : MeasurableSet (boxR d N R) :=
  BulkCube.measurableSet_boxConfig' _ _

theorem cfgR_ae_eq_boxR (R : ℝ) : (cfgR d N R : Set (ParticleConfig d N)) =ᵐ[volume] boxR d N R := by
  have hsub : cfgR d N R ⊆ boxR d N R := by
    intro X hX p
    have := hX p.1 p.2
    simp only [ParticlePosition, PiLp.toLp_apply] at this
    rw [abs_lt] at this
    exact ⟨this.1.le, by linarith [this.2]⟩
  have hdiff : boxR d N R \ cfgR d N R ⊆ ⋃ p : Fin N × Fin d,
      ({X : ParticleConfig d N | X p = -R} ∪ {X | X p = R}) := by
    rintro X ⟨hX, hX'⟩
    simp only [cfgR, Set.mem_ofPred_eq, not_forall] at hX'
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

theorem mem_boxR_coord {R : ℝ} {X : ParticleConfig d N} (hX : X ∈ boxR d N R) (i : Fin N) :
    ParticlePosition X i ∈ closedCube d R := by
  intro k
  have := hX (i, k)
  simp only [Set.mem_Icc] at this
  simp only [ParticlePosition, PiLp.toLp_apply]
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

theorem volume_boxR_lt_top {R : ℝ} (hR : 0 ≤ R) : volume (boxR d N R) < ⊤ := by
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

/-- Set integrals of `P = bulkLaw` over `D_R` are box integrals against `boxDensity`. -/
theorem setIntegral_cfgR_eq (hd : 1 ≤ d) {s b β : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hβ : 0 ≤ β)
    {q : OneParticle d → ℝ} (hq0 : ∀ x, 0 < q x) (hqc : Continuous q) (hq1 : ∫ x, q x = 1)
    (R : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ h : ParticleConfig d N → ℝ,
      ∫ X in cfgR d N R, h X ∂bulkLaw d N s b β q =
        κ * ∫ X in boxR d N R, h X * boxDensity d N s b β q X := by
  obtain ⟨c, hc0, hct, hP⟩ := bulkLaw_eq_volume (N := N) (s := s) (b := b) (β := β)
    (fun x => (hq0 x).le) hqc hq1
  set Z := GibbsPartition (N := N) (refLaw q) s (s * b * β) 0 with hZdef
  have hZ : 0 < Z := (RieszPoincare.Providers.Norm.gibbsLaw_density_isProbability (N := N)
    (by omega) hs (by positivity) q (fun x => (hq0 x).le) hq1).2.1
  have hcoll : ∀ᵐ X ∂(volume : Measure (ParticleConfig d N)), X ∉ CollisionSet d N :=
    measure_eq_zero_iff_ae_notMem.1 (volume_collision_null hd)
  have hdm : Measurable fun X : ParticleConfig d N =>
      ENNReal.ofReal (∏ i, q (ParticlePosition X i)) *
        ENNReal.ofReal (Z⁻¹ * InteractionWeight s (s * b * β) 0 X) :=
    (ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      hqc.measurable.comp (TagEuclid.measurable_particlePosition i))).mul
      (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (RieszPoincare.Providers.Norm.measurable_interactionWeight _ _)))
  refine ⟨c.toReal * Z⁻¹, mul_pos (ENNReal.toReal_pos hc0 hct) (inv_pos.2 hZ), fun h => ?_⟩
  have hfun : ∫ X in boxR d N R, (ENNReal.ofReal (∏ i, q (ParticlePosition X i)) *
      ENNReal.ofReal (Z⁻¹ * InteractionWeight s (s * b * β) 0 X)).toReal • h X =
      Z⁻¹ * ∫ X in boxR d N R, h X * boxDensity d N s b β q X := by
    rw [← integral_const_mul]
    refine setIntegral_congr_ae (measurableSet_boxR R) ?_
    filter_upwards [hcoll] with X hX _
    rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (Finset.prod_nonneg fun i _ => (hq0 _).le), ENNReal.toReal_ofReal
      (mul_nonneg (inv_nonneg.2 hZ.le) (TagEuclid.interactionWeight_nonneg _ _ _ _)),
      interactionWeight_eq_exp hs hX, boxDensity]
    ring
  rw [hP, Measure.restrict_smul, integral_smul_measure,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hdm
      (Filter.Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top) _ (measurableSet_cfgR R),
    setIntegral_congr_set (cfgR_ae_eq_boxR R), hfun, smul_eq_mul]
  ring

/-- One-body ratio of `q_V` on the closed cube `[-R,R]^d`. -/
theorem refDensity_ratio {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    {V : OneParticle d → ℝ} (hV : SmoothWellClass d lam Lam C₀ V) (h0 : V 0 = 0) {R : ℝ}
    (hR : 0 ≤ R) {x y : OneParticle d} (hx : x ∈ closedCube d R) (hy : y ∈ closedCube d R) :
    refDensity V x ≤ Real.exp (wellA1 lam Lam C₀ +
      (Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * (R * Real.sqrt d) +
        Lam / 2 * (R * Real.sqrt d) ^ 2)) * refDensity V y := by
  obtain ⟨hV1, hV2, hV3⟩ := hV
  have hxl := neg_wellA1_le hV1 hlam hLam.le hC₀ hV2 hV3 h0 x
  have hyu := le_quadratic hV1 hlam hLam hC₀ hV2 hV3 h0 y
  have hyn : ‖y‖ ≤ R * Real.sqrt d := by
    have := closedCube_subset_closedBall hR hy
    rwa [mem_closedBall, dist_zero_right] at this
  have hG : 0 ≤ Real.sqrt (2 * Lam * wellA1 lam Lam C₀) := Real.sqrt_nonneg _
  have hy2 : ‖y‖ ^ 2 ≤ (R * Real.sqrt d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyn 2
  have hVy : V y ≤ Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * (R * Real.sqrt d) +
      Lam / 2 * (R * Real.sqrt d) ^ 2 := by nlinarith
  unfold refDensity
  have hZ0 : 0 ≤ (∫ z, Real.exp (-V z))⁻¹ := inv_nonneg.2 (integral_nonneg fun _ => (Real.exp_pos _).le)
  calc (∫ z, Real.exp (-V z))⁻¹ * Real.exp (-V x)
      ≤ (∫ z, Real.exp (-V z))⁻¹ * (Real.exp (wellA1 lam Lam C₀ +
          (Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * (R * Real.sqrt d) +
            Lam / 2 * (R * Real.sqrt d) ^ 2)) * Real.exp (-V y)) := by
        refine mul_le_mul_of_nonneg_left ?_ hZ0
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    _ = _ := by ring

/-- **Fixed-number Poincaré on `D_R`**, uniform in `β ∈ [0,B]` and the centred class. -/
theorem local_box_poincare (hd : 2 ≤ d) {s b B lam Lam C₀ : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀) (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V → V 0 = 0 →
    ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ X in cfgR d N R, (f X - (∫ Y in cfgR d N R, f Y ∂wholeLaw d N s b β V) /
          (wholeLaw d N s b β V).real (cfgR d N R)) ^ 2 ∂wholeLaw d N s b β V ≤
        C * PhysicalEnergy (wholeLaw d N s b β V) f := by
  have hd1 : 1 ≤ d := by omega
  set l : ℝ := 2 * R with hldef
  have hl : 0 < l := by positivity
  set Δ : ℝ := wellA1 lam Lam C₀ + (Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * (R * Real.sqrt d) +
      Lam / 2 * (R * Real.sqrt d) ^ 2) with hΔ
  set D : ℝ := max (Real.exp Δ ^ N) (b * max B 0 / N * l ^ (-s)) with hDdef
  obtain ⟨C, hC0, hC⟩ := RieszPoincare.Providers.BulkCube.periodic_bulk_cube hd hs N D
  obtain ⟨qh, Cg, m, hm, hF1, -, -, -, -⟩ := referenceDensityBounds d lam Lam C₀ hd hlam hLam hC₀
  refine ⟨C * l ^ 2, by positivity, fun β hβ hβB V hV h0 f hf hfc => ?_⟩
  set q := refDensity V with hqdef
  have hqmem : q ∈ wellFamily d lam Lam C₀ := ⟨V, hV, h0, rfl⟩
  obtain ⟨hq0, hq1, hqL⟩ := hF1 q hqmem
  have hqc : Continuous q := by
    simp only [hqdef, refDensity]; exact continuous_const.mul hV.1.continuous.neg.rexp
  have hP : wholeLaw d N s b β V = bulkLaw d N s b β q := (bulkLaw_refDensity N s b β V).symm
  rw [hP]
  obtain ⟨κ, hκ, hA⟩ := setIntegral_cfgR_eq (N := N) hd1 hs hb.le hβ hq0 hqc hq1 R
  set ρ := boxDensity d N s b β q
  have hρ0 : ∀ X, 0 < ρ X := boxDensity_pos hq0
  -- box data for the cube lemma
  set A : ℝ := b * β / N with hAdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hA0 : 0 ≤ A := div_nonneg (mul_nonneg hb.le hβ) hNpos.le
  have hAD : A * l ^ (-s) ≤ D := by
    refine le_trans ?_ (le_max_right _ _)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hl _).le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hβB.trans (le_max_left _ _))
      hb.le) hNpos.le
  set mq : ParticleConfig d N → ℝ := fun X => ∏ i, q (ParticlePosition X i) with hmqdef
  have hmq_m : Measurable mq := Finset.measurable_prod _ fun i _ =>
    hqc.measurable.comp (TagEuclid.measurable_particlePosition i)
  have hmq_pos : ∀ X ∈ boxR d N R, 0 < mq X := fun X _ => Finset.prod_pos fun i _ => hq0 _
  have hmq_rat : ∀ X ∈ boxR d N R, ∀ Y ∈ boxR d N R, mq X ≤ D * mq Y := by
    intro X hX Y hY
    calc mq X ≤ ∏ i, (Real.exp Δ * q (ParticlePosition Y i)) :=
          Finset.prod_le_prod (fun i _ => (hq0 _).le) fun i _ =>
            refDensity_ratio hlam hLam hC₀ hV h0 hR.le (mem_boxR_coord hX i) (mem_boxR_coord hY i)
      _ = Real.exp Δ ^ N * mq Y := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ D * mq Y := mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.prod_nonneg fun i _ => (hq0 _).le)
  have hcube := hC N le_rfl l hl (fun _ => -R) A hA0 hAD mq hmq_m hmq_pos hmq_rat f
    (hf.of_le (by simp))
  change ∫ X in boxR d N R, (f X - (∫ Y in boxR d N R, f Y * ρ Y) / ∫ Y in boxR d N R, ρ Y) ^ 2 *
      ρ X ≤ C * l ^ 2 * ∫ X in boxR d N R, ‖gradient f X‖ ^ 2 * ρ X at hcube
  -- the mean
  set mρ := (∫ Y in boxR d N R, f Y * ρ Y) / ∫ Y in boxR d N R, ρ Y
  have hreal : (bulkLaw d N s b β q).real (cfgR d N R) = κ * ∫ X in boxR d N R, ρ X := by
    have := hA fun _ => 1
    simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul] at this
    exact this
  have hmean : (∫ Y in cfgR d N R, f Y ∂bulkLaw d N s b β q) /
      (bulkLaw d N s b β q).real (cfgR d N R) = mρ := by
    rw [hA f, hreal, mul_div_mul_left _ _ hκ.ne']
  rw [hmean, hA (fun X => (f X - mρ) ^ 2)]
  have hgrad : ∫ X in cfgR d N R, ‖gradient f X‖ ^ 2 ∂bulkLaw d N s b β q ≤
      PhysicalEnergy (bulkLaw d N s b β q) f := by
    have : IsProbabilityMeasure (bulkLaw d N s b β q) :=
      (RieszPoincare.Providers.Norm.gibbsLaw_density_isProbability (N := N)
        (by omega) hs (by positivity) q (fun x => (hq0 x).le) hq1).1
    have hgc : HasCompactSupport (gradient f) :=
      (hfc.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ _).symm) (by simp)
    obtain ⟨Cf, hCf⟩ := (continuous_gradient_of_contDiff hf).bounded_above_of_compact_support hgc
    refine setIntegral_le_integral ?_ (ae_of_all _ fun X => sq_nonneg _)
    refine Integrable.of_bound ((continuous_gradient_of_contDiff hf).norm.pow 2).aestronglyMeasurable
      (Cf ^ 2) (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hCf X) 2
  have hgrad' := hA (fun X => ‖gradient f X‖ ^ 2)
  calc κ * ∫ X in boxR d N R, (f X - mρ) ^ 2 * ρ X
      ≤ κ * (C * l ^ 2 * ∫ X in boxR d N R, ‖gradient f X‖ ^ 2 * ρ X) :=
        mul_le_mul_of_nonneg_left hcube hκ.le
    _ = C * l ^ 2 * ∫ X in cfgR d N R, ‖gradient f X‖ ^ 2 ∂bulkLaw d N s b β q := by
        rw [hgrad']; ring
    _ ≤ C * l ^ 2 * PhysicalEnergy (bulkLaw d N s b β q) f :=
        mul_le_mul_of_nonneg_left hgrad (by positivity)

end RieszPoincare.Providers.WholeFTR
