module

public import Mathlib
public import UniformLSI.Lib.Completion.Tensor
public import UniformLSI.Lib.GlobalPI.Slice
public import UniformLSI.Lib.LSI.Haar
public import UniformLSI.Lib.GroundState.Comparison
public import UniformLSI.Lib.GroundState.Defs
public import UniformLSI.Lib.ReplGap.Defs

/-!
# LSI for bounded product tilts of Haar measure

For one-site densities `lo ≤ ρ_i ≤ hi` (`lo > 0`) the product law `⊗_i ρ_i m` satisfies
`Ent(u²) ≤ C₀ (hi / lo) 𝓔(u)` on smooth tests, uniformly in `N`: bounded comparison with Haar on
each site (`GroundState.entropyExt_le_of_le_smul_aux`, `LSI.lsi_configHaar` on `Config d 1`) and
the non-identical tensorization `entR_subadditiveP`.  The interaction-free Gibbs law with
references `ρ_i` is this product.  Namespace `UniformLSI.Lib.Completion`.
-/

@[expose] public section

open MeasureTheory Function
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Completion

open UniformLSI UniformLSI.Lib.LSI UniformLSI.Lib.GroundState UniformLSI.Lib.GlobalPI
  UniformLSI.Lib.ReplGap

variable {d N : ℕ}

/-- The one-site law `ρ m`. -/
noncomputable def siteMeas (ρ : Torus d → ℝ) : Measure (Torus d) :=
  (torusHaar d).withDensity fun x => ENNReal.ofReal (ρ x)

theorem integrable_of_le {ρ : Torus d → ℝ} (hρm : Measurable ρ) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hb : ∀ x, lo ≤ ρ x ∧ ρ x ≤ hi) : Integrable ρ (torusHaar d) :=
  integrable_of_bound hρm (C := hi) fun x => by
    rw [abs_of_nonneg (hlo.trans (hb x).1)]; exact (hb x).2

theorem isProbabilityMeasure_siteMeas {ρ : Torus d → ℝ} (hρi : Integrable ρ (torusHaar d))
    (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∫ x, ρ x ∂torusHaar d = 1) : IsProbabilityMeasure (siteMeas ρ) := by
  constructor
  rw [siteMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρi (Filter.Eventually.of_forall h0), h1,
    ENNReal.ofReal_one]

theorem siteMeas_le_smul {ρ : Torus d → ℝ} {hi : ℝ≥0} (h : ∀ x, ρ x ≤ hi) :
    siteMeas ρ ≤ hi • torusHaar d := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [siteMeas, withDensity_apply _ hs, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ← setLIntegral_const]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (h x)

theorem le_smul_siteMeas {ρ : Torus d → ℝ} {lo : ℝ≥0} (hlo : 0 < lo) (h : ∀ x, (lo : ℝ) ≤ ρ x) :
    torusHaar d ≤ lo⁻¹ • siteMeas ρ := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, siteMeas, withDensity_apply _ hs]
  have hl : (lo : ℝ≥0∞) * torusHaar d s ≤ ∫⁻ x in s, ENNReal.ofReal (ρ x) ∂torusHaar d := by
    rw [← setLIntegral_const]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (h x)
  have hl0 : (lo : ℝ≥0∞) ≠ 0 := by exact_mod_cast hlo.ne'
  calc torusHaar d s = (lo : ℝ≥0∞)⁻¹ * ((lo : ℝ≥0∞) * torusHaar d s) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hl0 ENNReal.coe_ne_top, one_mul]
    _ ≤ (lo : ℝ≥0∞)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (ρ x) ∂torusHaar d := by gcongr
    _ = ((lo⁻¹ : ℝ≥0) : ℝ≥0∞) * ∫⁻ x in s, ENNReal.ofReal (ρ x) ∂torusHaar d := by
        rw [ENNReal.coe_inv hlo.ne']

/-! ### Transport between `Torus d` and `Config d 1` -/

theorem measurePreserving_eval0 :
    MeasurePreserving (fun Y : Config d 1 => Y 0) (configHaar d 1) (torusHaar d) :=
  measurePreserving_eval (fun _ : Fin 1 => torusHaar d) 0

theorem integral_comp_eval0 (G : Torus d → ℝ) (hG : AEStronglyMeasurable G (torusHaar d)) :
    ∫ Y, G (Y 0) ∂configHaar d 1 = ∫ t, G t ∂torusHaar d := by
  have hmp := measurePreserving_eval0 (d := d)
  rw [← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hG), hmp.map_eq]

theorem entR_comp_eval0 {G : Torus d → ℝ} (hG : Measurable G) :
    entR (configHaar d 1) (fun Y => G (Y 0)) = entR (torusHaar d) G := by
  unfold entR
  rw [integral_comp_eval0 (fun t => G t * Real.log (G t))
      (hG.mul (Real.measurable_log.comp hG)).aestronglyMeasurable,
    integral_comp_eval0 G hG.aestronglyMeasurable]

/-! ### The product law -/

theorem configHaar_withDensity_prod (ρ : Fin N → Torus d → ℝ) (hm : ∀ i, Measurable (ρ i))
    (h0 : ∀ i x, 0 ≤ ρ i x) {M : ℝ} (hM : ∀ i x, ρ i x ≤ M) :
    (configHaar d N).withDensity (fun X => ENNReal.ofReal (∏ i, ρ i (X i))) =
      Measure.pi fun i => siteMeas (ρ i) := by
  have hρi : ∀ i, Integrable (ρ i) (torusHaar d) := fun i =>
    integrable_of_le (hm i) le_rfl (fun x => ⟨h0 i x, hM i x⟩)
  have hfin : ∀ i, IsFiniteMeasure (siteMeas (ρ i)) := fun i =>
    isFiniteMeasure_withDensity_ofReal (hρi i).hasFiniteIntegral
  have : ∀ i, SigmaFinite (siteMeas (ρ i)) := fun i => by
    have := hfin i; infer_instance
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  have hind : ∀ X : Config d N, (Set.univ.pi s).indicator
      (fun X => ENNReal.ofReal (∏ i, ρ i (X i))) X =
        ENNReal.ofReal (∏ i, (s i).indicator (ρ i) (X i)) := by
    intro X
    by_cases hX : X ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hX]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hX i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hX]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hX
      obtain ⟨i, hi⟩ := hX
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  simp_rw [hind]
  have hmi : ∀ i, Measurable ((s i).indicator (ρ i)) := fun i => (hm i).indicator (hs i)
  have hint : Integrable (fun X : Config d N => ∏ i, (s i).indicator (ρ i) (X i))
      (configHaar d N) := by
    refine integrable_of_bound (Finset.measurable_prod _ fun i _ =>
      (hmi i).comp (measurable_pi_apply i)) (C := |M| ^ N) fun X => ?_
    rw [Finset.abs_prod]
    calc ∏ i, |(s i).indicator (ρ i) (X i)| ≤ ∏ _i : Fin N, |M| :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
            by_cases h : X i ∈ s i
            · rw [Set.indicator_of_mem h, abs_of_nonneg (h0 i _)]
              exact (hM i _).trans (le_abs_self M)
            · rw [Set.indicator_of_notMem h, abs_zero]; exact abs_nonneg M
      _ = |M| ^ N := by simp
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun X =>
      Finset.prod_nonneg fun i _ => Set.indicator_nonneg (fun x _ => h0 i x) _)]
  rw [show configHaar d N = Measure.pi fun _ : Fin N => torusHaar d from rfl,
    integral_fintype_prod_eq_prod (fun i => (s i).indicator (ρ i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      integral_nonneg fun x => Set.indicator_nonneg (fun x _ => h0 i x) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [siteMeas, withDensity_apply _ (hs i), integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hρi i).integrableOn
      (Filter.Eventually.of_forall fun x => h0 i x)]

/-- The interaction-free law is the product of the one-site laws. -/
theorem repLaw_zero_eq_pi (β : ℝ) (ρ : Fin N → Torus d → ℝ) (hm : ∀ i, Measurable (ρ i))
    (h0 : ∀ i x, 0 ≤ ρ i x) {M : ℝ} (hM : ∀ i x, ρ i x ≤ M)
    (h1 : ∀ i, ∫ x, ρ i x ∂torusHaar d = 1) :
    repLaw (fun _ => (0 : ℝ)) β ρ = Measure.pi fun i => siteMeas (ρ i) := by
  have hW : ∀ X : Config d N, gibbsWeight (fun _ => (0 : ℝ)) β ρ X = ∏ i, ρ i (X i) := by
    intro X
    simp [gibbsWeight, pairEnergy]
  have hZ : ∫ X, gibbsWeight (fun _ => (0 : ℝ)) β ρ X ∂configHaar d N = 1 := by
    simp_rw [hW]
    rw [show configHaar d N = Measure.pi fun _ : Fin N => torusHaar d from rfl,
      integral_fintype_prod_eq_prod (fun i => ρ i)]
    simp [h1]
  unfold repLaw
  simp_rw [hZ, div_one, hW]
  exact configHaar_withDensity_prod ρ hm h0 hM

/-! ### The one-site comparison -/

theorem slice_entR_le {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
      entropyExt (configHaar d 1) (fun X => (f X ^ 2).toNNReal) (LSI.hAEM f hf) ≤
        ENNReal.ofReal (C * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d 1))
    {ρ : Torus d → ℝ} (hρm : Measurable ρ) {lo hi : ℝ} (hlo : 0 < lo)
    (hb : ∀ x, lo ≤ ρ x ∧ ρ x ≤ hi) (h1 : ∫ x, ρ x ∂torusHaar d = 1)
    {u : Config d N → ℝ} (hu : IsSmoothTest u) (X : Config d N) (c : Fin N) :
    entR (siteMeas ρ) (fun t => u (update X c t) ^ 2) ≤
      C * (hi / lo) * ∫ t, blk (labeledGradient u hu (update X c t)) c ∂siteMeas ρ := by
  have hρi := integrable_of_le hρm hlo.le hb
  have hP := isProbabilityMeasure_siteMeas hρi (fun x => hlo.le.trans (hb x).1) h1
  have hhi : 0 ≤ hi := hlo.le.trans ((hb 0).1.trans (hb 0).2)
  obtain ⟨Bu, hBu⟩ := exists_bound_of_isSmoothTest hu
  have hum := measurable_of_isSmoothTest hu
  set g : Torus d → ℝ := fun t => u (update X c t) with hg
  have hgm : Measurable g := hum.comp (measurable_update X)
  have hg0 : ∀ t, 0 ≤ g t ^ 2 := fun t => sq_nonneg _
  have hgK : ∀ t, g t ^ 2 ≤ Bu ^ 2 := fun t => by
    have := hBu (update X c t)
    exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
  -- step A: comparison with Haar
  have hA : entR (siteMeas ρ) (fun t => g t ^ 2) ≤ hi * entR (torusHaar d) (fun t => g t ^ 2) := by
    have hle : siteMeas ρ ≤ hi.toNNReal • torusHaar d :=
      siteMeas_le_smul fun x => by rw [Real.coe_toNNReal _ hhi]; exact (hb x).2
    have h := entropyExt_le_of_le_smul_aux hle (fun t => (g t ^ 2).toNNReal)
      (hgm.pow_const 2).real_toNNReal
    rw [entropyExt_eq_ofReal_entR _ (fun t => g t ^ 2) (hgm.pow_const 2) hg0 hgK,
      entropyExt_eq_ofReal_entR _ (fun t => g t ^ 2) (hgm.pow_const 2) hg0 hgK,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _)
        (entR_nonneg _ (hgm.pow_const 2) hg0 hgK)), Real.coe_toNNReal _ hhi] at h
    exact h
  -- step B: Haar LSI on the slice
  set φ := slice u X c with hφ
  have hφs := isSmoothTest_slice hu X c
  set I : ℝ := ∫ t, blk (labeledGradient u hu (update X c t)) c ∂torusHaar d with hI
  have hblkm : Measurable fun t => blk (labeledGradient u hu (update X c t)) c :=
    (bm_blk_labeledGradient hu c).1.comp (measurable_update X)
  obtain ⟨Cb, hCb⟩ := (bm_blk_labeledGradient hu c).2
  have hB : entR (torusHaar d) (fun t => g t ^ 2) ≤ C * I := by
    have h := hC φ hφs
    have hφm : Measurable fun Y : Config d 1 => φ Y ^ 2 :=
      (hgm.pow_const 2).comp (measurable_pi_apply 0)
    rw [entropyExt_eq_ofReal_entR _ (fun Y => φ Y ^ 2) hφm (fun Y => sq_nonneg _)
      (fun Y => hgK (Y 0))] at h
    have hgrad : ∫ Y, ‖labeledGradient φ hφs Y‖ ^ 2 ∂configHaar d 1 = I := by
      simp_rw [hφ, norm_sq_labeledGradient_slice hu X c]
      exact integral_comp_eval0 (fun t => blk (labeledGradient u hu (update X c t)) c)
        hblkm.aestronglyMeasurable
    rw [hgrad] at h
    have hent : entR (configHaar d 1) (fun Y => φ Y ^ 2) = entR (torusHaar d) (fun t => g t ^ 2) :=
      entR_comp_eval0 (G := fun t => g t ^ 2) (hgm.pow_const 2)
    rw [hent] at h
    have hI0 : 0 ≤ I := integral_nonneg fun t => blk_nonneg _ _
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0.le hI0)).1 h
  -- step C: back from Haar to `ρ m`
  have hCm : I ≤ lo⁻¹ * ∫ t, blk (labeledGradient u hu (update X c t)) c ∂siteMeas ρ := by
    have hle : torusHaar d ≤ (lo.toNNReal)⁻¹ • siteMeas ρ :=
      le_smul_siteMeas (Real.toNNReal_pos.2 hlo) fun x => by
        rw [Real.coe_toNNReal _ hlo.le]; exact (hb x).1
    have h := integral_le_of_le_smul hle (fun t => blk_nonneg _ _)
      (integrable_of_bound hblkm (C := Cb) fun t => hCb _)
    rwa [NNReal.coe_inv, Real.coe_toNNReal _ hlo.le] at h
  have hI0 : 0 ≤ I := integral_nonneg fun t => blk_nonneg _ _
  calc entR (siteMeas ρ) (fun t => u (update X c t) ^ 2)
      ≤ hi * entR (torusHaar d) (fun t => g t ^ 2) := hA
    _ ≤ hi * (C * I) := mul_le_mul_of_nonneg_left hB hhi
    _ ≤ hi * (C * (lo⁻¹ * ∫ t, blk (labeledGradient u hu (update X c t)) c ∂siteMeas ρ)) := by
        gcongr
    _ = C * (hi / lo) * ∫ t, blk (labeledGradient u hu (update X c t)) c ∂siteMeas ρ := by
        field_simp

/-- **LSI for bounded product tilts of Haar**, uniformly in `N`. -/
theorem prod_lsi :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {d N : ℕ} (ρ : Fin N → Torus d → ℝ) (_hρm : ∀ i, Measurable (ρ i))
      {lo hi : ℝ} (_hlo : 0 < lo) (_hb : ∀ i x, lo ≤ ρ i x ∧ ρ i x ≤ hi)
      (_h1 : ∀ i, ∫ x, ρ i x ∂torusHaar d = 1)
      [IsProbabilityMeasure (Measure.pi fun i => siteMeas (ρ i))]
      (u : Config d N → ℝ) (hu : IsSmoothTest u),
      entropyExt (Measure.pi fun i => siteMeas (ρ i)) (fun X => (u X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hu).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (C₀ * (hi / lo) *
          ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂Measure.pi fun i => siteMeas (ρ i)) := by
  obtain ⟨C, hC0, hC⟩ := lsi_configHaar
  refine ⟨C, hC0, fun {d N} ρ hρm lo hi hlo hb h1 _ u hu => ?_⟩
  have hP : ∀ i, IsProbabilityMeasure (siteMeas (ρ i)) := fun i =>
    isProbabilityMeasure_siteMeas (integrable_of_le (hρm i) hlo.le (hb i))
      (fun x => hlo.le.trans (hb i x).1) (h1 i)
  set ν : Fin N → Measure (Torus d) := fun i => siteMeas (ρ i) with hν
  obtain ⟨Bu, hBu⟩ := exists_bound_of_isSmoothTest hu
  have hum := measurable_of_isSmoothTest hu
  have h0 : ∀ X, 0 ≤ u X ^ 2 := fun X => sq_nonneg _
  have hK : ∀ X, u X ^ 2 ≤ Bu ^ 2 := fun X =>
    sq_le_sq' (abs_le.1 (hBu X)).1 (abs_le.1 (hBu X)).2
  rw [entropyExt_eq_ofReal_entR _ (fun X => u X ^ 2) (hum.pow_const 2) h0 hK]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (entR_subadditiveP ν (hum.pow_const 2) h0 hK).trans ?_
  have hblk : ∀ c : Fin N, BM (fun X => blk (labeledGradient u hu X) c) := fun c =>
    bm_blk_labeledGradient hu c
  have hslice : ∀ c X, entR (ν c) (fun t => u (update X c t) ^ 2) ≤
      C * (hi / lo) * condExpP ν c (fun Y => blk (labeledGradient u hu Y) c) X := fun c X =>
    slice_entR_le hC0 (fun f hf => hC f hf) (hρm c) hlo (hb c) (h1 c) hu X c
  have hle : ∀ c ∈ (Finset.univ : Finset (Fin N)),
      ∫ X, entR (ν c) (fun t => u (update X c t) ^ 2) ∂Measure.pi ν ≤
        ∫ X, C * (hi / lo) * condExpP ν c (fun Y => blk (labeledGradient u hu Y) c) X
          ∂Measure.pi ν := by
    intro c _
    obtain ⟨M, hM⟩ := bdd_entSliceP ν c (hum.pow_const 2) h0 hK
    obtain ⟨Cb, hCb⟩ := (hblk c).2
    have hcb := condExpP_bounds ν c (hblk c).1 (a := -Cb) (b := Cb)
      (fun Y => abs_le.1 (hCb Y))
    refine integral_mono (integrable_of_bound (measurable_entSliceP ν c (hum.pow_const 2)) hM)
      ((integrable_of_bound (measurable_condExpP ν c (hblk c).1) (C := Cb)
        fun X => abs_le.2 (hcb X)).const_mul _) (hslice c)
  refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
  have hsum : ∀ c : Fin N, ∫ X, C * (hi / lo) *
      condExpP ν c (fun Y => blk (labeledGradient u hu Y) c) X ∂Measure.pi ν =
        C * (hi / lo) * ∫ X, blk (labeledGradient u hu X) c ∂Measure.pi ν := by
    intro c
    obtain ⟨Cb, hCb⟩ := (hblk c).2
    rw [integral_const_mul, integral_condExpP ν c (hblk c).1 hCb]
  simp_rw [hsum]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun c _ =>
    integrable_of_bound (hblk c).1 (hblk c).2.choose_spec]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp only
  rw [norm_sq_eq_sum_blk]

end UniformLSI.Lib.Completion

end
