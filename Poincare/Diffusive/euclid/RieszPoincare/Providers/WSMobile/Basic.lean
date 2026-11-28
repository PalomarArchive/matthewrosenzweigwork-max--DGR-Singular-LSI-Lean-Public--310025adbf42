import RieszPoincare.Providers.WSMobile.Interfaces

/-!
# Basic facts for lane L4 (E-45)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart).
* `wsTagLaw_eq`, `cfgUpdate_eq`: the frozen objects on configurations are the labelled ones at
  `ofCfg X` (definitional);
* `measurable_tagZs`, `measurable_lintegral_tagLawS`, `measurable_setLIntegral_tagLawS`,
  `measurable_gridLow`: measurability of tagged integrals (`σ` s-finite);
* `measurableSet_wsLB`: the local-bounds event `WSLocalBounds` is closed in labelled positions;
* `ofReal_wsGridTerm_le`: the Bochner grid term is at most its lower-integral form;
* `card_cellNbhd`, `tsum_supCube_le`: `|cellNbhd| = 3^d`; a point lies in at most `(2A+1)^d`
  enlarged cubes `{|x - c_C|_∞ < A l}` (bounded overlap, L2498–L2503).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeSpaceBulk RieszPoincare.Providers.WSLarge
open RieszPoincare.Providers.EuclidBulkCore (cfgOf ofCfg tagPot euG side cellCenter labelGradSq
  measurable_tagPot ofReal_integral_le_lintegral continuous_cfgOf)
open RieszPoincare.Providers.EuclidMobile (supCube blkSet measurableSet_supCube)

variable {d N : ℕ}

lemma wsTagLaw_eq (s bds β : ℝ) (b : OneParticle d → ℝ) (i : Fin N) (X : ParticleConfig d N) :
    wsTagLaw s bds β b i X = tagLawS (bpRef b) s bds β i (ofCfg X) := rfl

lemma cfgUpdate_eq (X : ParticleConfig d N) (i : Fin N) (z : OneParticle d) :
    cfgUpdate X i z = cfgOf (Function.update (ofCfg X) i z) := rfl

lemma tagLawS_update (σ : Measure (OneParticle d)) (s b β : ℝ) (i : Fin N)
    (X : Fin N → OneParticle d) (y : OneParticle d) :
    tagLawS σ s b β i (Function.update X i y) = tagLawS σ s b β i X := by
  unfold tagLawS
  simp_rw [RieszPoincare.Providers.EuclidBulkCore.tagPot_update, tagZs_update]

/-! ### Measurability -/

lemma measurable_tagZs (σ : Measure (OneParticle d)) [SFinite σ] (s b β : ℝ) (i : Fin N) :
    Measurable fun X : Fin N → OneParticle d => tagZs σ s b β i X :=
  (StronglyMeasurable.integral_prod_right' (ν := σ)
    (f := fun p : (Fin N → OneParticle d) × OneParticle d => Real.exp (-tagPot s b β i p.1 p.2))
    (measurable_tagPot s b β i).neg.exp.stronglyMeasurable).measurable

lemma measurable_lintegral_tagLawS {α : Type*} [MeasurableSpace α] (σ : Measure (OneParticle d))
    [SFinite σ] (s b β : ℝ) (i : Fin N) {p : α → Fin N → OneParticle d} (hp : Measurable p)
    {φ : α × OneParticle d → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable fun a => ∫⁻ z, φ (a, z) ∂tagLawS σ s b β i (p a) := by
  have hρ : Measurable fun q : α × OneParticle d =>
      ENNReal.ofReal (Real.exp (-tagPot s b β i (p q.1) q.2) / tagZs σ s b β i (p q.1)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_tagPot s b β i).comp ((hp.comp measurable_fst).prodMk measurable_snd)).neg.exp.div
        ((measurable_tagZs σ s b β i).comp (hp.comp measurable_fst)))
  have h : ∀ a, ∫⁻ z, φ (a, z) ∂tagLawS σ s b β i (p a) = ∫⁻ z,
      ENNReal.ofReal (Real.exp (-tagPot s b β i (p a) z) / tagZs σ s b β i (p a)) * φ (a, z) ∂σ := by
    intro a
    unfold tagLawS
    exact lintegral_withDensity_eq_lintegral_mul _
      (hρ.comp (f := fun z => (a, z)) (by fun_prop)) (hφ.comp (f := fun z => (a, z)) (by fun_prop))
  simp_rw [h]
  exact (hρ.mul hφ).lintegral_prod_right'

lemma measurable_setLIntegral_tagLawS {α : Type*} [MeasurableSpace α]
    (σ : Measure (OneParticle d)) [SFinite σ] (s b β : ℝ) (i : Fin N)
    {p : α → Fin N → OneParticle d} (hp : Measurable p) {Q : Set (OneParticle d)}
    (hQ : MeasurableSet Q) {φ : α × OneParticle d → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable fun a => ∫⁻ z in Q, φ (a, z) ∂tagLawS σ s b β i (p a) := by
  have h := measurable_lintegral_tagLawS σ s b β i hp (hφ.indicator (measurable_snd hQ))
  convert h using 1
  funext a
  rw [← lintegral_indicator hQ]
  rfl

lemma measurable_gridLow (σ : Measure (OneParticle d)) [SFinite σ] (s b β : ℝ)
    {F : ParticleConfig d N → ℝ} (hF : Continuous F) (i : Fin N) (L : ℕ) (κ κ' : Fin d → ℤ) :
    Measurable fun X => gridLow σ s b β F i X L κ κ' := by
  have hFm : Measurable fun X : Fin N → OneParticle d => F (cfgOf X) :=
    (hF.comp continuous_cfgOf).measurable
  have hupd : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      Function.update p.1 i p.2 := measurable_update'
  have hin : Measurable fun a : (Fin N → OneParticle d) × OneParticle d =>
      ∫⁻ z in dyadicCell d L κ', ENNReal.ofReal ((F (cfgOf (Function.update a.1 i a.2)) -
        F (cfgOf (Function.update a.1 i z))) ^ 2) ∂tagLawS σ s b β i a.1 := by
    refine measurable_setLIntegral_tagLawS σ s b β i measurable_fst
      (measurableSet_dyadicCell d L κ')
      (φ := fun q : ((Fin N → OneParticle d) × OneParticle d) × OneParticle d =>
        ENNReal.ofReal ((F (cfgOf (Function.update q.1.1 i q.1.2)) -
          F (cfgOf (Function.update q.1.1 i q.2))) ^ 2)) ?_
    exact ENNReal.measurable_ofReal.comp (((hFm.comp (hupd.comp measurable_fst)).sub
      (hFm.comp (hupd.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).pow_const 2)
  unfold gridLow
  exact measurable_const.mul
    (measurable_setLIntegral_tagLawS σ s b β i measurable_id (measurableSet_dyadicCell d L κ) hin)

/-- The local-bounds event is closed in labelled positions. -/
lemma measurableSet_wsLB (s : ℝ) (J M₁ : ℕ) (Cr : ℝ) (i : Fin N) :
    MeasurableSet {X : Fin N → OneParticle d | WSLocalBounds s J M₁ Cr i (cfgOf X)} := by
  have hh : 0 < side J := RieszPoincare.Providers.EuclidCondVar.side_pos J
  have e : {X : Fin N → OneParticle d | WSLocalBounds s J M₁ Cr i (cfgOf X)} =
      (⋂ x : OneParticle d, {X : Fin N → OneParticle d |
        (Finset.univ.filter fun l => l ≠ i ∧ ‖X l - x‖ < side J).card ≤ M₁}) ∩
      ⋂ x : OneParticle d, {X : Fin N → OneParticle d | (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.erase i,
        (max ‖x - X l‖ (side J)) ^ (-s) ≤ Cr} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [e]
  refine (IsClosed.measurableSet (isClosed_iInter fun x => ?_)).inter
    (IsClosed.measurableSet (isClosed_iInter fun x => ?_))
  · rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.2 fun X hX => ?_
    set T := Finset.univ.filter fun l => l ≠ i ∧ ‖X l - x‖ < side J with hT
    refine ⟨{Y | ∀ l ∈ T, ‖Y l - x‖ < side J}, ?_, ?_, ?_⟩
    · intro Y hY hYle
      apply hX
      refine le_trans (Finset.card_le_card fun l hl => ?_) hYle
      have := (Finset.mem_filter.1 hl).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this.1, hY l hl⟩
    · have : {Y : Fin N → OneParticle d | ∀ l ∈ T, ‖Y l - x‖ < side J} =
          ⋂ l ∈ T, {Y : Fin N → OneParticle d | ‖Y l - x‖ < side J} := by
        ext Y; simp
      rw [this]
      exact isOpen_biInter_finset fun l _ =>
        isOpen_lt ((continuous_apply l).sub continuous_const).norm continuous_const
    · exact fun l hl => (Finset.mem_filter.1 hl).2.2
  · refine isClosed_le ?_ continuous_const
    refine continuous_const.mul (continuous_finsetSum _ fun l _ => ?_)
    exact ((continuous_const.sub (continuous_apply l)).norm.max continuous_const).rpow_const
      fun X => Or.inl (ne_of_gt (lt_max_of_lt_right hh))

/-! ### Bochner grid term ≤ lower integral -/

lemma ofReal_wsGridTerm_le (s bds β : ℝ) (b : OneParticle d → ℝ) (F : ParticleConfig d N → ℝ)
    (i : Fin N) (X : ParticleConfig d N) (L : ℕ) (κ κ' : Fin d → ℤ) :
    ENNReal.ofReal (wsGridTerm s bds β b F i X L κ κ') ≤
      gridLow (bpRef b) s bds β F i (ofCfg X) L κ κ' := by
  unfold wsGridTerm gridLow
  simp only [wsTagLaw_eq, cfgUpdate_eq]
  rw [ENNReal.ofReal_mul (inv_nonneg.2 measureReal_nonneg)]
  gcongr
  refine (ofReal_integral_le_lintegral _ (fun x => integral_nonneg fun z => sq_nonneg _)).trans
    (lintegral_mono fun x => ?_)
  exact ofReal_integral_le_lintegral _ fun z => sq_nonneg _

/-! ### Counting -/

lemma card_cellNbhd (κ : Fin d → ℤ) : (cellNbhd κ).card = 3 ^ d := by
  unfold cellNbhd
  rw [Fintype.card_piFinset]
  have : ∀ k : Fin d, (Finset.Icc (κ k - 1) (κ k + 1)).card = 3 := fun k => by
    rw [Int.card_Icc]; omega
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Bounded overlap**: a point lies in at most `(2A+1)^d` of the cubes `{|x - c_C|_∞ < A l}`. -/
lemma tsum_supCube_le (L A : ℕ) (y : OneParticle d) :
    ∑' κ : Fin d → ℤ, (if y ∈ supCube (cellCenter L κ) (A * side L) then (1 : ℝ≥0∞) else 0) ≤
      ((2 * A + 1 : ℕ) : ℝ≥0∞) ^ d := by
  classical
  set m := dyadicIndex L y with hm
  set T := Fintype.piFinset fun k => Finset.Icc (m k - A) (m k + A) with hT
  have hl : 0 < side L := RieszPoincare.Providers.EuclidCondVar.side_pos L
  have e : (2 : ℝ) ^ L * side L = 1 := by
    unfold side; exact mul_inv_cancel₀ (by positivity)
  have hmem : ∀ κ, y ∈ supCube (cellCenter L κ) (A * side L) → κ ∈ T := by
    intro κ hκ
    rw [hT, Fintype.mem_piFinset]
    intro k
    have h := abs_lt.1 (hκ k)
    simp only [cellCenter, PiLp.toLp_apply] at h
    set t := (2 : ℝ) ^ L * y k with ht
    have hp : (0 : ℝ) < 2 ^ L := by positivity
    have e2 : (2 : ℝ) ^ L * (y k - ((κ k : ℝ) + 1 / 2) * side L) = t - ((κ k : ℝ) + 1 / 2) := by
      linear_combination (-((κ k : ℝ) + 1 / 2)) * e
    have e3 : (2 : ℝ) ^ L * ((A : ℝ) * side L) = A := by
      linear_combination (A : ℝ) * e
    have h1 := mul_lt_mul_of_pos_left h.2 hp
    have h2 := mul_lt_mul_of_pos_left h.1 hp
    rw [e2, e3] at h1
    rw [e2, mul_neg, e3] at h2
    have hf1 : ((m k : ℤ) : ℝ) ≤ t := Int.floor_le _
    have hf2 : t < ((m k : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    rw [Finset.mem_Icc]
    constructor
    · by_contra hc
      have hc' : κ k + 1 ≤ m k - A := by omega
      have : (κ k : ℝ) + 1 ≤ (m k : ℝ) - A := by exact_mod_cast hc'
      linarith
    · by_contra hc
      have hc' : m k + A + 1 ≤ κ k := by omega
      have : (m k : ℝ) + A + 1 ≤ (κ k : ℝ) := by exact_mod_cast hc'
      linarith
  rw [tsum_eq_sum (s := T) fun κ hκ => if_neg fun h => hκ (hmem κ h)]
  calc ∑ κ ∈ T, (if y ∈ supCube (cellCenter L κ) (A * side L) then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _κ ∈ T, (1 : ℝ≥0∞) := Finset.sum_le_sum fun κ _ => by split_ifs <;> simp
    _ = ((2 * A + 1 : ℕ) : ℝ≥0∞) ^ d := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hT, Fintype.card_piFinset]
        have : ∀ k : Fin d, (Finset.Icc (m k - A) (m k + A)).card = 2 * A + 1 := fun k => by
          rw [Int.card_Icc]; omega
        simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast; ring

end RieszPoincare.Providers.WSMobile
