import RieszPoincare.Providers.EuclidCondVar.WeightedGrid
import RieszPoincare.Providers.EuclidBulkCore.JComparison

/-!
# `pr:euclidean-bulk#conditional-variance-sum` from its sub-nodes (E-19)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.3, L2467–L2503.

`condVarSum_of_parts : GridIncrementsStmt → MobileBlockStmt → CondVarSumStmt`: apply
`eq:eu-grid-increments` to `g = f(Y, ·)` for every label and admissible exterior, integrate,
exchange the finite sums with the integral, apply `#mobile-block-poincare` to every grid term, and
bound the overlap: each `κ` has at most `3^d` partners `κ'`, and every point lies in at most
`(2A+1)^d` enlarged cubes `{|x - c_κ|_∞ < A l}` (L2496–L2499).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidCondVar

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore

/-! ### Measurability of the grid terms -/

lemma setIntegral_withDensity_ofReal {β : Type*} [MeasurableSpace β] (σ : Measure β)
    {ρ : β → ℝ} (hρ : Measurable ρ) (hρ0 : ∀ z, 0 ≤ ρ z) {T : Set β} (hT : MeasurableSet T)
    (g : β → ℝ) :
    ∫ z in T, g z ∂σ.withDensity (fun z => ENNReal.ofReal (ρ z)) = ∫ z in T, ρ z * g z ∂σ := by
  rw [restrict_withDensity hT, integral_withDensity_eq_integral_toReal_smul
    (f := fun z => ENNReal.ofReal (ρ z)) (ENNReal.measurable_ofReal.comp hρ)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hρ0 z)]

lemma measurable_doubleInt {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (σ : Measure β) [IsFiniteMeasure σ] (ρ : α → β → ℝ) (hρ : Measurable (Function.uncurry ρ))
    (hρ0 : ∀ X z, 0 ≤ ρ X z) (H : α → β → β → ℝ)
    (hH : Measurable fun p : α × β × β => H p.1 p.2.1 p.2.2) {S S' : Set β}
    (hS : MeasurableSet S) (hS' : MeasurableSet S') :
    Measurable fun X => ∫ x in S, ∫ z in S', H X x z
      ∂σ.withDensity (fun z => ENNReal.ofReal (ρ X z))
      ∂σ.withDensity (fun z => ENNReal.ofReal (ρ X z)) := by
  have hρX : ∀ X, Measurable (ρ X) := fun X => hρ.of_uncurry_left
  have e : (fun X => ∫ x in S, ∫ z in S', H X x z
      ∂σ.withDensity (fun z => ENNReal.ofReal (ρ X z))
      ∂σ.withDensity (fun z => ENNReal.ofReal (ρ X z))) =
      fun X => ∫ x in S, ρ X x * ∫ z in S', ρ X z * H X x z ∂σ ∂σ := by
    funext X
    rw [setIntegral_withDensity_ofReal σ (hρX X) (hρ0 X) hS]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [setIntegral_withDensity_ofReal σ (hρX X) (hρ0 X) hS']
  rw [e]
  have hI : Measurable fun p : α × β => ∫ z in S', ρ p.1 z * H p.1 p.2 z ∂σ := by
    have hf : Measurable fun r : (α × β) × β => ρ r.1.1 r.2 * H r.1.1 r.1.2 r.2 :=
      (hρ.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hH.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
    exact (StronglyMeasurable.integral_prod_right' (ν := σ.restrict S')
      (f := fun r : (α × β) × β => ρ r.1.1 r.2 * H r.1.1 r.1.2 r.2) hf.stronglyMeasurable).measurable
  exact (StronglyMeasurable.integral_prod_right' (ν := σ.restrict S)
    (f := fun p : α × β => ρ p.1 p.2 * ∫ z in S', ρ p.1 z * H p.1 p.2 z ∂σ)
    (hρ.mul hI).stronglyMeasurable).measurable

variable {d N : ℕ}

lemma tagZ_nonneg' (s b β : ℝ) (q : OneParticle d → ℝ) (i : Fin N) (X : Fin N → OneParticle d) :
    0 ≤ tagZ d N s b β q i X :=
  integral_nonneg fun _ => (Real.exp_pos _).le

lemma measurable_tagZ' {q : OneParticle d → ℝ} [IsFiniteMeasure (bulkSigma d N q)] (s b β : ℝ)
    (i : Fin N) : Measurable fun X : Fin N → OneParticle d => tagZ d N s b β q i X := by
  have hw : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      Real.exp (-tagPot s b β i p.1 p.2) := (measurable_tagPot s b β i).neg.exp
  exact (StronglyMeasurable.integral_prod_right' (ν := bulkSigma d N q)
    (f := fun p => Real.exp (-tagPot s b β i p.1 p.2)) hw.stronglyMeasurable).measurable

/-- The grid term `p_κ^{-1} ∫_κ ∫_{κ'} |F(X^{i→x}) - F(X^{i→z})|² dν_Y dν_Y`. -/
noncomputable def gridTerm (d N : ℕ) (s b β : ℝ) (q : OneParticle d → ℝ)
    (F : ParticleConfig d N → ℝ) (J : ℕ) (κ κ' : Fin d → ℤ) (i : Fin N)
    (X : Fin N → OneParticle d) : ℝ :=
  ((bulkSigma d N q).real (dyadicCell d J κ))⁻¹ *
    ∫ x in dyadicCell d J κ, ∫ z in dyadicCell d J κ',
      (F (cfgOf (Function.update X i x)) - F (cfgOf (Function.update X i z))) ^ 2
      ∂tagLaw d N s b β q i X ∂tagLaw d N s b β q i X

lemma gridTerm_nonneg (s b β : ℝ) (q : OneParticle d → ℝ) (F : ParticleConfig d N → ℝ)
    (J : ℕ) (κ κ' : Fin d → ℤ) (i : Fin N) (X : Fin N → OneParticle d) :
    0 ≤ gridTerm d N s b β q F J κ κ' i X :=
  mul_nonneg (inv_nonneg.2 measureReal_nonneg)
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)

lemma measurable_gridTerm {q : OneParticle d → ℝ} [IsFiniteMeasure (bulkSigma d N q)]
    (s b β : ℝ) {F : ParticleConfig d N → ℝ} (hF : Continuous F) (J : ℕ)
    (κ κ' : Fin d → ℤ) (i : Fin N) :
    Measurable (gridTerm d N s b β q F J κ κ' i) := by
  unfold gridTerm tagLaw
  refine measurable_const.mul ?_
  have hρ : Measurable (Function.uncurry fun (X : Fin N → OneParticle d) (z : OneParticle d) =>
      Real.exp (-tagPot s b β i X z) / tagZ d N s b β q i X) :=
    (measurable_tagPot s b β i).neg.exp.div ((measurable_tagZ' s b β i).comp measurable_fst)
  have hU : Measurable fun p : (Fin N → OneParticle d) × OneParticle d =>
      cfgOf (Function.update p.1 i p.2) := continuous_cfgOf.measurable.comp measurable_update'
  have hFm := hF.measurable
  refine measurable_doubleInt (bulkSigma d N q) _ hρ
    (fun X z => div_nonneg (Real.exp_pos _).le (tagZ_nonneg' s b β q i X)) _ ?_
    (measurableSet_dyadicCell d J κ) (measurableSet_dyadicCell d J κ')
  exact ((hFm.comp (hU.comp (measurable_fst.prodMk measurable_snd.fst))).sub
    (hFm.comp (hU.comp (measurable_fst.prodMk measurable_snd.snd)))).pow_const 2

/-! ### Counting -/

lemma card_filter_nbr_le (R J : ℕ) (κ : Fin d → ℤ) :
    (((cellBox d R J).filter (fun κ' => cellNbr κ κ' ∨ κ' = κ)).card : ℝ) ≤ 3 ^ d := by
  rw [← card_nbhd κ]
  exact_mod_cast Finset.card_le_card fun κ' hκ' => by
    obtain ⟨-, h⟩ := Finset.mem_filter.1 hκ'
    unfold nbhd
    rw [Fintype.mem_piFinset]
    intro k
    rw [Finset.mem_Icc]
    rcases h with ⟨-, h⟩ | rfl
    · have := abs_le.1 (h k); constructor <;> linarith
    · constructor <;> linarith

open Classical in
lemma sum_center_ind_le (R J A : ℕ) (y : OneParticle d) :
    (∑ κ ∈ cellBox d R J, (if ∀ c, |y c - cellCenter J κ c| < A * side J then (1 : ℝ) else 0)) ≤
      (2 * A + 1) ^ d := by
  rw [Finset.sum_boole]
  have hl : 0 < side J := by unfold side; positivity
  have hsub : (cellBox d R J).filter (fun κ => ∀ c, |y c - cellCenter J κ c| < A * side J) ⊆
      Fintype.piFinset fun c => Finset.Icc (⌊y c / side J - 1 / 2⌋ - A) (⌊y c / side J - 1 / 2⌋ + A) := by
    intro κ hκ
    obtain ⟨-, h⟩ := Finset.mem_filter.1 hκ
    rw [Fintype.mem_piFinset]
    intro c
    have h1 := abs_lt.1 (h c)
    simp only [cellCenter] at h1
    have e1 : y c / side J < κ c + 1 / 2 + A := by
      rw [div_lt_iff₀ hl]
      have := h1.2
      simp only at this ⊢
      linarith
    have e2 : (κ c : ℝ) + 1 / 2 - A < y c / side J := by
      rw [lt_div_iff₀ hl]
      have := h1.1
      simp only at this ⊢
      linarith
    have f1 := Int.floor_le (y c / side J - 1 / 2)
    have f2 := Int.lt_floor_add_one (y c / side J - 1 / 2)
    rw [Finset.mem_Icc]
    constructor
    · have : ((⌊y c / side J - 1 / 2⌋ - A : ℤ) : ℝ) < κ c + 1 := by push_cast; linarith
      exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
    · have : (κ c : ℝ) < ((⌊y c / side J - 1 / 2⌋ + A : ℤ) : ℝ) + 1 := by push_cast; linarith
      exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  have hcard := Finset.card_le_card hsub
  rw [Fintype.card_piFinset] at hcard
  simp only [Int.card_Icc] at hcard
  have : ∀ c : Fin d, (⌊y c / side J - 1 / 2⌋ + A + 1 - (⌊y c / side J - 1 / 2⌋ - A)).toNat =
      2 * A + 1 := fun c => by omega
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcard
  exact_mod_cast hcard

/-! ### Energy bookkeeping -/

lemma sum_labelGradSq (F : ParticleConfig d N → ℝ) (Y : ParticleConfig d N) :
    ∑ k, labelGradSq F k Y = ‖EuclideanGradient F Y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [labelGradSq, Real.norm_eq_abs, sq_abs]

lemma continuous_gradient' {F : ParticleConfig d N → ℝ} (hF : ContDiff ℝ ∞ F) :
    Continuous (EuclideanGradient F) := by
  have : EuclideanGradient F = fun x => (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ F x) := rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hF.continuous_fderiv (by simp))

lemma exists_bound_gradient {F : ParticleConfig d N → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) : ∃ CF : ℝ, ∀ Y, ‖EuclideanGradient F Y‖ ≤ CF := by
  obtain ⟨C, hC⟩ := (hFc.fderiv ℝ).exists_bound_of_continuous (hF.continuous_fderiv (by simp))
  refine ⟨C, fun Y => ?_⟩
  rw [EuclideanGradient, gradient, LinearIsometryEquiv.norm_map]
  exact hC Y

open Classical in
/-- `W_κ(X) = ∑_k 1{|x_k - c_κ|_∞ < A l} |∇_k F|²`. -/
noncomputable def wTerm (F : ParticleConfig d N → ℝ) (J A : ℕ) (κ : Fin d → ℤ)
    (X : Fin N → OneParticle d) : ℝ :=
  ∑ k : Fin N, (if ∀ c, |X k c - cellCenter J κ c| < A * side J then 1 else 0) *
    labelGradSq F k (cfgOf X)

lemma labelGradSq_nonneg (F : ParticleConfig d N → ℝ) (k : Fin N) (Y : ParticleConfig d N) :
    0 ≤ labelGradSq F k Y := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma wTerm_nonneg (F : ParticleConfig d N → ℝ) (J A : ℕ) (κ : Fin d → ℤ)
    (X : Fin N → OneParticle d) : 0 ≤ wTerm F J A κ X :=
  Finset.sum_nonneg fun k _ => mul_nonneg (by split_ifs <;> norm_num) (labelGradSq_nonneg F k _)

lemma wTerm_le (F : ParticleConfig d N → ℝ) (J A : ℕ) (κ : Fin d → ℤ)
    (X : Fin N → OneParticle d) : wTerm F J A κ X ≤ ‖EuclideanGradient F (cfgOf X)‖ ^ 2 := by
  rw [← sum_labelGradSq]
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_of_le_one_left (labelGradSq_nonneg F k _) (by split_ifs <;> norm_num)

lemma sum_wTerm_le (R : ℕ) (F : ParticleConfig d N → ℝ) (J A : ℕ) (X : Fin N → OneParticle d) :
    ∑ κ ∈ cellBox d R J, wTerm F J A κ X ≤
      (2 * A + 1) ^ d * ‖EuclideanGradient F (cfgOf X)‖ ^ 2 := by
  unfold wTerm
  rw [Finset.sum_comm, ← sum_labelGradSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_center_ind_le R J A (X k)) (labelGradSq_nonneg F k _)

lemma measurable_wTerm {F : ParticleConfig d N → ℝ} (hF : ContDiff ℝ ∞ F) (J A : ℕ)
    (κ : Fin d → ℤ) : Measurable (wTerm F J A κ) := by
  unfold wTerm
  refine Finset.measurable_sum _ fun k _ => Measurable.mul ?_ ?_
  · refine Measurable.ite ?_ measurable_const measurable_const
    have : {X : Fin N → OneParticle d | ∀ c, |X k c - cellCenter J κ c| < A * side J} =
        ⋂ c, {X : Fin N → OneParticle d | |X k c - cellCenter J κ c| < A * side J} := by
      ext X; simp
    rw [this]
    refine MeasurableSet.iInter fun c => measurableSet_lt ?_ measurable_const
    have : Continuous fun X : Fin N → OneParticle d => |X k c - cellCenter J κ c| := by fun_prop
    exact this.measurable
  · have hg := continuous_gradient' hF
    have : Continuous fun X : Fin N → OneParticle d => labelGradSq F k (cfgOf X) := by
      unfold labelGradSq
      exact continuous_finsetSum _ fun c _ =>
        (((PiLp.continuous_apply 2 _ (k, c)).comp hg).comp continuous_cfgOf).pow 2
    exact this.measurable

/-! ### Assembly -/

/-- **`pr:euclidean-bulk#conditional-variance-sum`** from `eq:eu-grid-increments` and
`#mobile-block-poincare` (L2467–L2503). -/
theorem condVarSum_of_parts (hGI : GridIncrementsStmt) (hMB : MobileBlockStmt) :
    CondVarSumStmt := by
  intro d s b B u 𝒬 qh Cg CP m hset
  obtain ⟨K₀, M₀, hMB'⟩ := hMB d s b B u 𝒬 qh Cg CP m hset
  refine ⟨max K₀ 1, max M₀ 1, fun K hK M hM => ?_⟩
  obtain ⟨D, A, C₁, N₁, hC₁, hmb⟩ := hMB' K (le_of_max_le_left hK) M (le_of_max_le_left hM)
  obtain ⟨C₂, N₂, hC₂, hgi⟩ := hGI d s b B u 𝒬 qh Cg CP m hset K
    (by linarith [le_max_right K₀ 1]) M (le_trans (le_max_right M₀ 1) hM) D
  refine ⟨C₂ * C₁ * 3 ^ d * (2 * A + 1) ^ d, max N₁ N₂, by positivity, ?_⟩
  intro N hN β hβ hβB q hq F hF hFc
  obtain ⟨-, -, -, -, -, -, hm, hfam⟩ := hset
  have hσ := isProbability_bulkSigma hm hfam hq N
  have hcubeF : IsFiniteMeasure (cubeLaw d N s b β q) := by unfold cubeLaw; infer_instance
  set J := gridLevel s N + D with hJ
  set l := side J with hl
  have hl0 : 0 < l := by rw [hl]; unfold side; positivity
  set box := cellBox d (bulkRadius N) J with hbox
  set cube := cubeLaw d N s b β q with hcube
  set nb : (Fin d → ℤ) → Finset (Fin d → ℤ) :=
    fun κ => box.filter (fun κ' => cellNbr κ κ' ∨ κ' = κ) with hnb
  set c₂ : ℝ := C₂ * l⁻¹ ^ 2 with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hFcont : Continuous F := hF.continuous
  set G : (Fin d → ℤ) → (Fin d → ℤ) → Fin N → (Fin N → OneParticle d) → ℝ≥0∞ :=
    fun κ κ' i X => ENNReal.ofReal ({X | extAdm s K u M i X}.indicator
      (gridTerm d N s b β q F J κ κ' i) X) with hGdef
  have hGm : ∀ κ κ' i, Measurable (G κ κ' i) := fun κ κ' i =>
    ENNReal.measurable_ofReal.comp ((measurable_gridTerm s b β hFcont J κ κ' i).indicator
      (measurableSet_extAdm s K u M i))
  -- step 1: pointwise grid increments
  have hpt : ∀ (i : Fin N) (X : Fin N → OneParticle d),
      ENNReal.ofReal ({X | extAdm s K u M i X}.indicator
        (tagVar d N s b β q (F ∘ cfgOf) i) X) ≤
      ENNReal.ofReal c₂ * ∑ κ ∈ box, ∑ κ' ∈ nb κ, G κ κ' i X := by
    intro i X
    by_cases hX : X ∈ {X | extAdm s K u M i X}
    · rw [Set.indicator_of_mem hX]
      have hgm : Measurable fun z => F (cfgOf (Function.update X i z)) :=
        hFcont.measurable.comp (continuous_cfgOf.measurable.comp (measurable_update X))
      obtain ⟨cF, hcF⟩ := hFc.exists_bound_of_continuous hFcont
      have hv := hgi N (le_of_max_le_right hN) β hβ hβB q hq i X hX
        (fun z => F (cfgOf (Function.update X i z))) hgm ⟨cF, fun z => by
          rw [← Real.norm_eq_abs]; exact hcF _⟩
      have hsum : ∑ κ ∈ box, ∑ κ' ∈ nb κ, G κ κ' i X = ENNReal.ofReal (∑ κ ∈ box, ∑ κ' ∈ nb κ,
          gridTerm d N s b β q F J κ κ' i X) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun κ _ => Finset.sum_nonneg fun κ' _ =>
          gridTerm_nonneg s b β q F J κ κ' i X]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun κ' _ => gridTerm_nonneg s b β q F J κ κ' i X]
        refine Finset.sum_congr rfl fun κ' _ => ?_
        simp only [hGdef, Set.indicator_of_mem hX]
      rw [hsum, ← ENNReal.ofReal_mul hc₂0]
      refine ENNReal.ofReal_le_ofReal ?_
      exact hv.trans (le_of_eq rfl)
    · rw [Set.indicator_of_notMem hX, ENNReal.ofReal_zero]; exact bot_le
  -- step 2: integrate and exchange sums
  have hstep2 : ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal ({X | extAdm s K u M i X}.indicator
      (tagVar d N s b β q (F ∘ cfgOf) i) X) ∂cube ≤
      ENNReal.ofReal c₂ * ∑ κ ∈ box, ∑ κ' ∈ nb κ, ∑ i : Fin N, ∫⁻ X, G κ κ' i X ∂cube := by
    calc _ ≤ ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal c₂ * ∑ κ ∈ box, ∑ κ' ∈ nb κ, G κ κ' i X ∂cube :=
          Finset.sum_le_sum fun i _ => lintegral_mono fun X => hpt i X
      _ = ∑ i : Fin N, ENNReal.ofReal c₂ * ∑ κ ∈ box, ∑ κ' ∈ nb κ, ∫⁻ X, G κ κ' i X ∂cube := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun κ _ =>
            Finset.measurable_sum _ fun κ' _ => hGm κ κ' i]
          congr 1
          refine Finset.sum_congr rfl fun κ _ => ?_
          rw [lintegral_finsetSum _ fun κ' _ => hGm κ κ' i]
      _ = _ := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun κ _ => ?_
          rw [Finset.sum_comm]
  -- step 3: mobile blocks
  have hstep3 : ∑ κ ∈ box, ∑ κ' ∈ nb κ, ∑ i : Fin N, ∫⁻ X, G κ κ' i X ∂cube ≤
      ∑ κ ∈ box, ∑ κ' ∈ nb κ, ENNReal.ofReal (C₁ * l ^ 2 * ∫ X, wTerm F J A κ X ∂cube) := by
    refine Finset.sum_le_sum fun κ hκ => Finset.sum_le_sum fun κ' hκ' => ?_
    obtain ⟨hκ'b, hor⟩ := Finset.mem_filter.1 hκ'
    exact hmb N (le_of_max_le_left hN) β hβ hβB q hq F hF hFc κ hκ κ' hκ'b hor
  -- step 4: overlap
  obtain ⟨CF, hCF⟩ := exists_bound_gradient hF hFc
  have hEint : Integrable (fun X => ‖EuclideanGradient F (cfgOf X)‖ ^ 2) cube := by
    refine Integrable.of_bound ((((continuous_gradient' hF).comp continuous_cfgOf).norm.pow 2
      ).aestronglyMeasurable) (CF ^ 2) (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hCF _) 2
  have hWint : ∀ κ, Integrable (wTerm F J A κ) cube := fun κ =>
    Integrable.of_bound (measurable_wTerm hF J A κ).aestronglyMeasurable (CF ^ 2)
      (ae_of_all _ fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (wTerm_nonneg F J A κ X)]
        exact (wTerm_le F J A κ X).trans (pow_le_pow_left₀ (norm_nonneg _) (hCF _) 2))
  have hW0 : ∀ κ, 0 ≤ ∫ X, wTerm F J A κ X ∂cube := fun κ =>
    integral_nonneg fun X => wTerm_nonneg F J A κ X
  have hreal : c₂ * ∑ κ ∈ box, ∑ κ' ∈ nb κ, C₁ * l ^ 2 * ∫ X, wTerm F J A κ X ∂cube ≤
      C₂ * C₁ * 3 ^ d * (2 * A + 1) ^ d * cubeEnergy d N s b β q F := by
    have e1 : ∀ κ, ∑ κ' ∈ nb κ, C₁ * l ^ 2 * ∫ X, wTerm F J A κ X ∂cube =
        (nb κ).card * (C₁ * l ^ 2 * ∫ X, wTerm F J A κ X ∂cube) := fun κ => by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ κ ∈ box, ∑ κ' ∈ nb κ, C₁ * l ^ 2 * ∫ X, wTerm F J A κ X ∂cube ≤
        3 ^ d * (C₁ * l ^ 2) * ∑ κ ∈ box, ∫ X, wTerm F J A κ X ∂cube := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun κ _ => ?_
      rw [e1]
      have := card_filter_nbr_le (bulkRadius N) J κ
      calc ((nb κ).card : ℝ) * (C₁ * l ^ 2 * ∫ X, wTerm F J A κ X ∂cube)
          ≤ 3 ^ d * (C₁ * l ^ 2 * ∫ X, wTerm F J A κ X ∂cube) := by
            gcongr
            exact mul_nonneg (by positivity) (hW0 κ)
        _ = _ := by ring
    have h2 : ∑ κ ∈ box, ∫ X, wTerm F J A κ X ∂cube ≤
        (2 * A + 1) ^ d * cubeEnergy d N s b β q F := by
      rw [← integral_finsetSum _ fun κ _ => hWint κ, cubeEnergy, ← integral_const_mul]
      exact integral_mono (integrable_finsetSum _ fun κ _ => hWint κ) (hEint.const_mul _)
        fun X => sum_wTerm_le (bulkRadius N) F J A X
    have hll : l⁻¹ ^ 2 * l ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hl0.ne', one_pow]
    calc c₂ * ∑ κ ∈ box, ∑ κ' ∈ nb κ, C₁ * l ^ 2 * ∫ X, wTerm F J A κ X ∂cube
        ≤ c₂ * (3 ^ d * (C₁ * l ^ 2) * ∑ κ ∈ box, ∫ X, wTerm F J A κ X ∂cube) :=
          mul_le_mul_of_nonneg_left h1 hc₂0
      _ = C₂ * C₁ * 3 ^ d * (l⁻¹ ^ 2 * l ^ 2) * ∑ κ ∈ box, ∫ X, wTerm F J A κ X ∂cube := by
          rw [hc₂]; ring
      _ ≤ C₂ * C₁ * 3 ^ d * 1 * ((2 * A + 1) ^ d * cubeEnergy d N s b β q F) := by
          rw [hll]; gcongr
      _ = _ := by ring
  calc _ ≤ ENNReal.ofReal c₂ * ∑ κ ∈ box, ∑ κ' ∈ nb κ, ∑ i : Fin N, ∫⁻ X, G κ κ' i X ∂cube :=
        hstep2
    _ ≤ ENNReal.ofReal c₂ * ∑ κ ∈ box, ∑ κ' ∈ nb κ,
          ENNReal.ofReal (C₁ * l ^ 2 * ∫ X, wTerm F J A κ X ∂cube) := by gcongr
    _ = ENNReal.ofReal (c₂ * ∑ κ ∈ box, ∑ κ' ∈ nb κ, C₁ * l ^ 2 * ∫ X, wTerm F J A κ X ∂cube) := by
        rw [ENNReal.ofReal_mul hc₂0, ENNReal.ofReal_sum_of_nonneg fun κ _ =>
          Finset.sum_nonneg fun κ' _ => mul_nonneg (by positivity) (hW0 κ)]
        congr 1
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun κ' _ => mul_nonneg (by positivity) (hW0 κ)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end RieszPoincare.Providers.EuclidCondVar
