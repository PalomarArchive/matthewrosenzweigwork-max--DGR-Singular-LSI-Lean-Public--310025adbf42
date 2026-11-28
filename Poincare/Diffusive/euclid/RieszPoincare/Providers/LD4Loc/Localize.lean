import RieszPoincare.Providers.LD4.Steps
import RieszPoincare.Providers.BPFixed.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Regular

set_option autoImplicit false

/-!
# LD4-Loc: localization from cylinder-weighted inequalities (E-66)

`ld4Localize : LD4LocalizeStep`.  For a probability law `Θ` on profiles carried by mass `≤ 1`
and an integrable `H` with `∫ cylW·H dΘ ≤ 0` for every nonnegative bounded smooth cylinder




1. *Smooth approximants* (`exists_smooth_approx`): for `U` open in a finite-dimensional space,
   `g n = 1 − (1 − f)^n` with `f` smooth, `support f = U`, `0 ≤ f ≤ 1`, increases to `1_U`.
2. *Countable test family and σ-algebras* (`exists_test_family`): with the countable π-system
   `ball 0 m ∩ ⋂ (finite set of basis sets)` generating the Borel sets, there is a countable
   family `ψ` of nonnegative `C_c^∞` tests such that, for every Borel `s`, `μ ↦ μ s` agrees on
   `{μ univ ≤ 1}` with a function measurable for `cylAlg ψ = σ(⟨·,ψ_k⟩, k ∈ ℕ)` (π–λ, pattern
   of `BPCompact.Sphere.measurable_apply`: complements via `μ univ − μ t`, disjoint unions via
   `tsum`).  Hence every Giry-measurable set agrees on `{μ univ ≤ 1}` with a `cylAlg ψ` set
   (`exists_cylAlg_set`, pattern of `BPCompact.measurable_sphPull`:
   `Measure.measurable_of_measurable_coe`).
3. *Finite cylinders* (`setIntegral_preimage_nonpos`): for finitely many tests `π`,
   `∫_{π⁻¹B} H dΘ ≤ 0` for every Borel `B`: open `B` by dominated convergence along the smooth
   approximants, then all Borel `B` by outer regularity of the finite push-forwards of
   `H^±·Θ`.
4. *Lévy upward* (`MeasureTheory.tendsto_ae_condExp`) along `ℱ n = σ(⟨·,ψ_k⟩, k < n)`:
   `E[H|ℱ n] ≤ 0`, hence `E[H|ℱ_∞] ≤ 0`, hence `∫_A H ≤ 0` for every Giry-measurable `A`.

No code is copied: the π–λ and Giry-measurability steps follow the *pattern* of
`RieszPoincare/Providers/BPCompact/Sphere.lean` (sha256
`b6a5ed6780c4c2fb55b27965ec00c308483cf832adf2004fd9561daa224ef95f`, L94–L130) but are written
afresh for profiles of mass `≤ 1`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.LD4Loc

open RieszPoincare.Providers.LD4 RieszPoincare.Providers.BPFixed

/-! ### 1. Smooth monotone approximants of indicators of open sets -/

lemma exists_smooth_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) :
    ∃ g : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n x, 0 ≤ g n x ∧ g n x ≤ 1) ∧
      (∀ n, Function.support (g n) ⊆ U) ∧ (∀ x, Monotone fun n => g n x) ∧
      ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (U.indicator 1 x)) := by
  obtain ⟨f, hfs, hfc, hfr⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => hfr (mem_range_self x)
  have h0 : ∀ x, 0 ≤ 1 - f x := fun x => by linarith [hf01 x]
  have h1 : ∀ x, 1 - f x ≤ 1 := fun x => by linarith [hf01 x]
  have hzero : ∀ x, x ∉ U → f x = 0 := fun x hx => by
    rw [← Function.notMem_support, hfs]; exact hx
  refine ⟨fun n x => 1 - (1 - f x) ^ n,
    fun n => contDiff_const.sub ((contDiff_const.sub hfc).pow n), fun n x => ?_,
    fun n x hx => ?_, fun x m n hmn => ?_, fun x => ?_⟩
  · exact ⟨by linarith [pow_le_one₀ (n := n) (h0 x) (h1 x)], by linarith [pow_nonneg (h0 x) n]⟩
  · by_contra hxU
    apply hx
    simp [hzero x hxU]
  · simp only
    linarith [pow_le_pow_of_le_one (h0 x) (h1 x) hmn]
  · by_cases hx : x ∈ U
    · have hpos : 0 < f x := by
        refine lt_of_le_of_ne (hf01 x).1 fun h => ?_
        rw [← hfs] at hx
        exact hx h.symm
      rw [indicator_of_mem hx, Pi.one_apply]
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (h0 x) (by linarith : 1 - f x < 1)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
    · rw [indicator_of_notMem hx]
      simp [hzero x hx]

lemma iSup_ofReal_eq_indicator {E : Type*} {U : Set E} {g : ℕ → E → ℝ}
    (hgm : ∀ x, Monotone fun n => g n x)
    (hgl : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (U.indicator 1 x))) (x : E) :
    ⨆ n, ENNReal.ofReal (g n x) = U.indicator (1 : E → ℝ≥0∞) x := by
  have hm : Monotone fun n => ENNReal.ofReal (g n x) := fun a b h =>
    ENNReal.ofReal_le_ofReal (hgm x h)
  have hl := (ENNReal.continuous_ofReal.tendsto _).comp (hgl x)
  have e : ENNReal.ofReal (U.indicator 1 x) = U.indicator (1 : E → ℝ≥0∞) x := by
    by_cases hx : x ∈ U <;> simp [hx]
  rw [← e]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hm) hl

/-! ### 2. A countable π-system, a countable test family, and the cylinder σ-algebra -/

variable {d : ℕ}

/-- The bounded open sets `ball 0 m ∩ ⋂_{b ∈ F} b`, `F` a finite set of basis sets. -/
def cylSet (p : ℕ × Finset (TopologicalSpace.countableBasis (OneParticle d))) :
    Set (OneParticle d) :=
  ball 0 p.1 ∩ ⋂ b ∈ p.2, (b : Set (OneParticle d))

lemma isOpen_cylSet (p : ℕ × Finset (TopologicalSpace.countableBasis (OneParticle d))) :
    IsOpen (cylSet p) :=
  isOpen_ball.inter (isOpen_biInter_finset fun b _ =>
    TopologicalSpace.isOpen_of_mem_countableBasis b.2)

lemma cylSet_subset (p : ℕ × Finset (TopologicalSpace.countableBasis (OneParticle d))) :
    cylSet p ⊆ closedBall 0 p.1 :=
  inter_subset_left.trans ball_subset_closedBall

lemma isPiSystem_cylSet : IsPiSystem (range (cylSet (d := d))) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _
  refine ⟨(min p.1 q.1, p.2 ∪ q.2), ?_⟩
  ext x
  simp only [cylSet, mem_inter_iff, mem_ball, mem_iInter, Finset.mem_union, Nat.cast_min,
    lt_min_iff, or_imp, forall_and]
  tauto

lemma measurableSpace_eq_generateFrom_cylSet :
    (inferInstance : MeasurableSpace (OneParticle d)) =
      MeasurableSpace.generateFrom (range (cylSet (d := d))) := by
  apply le_antisymm
  · rw [BorelSpace.measurable_eq (α := OneParticle d),
      (TopologicalSpace.isBasis_countableBasis _).borel_eq_generateFrom]
    refine MeasurableSpace.generateFrom_le fun b hb => ?_
    have : b = ⋃ m : ℕ, cylSet (m, {⟨b, hb⟩}) := by
      ext x
      simp only [cylSet, mem_iUnion, mem_inter_iff, mem_ball, Finset.mem_singleton, mem_iInter]
      constructor
      · intro hx
        obtain ⟨m, hm⟩ := exists_nat_gt (dist x 0)
        exact ⟨m, hm, fun c hc => by subst hc; exact hx⟩
      · rintro ⟨m, -, h⟩
        exact h _ rfl
    rw [this]
    exact MeasurableSet.iUnion fun m => MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩
  · exact MeasurableSpace.generateFrom_le (by
      rintro _ ⟨p, rfl⟩
      exact (isOpen_cylSet p).measurableSet)

/-- The cylinder σ-algebra `σ(μ ↦ ⟨μ, ψ k⟩, k ∈ ℕ)` on profiles. -/
@[instance_reducible]
noncomputable def cylAlg (ψ : ℕ → OneParticle d → ℝ) : MeasurableSpace (Measure (OneParticle d)) :=
  ⨆ k, MeasurableSpace.comap (fun μ : Measure (OneParticle d) => tagPairing μ (ψ k)) inferInstance

lemma measurable_tagPairing_cylAlg (ψ : ℕ → OneParticle d → ℝ) (k : ℕ) :
    Measurable[cylAlg ψ] fun μ : Measure (OneParticle d) => tagPairing μ (ψ k) :=
  (comap_measurable _).mono (le_iSup (fun k => MeasurableSpace.comap
    (fun μ : Measure (OneParticle d) => tagPairing μ (ψ k)) inferInstance) k) le_rfl

/-- **Countable test family.**  On profiles of mass `≤ 1`, every `μ ↦ μ s` (`s` Borel) agrees
with a `cylAlg ψ`-measurable function. -/
theorem exists_test_family :
    ∃ ψ : ℕ → OneParticle d → ℝ, (∀ k, CcNonneg (ψ k) ∧ ContDiff ℝ ∞ (ψ k)) ∧
      ∀ s : Set (OneParticle d), MeasurableSet s →
        ∃ f : Measure (OneParticle d) → ℝ≥0∞, Measurable[cylAlg ψ] f ∧
          ∀ μ : Measure (OneParticle d), μ univ ≤ 1 → f μ = μ s := by
  choose g hgc hg01 hgs hgm hgl using fun p => exists_smooth_approx (isOpen_cylSet (d := d) p)
  obtain ⟨e, he⟩ := exists_surjective_nat
    ((ℕ × Finset (TopologicalSpace.countableBasis (OneParticle d))) × ℕ)
  set ψ : ℕ → OneParticle d → ℝ := fun k => g (e k).1 (e k).2 with hψdef
  have hgt : ∀ p n, CcNonneg (g p n) ∧ ContDiff ℝ ∞ (g p n) := by
    intro p n
    refine ⟨⟨(hgc p n).continuous, ?_, fun x => (hg01 p n x).1⟩, hgc p n⟩
    exact (isCompact_closedBall (0 : OneParticle d) p.1).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal ((hgs p n).trans (cylSet_subset p)) isClosed_closedBall)
  have hmeasg : ∀ p n, Measurable[cylAlg ψ] fun μ : Measure (OneParticle d) =>
      tagPairing μ (g p n) := by
    intro p n
    obtain ⟨k, hk⟩ := he (p, n)
    have : g p n = ψ k := by simp [hψdef, hk]
    rw [this]
    exact measurable_tagPairing_cylAlg ψ k
  have hval : ∀ p (μ : Measure (OneParticle d)), μ univ ≤ 1 →
      ⨆ n, ENNReal.ofReal (tagPairing μ (g p n)) = μ (cylSet p) := by
    intro p μ hμ
    have hfin : ∀ n, ∫⁻ x, ENNReal.ofReal (g p n x) ∂μ ≠ ⊤ := fun n => by
      refine ne_top_of_le_ne_top (b := μ univ) (hμ.trans_lt ENNReal.one_lt_top).ne ?_
      calc ∫⁻ x, ENNReal.ofReal (g p n x) ∂μ ≤ ∫⁻ _, 1 ∂μ :=
            lintegral_mono fun x => ENNReal.ofReal_le_one.2 (hg01 p n x).2
        _ = μ univ := lintegral_one
    simp_rw [tagPairing, ENNReal.ofReal_toReal (hfin _)]
    rw [← lintegral_iSup (f := fun n x => ENNReal.ofReal (g p n x))
      (fun n => (hgc p n).continuous.measurable.ennreal_ofReal)
      (fun a b h x => ENNReal.ofReal_le_ofReal (hgm p x h))]
    simp_rw [iSup_ofReal_eq_indicator (hgm p) (hgl p)]
    exact lintegral_indicator_one (isOpen_cylSet p).measurableSet
  have hball : ∀ m : ℕ, cylSet (d := d) (m, ∅) = ball 0 m := fun m => by simp [cylSet]
  have huniv : ∃ f : Measure (OneParticle d) → ℝ≥0∞, Measurable[cylAlg ψ] f ∧
      ∀ μ : Measure (OneParticle d), μ univ ≤ 1 → f μ = μ univ := by
    refine ⟨fun μ => ⨆ m : ℕ, ⨆ n, ENNReal.ofReal (tagPairing μ (g (m, ∅) n)),
      Measurable.iSup fun m => Measurable.iSup fun n => (hmeasg _ _).ennreal_ofReal,
      fun μ hμ => ?_⟩
    simp only [hval _ μ hμ, hball]
    rw [← iUnion_ball_nat (0 : OneParticle d)]
    exact (Monotone.measure_iUnion (fun a b h => ball_subset_ball (by exact_mod_cast h))).symm
  refine ⟨ψ, fun k => hgt _ _, fun s hs => ?_⟩
  induction s, hs using MeasurableSpace.induction_on_inter
    measurableSpace_eq_generateFrom_cylSet isPiSystem_cylSet with
  | empty => exact ⟨0, measurable_const, fun μ _ => by simp⟩
  | basic t ht =>
    obtain ⟨p, rfl⟩ := ht
    exact ⟨_, Measurable.iSup fun n => (hmeasg p n).ennreal_ofReal, fun μ hμ => hval p μ hμ⟩
  | compl t htm ih =>
    obtain ⟨f, hf, hfe⟩ := ih
    obtain ⟨fu, hfu, hfue⟩ := huniv
    refine ⟨fun μ => fu μ - f μ, hfu.sub hf, fun μ hμ => ?_⟩
    show fu μ - f μ = μ tᶜ
    rw [hfue μ hμ, hfe μ hμ, measure_compl htm
      (ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ t)).trans hμ))]
  | iUnion f hdisj hfm ih =>
    choose F hF hFe using ih
    have hFm : Measurable[cylAlg ψ] fun μ => ∑' i, F i μ := by
      simp_rw [ENNReal.tsum_eq_iSup_sum]
      exact Measurable.iSup fun s => s.measurable_fun_sum fun i _ => hF i
    exact ⟨fun μ => ∑' i, F i μ, hFm, fun μ hμ => by
      rw [measure_iUnion hdisj hfm]; exact tsum_congr fun i => hFe i μ hμ⟩

/-- **Giry = cylinder σ-algebra on mass `≤ 1`.**  Every Giry-measurable set of profiles agrees
on `{μ univ ≤ 1}` with a `cylAlg ψ`-measurable set. -/
theorem exists_cylAlg_set {ψ : ℕ → OneParticle d → ℝ}
    (hgood : ∀ s : Set (OneParticle d), MeasurableSet s →
      ∃ f : Measure (OneParticle d) → ℝ≥0∞, Measurable[cylAlg ψ] f ∧
        ∀ μ : Measure (OneParticle d), μ univ ≤ 1 → f μ = μ s)
    {A : Set (Measure (OneParticle d))} (hA : MeasurableSet A) :
    ∃ A', MeasurableSet[cylAlg ψ] A' ∧
      A ∩ {μ | μ univ ≤ 1} = A' ∩ {μ | μ univ ≤ 1} := by
  let S : MeasurableSpace (Measure (OneParticle d)) :=
    { MeasurableSet' := fun A => ∃ A', MeasurableSet[cylAlg ψ] A' ∧
        A ∩ {μ | μ univ ≤ 1} = A' ∩ {μ | μ univ ≤ 1}
      measurableSet_empty := ⟨∅, (cylAlg ψ).measurableSet_empty, rfl⟩
      measurableSet_compl := by
        rintro A ⟨A', hA', e⟩
        refine ⟨A'ᶜ, (cylAlg ψ).measurableSet_compl _ hA', ?_⟩
        ext μ
        have := Set.ext_iff.1 e μ
        simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq] at this ⊢
        tauto
      measurableSet_iUnion := by
        intro f hf
        choose F hF hFe using hf
        refine ⟨⋃ i, F i, (cylAlg ψ).measurableSet_iUnion _ hF, ?_⟩
        rw [iUnion_inter, iUnion_inter]
        exact iUnion_congr hFe }
  have hid : @Measurable _ _ S Measure.instMeasurableSpace
      (id : Measure (OneParticle d) → Measure (OneParticle d)) := by
    refine @Measure.measurable_of_measurable_coe _ _ _ S id fun s hs => ?_
    obtain ⟨f, hf, hfe⟩ := hgood s hs
    intro B hB
    refine ⟨f ⁻¹' B, hf hB, ?_⟩
    ext μ
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, id]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [hfe μ h2]; exact h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [← hfe μ h2]; exact h1, h2⟩
  exact hid hA

/-! ### 3. Finite cylinders -/

/-- For finitely many tests `φ`, the cylinder-weight inequalities give `∫_{π⁻¹B} H ≤ 0` for
every Borel `B ⊆ ℝⁿ`. -/
theorem setIntegral_preimage_nonpos {n : ℕ} (φ : Fin n → OneParticle d → ℝ)
    (hφ : ∀ i, CcNonneg (φ i) ∧ ContDiff ℝ ∞ (φ i))
    {Θ : Measure (Measure (OneParticle d))} {H : Measure (OneParticle d) → ℝ}
    (hH : Integrable H Θ)
    (hcyl : ∀ Φ : (Fin n → ℝ) → ℝ, CylWeightData φ Φ → ∫ μ, cylW φ Φ μ * H μ ∂Θ ≤ 0)
    {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) :
    ∫ μ in (fun μ : Measure (OneParticle d) => fun i => tagPairing μ (φ i)) ⁻¹' B, H μ ∂Θ
      ≤ 0 := by
  set π : Measure (OneParticle d) → (Fin n → ℝ) := fun μ i => tagPairing μ (φ i) with hπdef
  have hπ : Measurable π :=
    measurable_pi_lambda _ fun i => measurable_tagPairing _ (hφ i).1.1.measurable
  have hopen : ∀ U, IsOpen U → ∫ μ in π ⁻¹' U, H μ ∂Θ ≤ 0 := by
    intro U hU
    obtain ⟨g, hgc, hg01, -, -, hgl⟩ := exists_smooth_approx hU
    have hlim : Tendsto (fun m => ∫ μ, g m (π μ) * H μ ∂Θ) atTop
        (𝓝 (∫ μ, U.indicator 1 (π μ) * H μ ∂Θ)) := by
      refine tendsto_integral_of_dominated_convergence (fun μ => ‖H μ‖)
        (fun m => ((hgc m).continuous.measurable.comp hπ).aestronglyMeasurable.mul hH.1)
        hH.norm (fun m => Eventually.of_forall fun μ => ?_)
        (Eventually.of_forall fun μ => (hgl (π μ)).mul_const _)
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hg01 m (π μ)]
    have hle : ∀ m, ∫ μ, g m (π μ) * H μ ∂Θ ≤ 0 := fun m =>
      hcyl (g m) ⟨hφ, hgc m, ⟨1, fun y => by rw [abs_le]; constructor <;> linarith [hg01 m y]⟩,
        fun y => (hg01 m y).1⟩
    have h := le_of_tendsto' hlim hle
    have e : (fun μ => U.indicator 1 (π μ) * H μ) = (π ⁻¹' U).indicator H := by
      funext μ
      by_cases hμ : π μ ∈ U
      · rw [indicator_of_mem hμ, indicator_of_mem (show μ ∈ π ⁻¹' U from hμ), Pi.one_apply,
          one_mul]
      · rw [indicator_of_notMem hμ, indicator_of_notMem (show μ ∉ π ⁻¹' U from hμ), zero_mul]
    rwa [e, integral_indicator (hπ hU.measurableSet)] at h
  set Pp := (Θ.withDensity fun μ => ENNReal.ofReal (H μ)).map π with hPp
  set Pn := (Θ.withDensity fun μ => ENNReal.ofReal (-H μ)).map π with hPn
  have : IsFiniteMeasure (Θ.withDensity fun μ => ENNReal.ofReal (H μ)) :=
    isFiniteMeasure_withDensity_ofReal hH.2
  have : IsFiniteMeasure (Θ.withDensity fun μ => ENNReal.ofReal (-H μ)) :=
    isFiniteMeasure_withDensity_ofReal hH.neg.2
  have : IsFiniteMeasure Pp := by rw [hPp]; infer_instance
  have : IsFiniteMeasure Pn := by rw [hPn]; infer_instance
  have hrep : ∀ C, MeasurableSet C →
      ∫ μ in π ⁻¹' C, H μ ∂Θ = (Pp C).toReal - (Pn C).toReal := by
    intro C hC
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hH.restrict, hPp, hPn,
      Measure.map_apply hπ hC, Measure.map_apply hπ hC, withDensity_apply _ (hπ hC),
      withDensity_apply _ (hπ hC)]
  have hPU : ∀ U, IsOpen U → Pp U ≤ Pn U := fun U hU => by
    have := hopen U hU
    rw [hrep U hU.measurableSet, sub_nonpos] at this
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 this
  have hPB : Pp B ≤ Pn B := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨U, hBU, hUo, hU⟩ := Set.exists_isOpen_lt_of_lt B (Pn B + ε)
      (ENNReal.lt_add_right (measure_ne_top _ _) (by exact_mod_cast hε.ne'))
    exact (measure_mono hBU).trans ((hPU U hUo).trans hU.le)
  rw [hrep B hB, sub_nonpos]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hPB

/-! ### 4. Lévy upward and the localization -/

lemma condExp_nonpos_of {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m0) {f : Ω → ℝ} (hf : Integrable f μ)
    (h : ∀ A, MeasurableSet[m] A → ∫ x in A, f x ∂μ ≤ 0) : μ[f|m] ≤ᵐ[μ] 0 := by
  have hint : Integrable (μ[f|m]) (μ.trim hm) :=
    integrable_condExp.trim hm stronglyMeasurable_condExp
  refine ae_le_of_ae_le_trim (hm := hm) ?_
  refine ae_le_of_forall_setIntegral_le hint (integrable_zero _ _ _) fun A hA _ => ?_
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hA, setIntegral_condExp hm hf hA]
  simpa using h A hA

/-- **LD4-Loc** (`LD4LocalizeStep`). -/
theorem ld4Localize : LD4LocalizeStep := by
  intro d Θ hΘ hM H hH hcyl
  obtain ⟨ψ, hψ, hgood⟩ := exists_test_family (d := d)
  let π : ∀ n : ℕ, Measure (OneParticle d) → (Fin n → ℝ) := fun n μ i => tagPairing μ (ψ i)
  have hπ : ∀ n, Measurable (π n) := fun n =>
    measurable_pi_lambda _ fun i => measurable_tagPairing _ (hψ i).1.1.measurable
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Measure (OneParticle d))) :=
    { seq := fun n => MeasurableSpace.comap (π n) inferInstance
      mono' := by
        intro n m hnm
        have : π n = (fun y : Fin m → ℝ => fun i : Fin n => y (Fin.castLE hnm i)) ∘ π m := rfl
        simp only
        rw [this, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (measurable_pi_lambda _ fun i => measurable_pi_apply _).comap_le
      le' := fun n => (hπ n).comap_le }
  have hlev : ∀ n, Θ[H|ℱ n] ≤ᵐ[Θ] 0 := fun n => by
    refine condExp_nonpos_of (ℱ.le n) hH fun A hA => ?_
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
    exact setIntegral_preimage_nonpos (fun i : Fin n => ψ i) (fun i => hψ i) hH
      (fun Φ hΦ => hcyl n _ Φ hΦ) hB
  have hinf : Θ[H|⨆ n, ℱ n] ≤ᵐ[Θ] 0 := by
    filter_upwards [tendsto_ae_condExp (μ := Θ) (ℱ := ℱ) H, ae_all_iff.2 hlev] with μ h1 h2
    exact le_of_tendsto' h1 h2
  have hle : (⨆ n, ℱ n) ≤ (inferInstance : MeasurableSpace (Measure (OneParticle d))) :=
    iSup_le ℱ.le
  have hcylle : cylAlg ψ ≤ ⨆ n, ℱ n := by
    refine iSup_le fun k => ?_
    have hk : Measurable[ℱ (k + 1)] fun μ : Measure (OneParticle d) => tagPairing μ (ψ k) :=
      (measurable_pi_apply (⟨k, k.lt_succ_self⟩ : Fin (k + 1))).comp (comap_measurable (π (k + 1)))
    exact hk.comap_le.trans (le_iSup (fun n => (ℱ n : MeasurableSpace _)) (k + 1))
  have hset : ∀ A, MeasurableSet A → ∫ μ in A, H μ ∂Θ ≤ 0 := by
    intro A hA
    obtain ⟨A', hA', e⟩ := exists_cylAlg_set hgood hA
    have hA'' : MeasurableSet[⨆ n, ℱ n] A' := hcylle _ hA'
    have hae : A =ᵐ[Θ] A' := by
      filter_upwards [hM] with μ hμ
      have := Set.ext_iff.1 e μ
      simp only [mem_inter_iff, mem_ofPred_eq] at this
      exact propext ⟨fun h => (this.1 ⟨h, hμ⟩).1, fun h => (this.2 ⟨h, hμ⟩).1⟩
    rw [setIntegral_congr_set hae, ← setIntegral_condExp hle hH hA'']
    exact integral_nonpos_of_ae (ae_restrict_of_ae hinf)
  have := ae_le_of_forall_setIntegral_le hH (integrable_zero _ _ Θ) fun A hA _ => by
    simpa using hset A hA
  filter_upwards [this] with μ hμ
  exact hμ

end RieszPoincare.Providers.LD4Loc
