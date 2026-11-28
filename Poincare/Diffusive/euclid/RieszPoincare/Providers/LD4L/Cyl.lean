import RieszPoincare.Providers.LD4L.Steps

set_option autoImplicit false

/-!
# Cylinder functionals on sub-probability profiles (E-67, lane L-a)

* `capM μ = μ` if `μ(ℝ^d) ≤ 1`, else `0`; it is Giry-measurable, so it defines a finite kernel
  `capK`, and `μ ↦ ∫ f d(capM μ)`, `μ ↦ ∫ F d(capM μ ⊗ capM μ)` are strongly measurable
  (`StronglyMeasurable.integral_kernel_prod_right'`).  On the `Θ`-full set `{μ(ℝ^d) ≤ 1}` this
  gives Giry measurability without any junk value.
* `tagMeasure` is measurable in the configuration; `∫ F d(μ̃⊗μ̃)` is the normalized double sum.
* `IsCyl F`: `F μ = Ψ(⟨μ,φ₁⟩,…)` on `{μ(ℝ^d) ≤ 1}`, `φᵢ ∈ C_c^+`, `Ψ` continuous (any finite
  index type).  Closed under continuous binary operations; contains cylinder weights and
  `μ ↦ ∫ψ dμ`, `ψ ∈ C_c`.  `IsCyl.tendsto`: such functionals pass to every `CylLawLimit`
  (clamp `Ψ` to the box `∏[0, ‖φᵢ‖∞]`, which contains all pairings of sub-probability measures).
* `UCyl F`: uniform limits of `IsCyl` functionals on `{μ(ℝ^d) ≤ 1}`; `UCyl.tendsto`.

*Copy-adaptation record.* `prod_tagMeasure` and `integral_prod_tagMeasure` are adapted from
`RieszPoincare/Providers/EuclidLimFirst/Basic.lean` (same root, sha256
`eb7066f3b9d5db96e445cecfbceadb196912c581eab7e285d714a8f26c4ae431`), lemmas `prod_empiricalProb` and
`integral_prod_empirical`, with the substitutions `empiricalProb X ↦ tagMeasure X`,
`ParticlePosition X i ↦ tagPos X hN i`, `empiricalProb_coe hN ↦ tagMeasure_eq_sum hN`.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ContDiff ENNReal BoundedContinuousFunction

namespace RieszPoincare.Providers.LD4L

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.BPLimit RieszPoincare.Providers.LD4
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidLimFirst

variable {d : ℕ}

/-! ### Capped measures -/

/-- `μ` if `μ(ℝ^d) ≤ 1`, else `0`. -/
noncomputable def capM (μ : Measure (OneParticle d)) : Measure (OneParticle d) :=
  if μ Set.univ ≤ 1 then μ else 0

theorem capM_of_le {μ : Measure (OneParticle d)} (h : μ Set.univ ≤ 1) : capM μ = μ := if_pos h

theorem capM_univ_le (μ : Measure (OneParticle d)) : capM μ Set.univ ≤ 1 := by
  unfold capM
  split_ifs with h
  · exact h
  · simp

instance (μ : Measure (OneParticle d)) : IsFiniteMeasure (capM μ) :=
  ⟨(capM_univ_le μ).trans_lt ENNReal.one_lt_top⟩

theorem measurable_capM : Measurable (capM (d := d)) :=
  Measurable.ite (measurableSet_le (Measure.measurable_coe MeasurableSet.univ) measurable_const)
    measurable_id measurable_const

/-- The kernel `μ ↦ capM μ`. -/
noncomputable def capK : Kernel (Measure (OneParticle d)) (OneParticle d) :=
  ⟨capM, measurable_capM⟩

instance : IsFiniteKernel (capK (d := d)) :=
  ⟨⟨1, ENNReal.one_lt_top, fun μ => capM_univ_le μ⟩⟩

theorem capK_apply (μ : Measure (OneParticle d)) : capK μ = capM μ := rfl

theorem stronglyMeasurable_integral_capM {f : OneParticle d → ℝ} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun μ : Measure (OneParticle d) => ∫ x, f x ∂(capM μ) :=
  (hf.comp_measurable measurable_snd).integral_kernel_prod_right' (κ := capK)

theorem stronglyMeasurable_integral_prod_capM {f : OneParticle d × OneParticle d → ℝ}
    (hf : StronglyMeasurable f) :
    StronglyMeasurable fun μ : Measure (OneParticle d) =>
      ∫ p, f p ∂((capM μ).prod (capM μ)) := by
  have := (hf.comp_measurable measurable_snd).integral_kernel_prod_right'
    (κ := capK ×ₖ capK)
  simpa only [Kernel.prod_apply, capK_apply, Function.comp_apply] using this

/-! ### The tag-centred empirical measure -/

/-- `xⱼ − x₁` (tag = label `0`). -/
noncomputable def tagPos {N : ℕ} (X : ParticleConfig d N) (hN : 0 < N) (j : Fin N) :
    OneParticle d :=
  ParticlePosition X j - ParticlePosition X ⟨0, hN⟩

theorem continuous_tagPos {N : ℕ} (hN : 0 < N) (j : Fin N) :
    Continuous fun X : ParticleConfig d N => tagPos X hN j :=
  (RieszPoincare.WholeTail.contDiff_particlePosition j).continuous.sub
    (RieszPoincare.WholeTail.contDiff_particlePosition _).continuous

theorem tagMeasure_eq_sum {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N) :
    tagMeasure X = ∑ j : Fin N, ((N : ℝ≥0∞)⁻¹ • Measure.dirac (tagPos X hN j)) := by
  rw [tagMeasure, dif_pos hN, Finset.smul_sum]
  rfl

theorem measurable_tagMeasure {N : ℕ} :
    Measurable fun X : ParticleConfig d N => tagMeasure X := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    have : (fun X : ParticleConfig d 0 => tagMeasure X) = fun _ => 0 := by
      funext X; simp [tagMeasure]
    rw [this]; exact measurable_const
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [tagMeasure_eq_sum hN, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  refine Finset.measurable_sum _ fun j _ => Measurable.const_mul ?_ _
  exact (measurable_one.indicator hA).comp (continuous_tagPos hN j).measurable

theorem prod_tagMeasure {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N) :
    (tagMeasure X).prod (tagMeasure X)
      = ∑ i : Fin N, ∑ j : Fin N, (((N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) •
          Measure.dirac (tagPos X hN i, tagPos X hN j)) := by
  rw [tagMeasure_eq_sum hN, ← Measure.sum_fintype, Measure.prod_sum, Measure.sum_fintype,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.dirac_prod_dirac, smul_smul]

theorem integral_prod_tagMeasure {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N)
    (F : OneParticle d × OneParticle d → ℝ) :
    ∫ p, F p ∂((tagMeasure X).prod (tagMeasure X)) =
      ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, F (tagPos X hN i, tagPos X hN j) := by
  have hNt : (N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast hN.ne'))
      (ENNReal.inv_ne_top.2 (by exact_mod_cast hN.ne'))
  have hint : ∀ (i j : Fin N), Integrable F (((N : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) •
      Measure.dirac (tagPos X hN i, tagPos X hN j)) :=
    fun i j => (integrable_dirac (by simp)).smul_measure hNt
  rw [prod_tagMeasure hN, integral_finsetSum_measure (fun i _ =>
    integrable_finsetSum_measure.2 fun j _ => hint i j)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure (fun j _ => hint i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  ring

/-! ### Pairings -/

theorem tagPairing_eq_integral {μ : Measure (OneParticle d)} {φ : OneParticle d → ℝ}
    (hφ : CcNonneg φ) : tagPairing μ φ = ∫ x, φ x ∂μ :=
  (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hφ.2.2)
    hφ.1.aestronglyMeasurable).symm

/-- A nonnegative bound `B` of a `C_c^+` test bounds its pairings with sub-probability measures. -/
theorem tagPairing_mem_Icc {μ : Measure (OneParticle d)} (hμ : μ Set.univ ≤ 1)
    {φ : OneParticle d → ℝ} (_hφ : CcNonneg φ) {B : ℝ} (hB : ∀ x, φ x ≤ B) (hB0 : 0 ≤ B) :
    tagPairing μ φ ∈ Set.Icc 0 B := by
  refine ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hB0 ?_⟩
  calc ∫⁻ x, ENNReal.ofReal (φ x) ∂μ ≤ ∫⁻ _, ENNReal.ofReal B ∂μ :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hB x)
    _ = ENNReal.ofReal B * μ Set.univ := lintegral_const _
    _ ≤ ENNReal.ofReal B * 1 := by gcongr
    _ = ENNReal.ofReal B := mul_one _

theorem exists_bound_ccNonneg {φ : OneParticle d → ℝ} (hφ : CcNonneg φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, φ x ≤ B := by
  obtain ⟨B, hB⟩ := hφ.1.bounded_above_of_compact_support hφ.2.1
  exact ⟨max B 0, le_max_right _ _, fun x =>
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (hB x).trans (le_max_left _ _))⟩

/-! ### Cylinder functionals -/

/-- `F μ = Ψ(⟨μ,φᵢ⟩)ᵢ` on sub-probability measures, `φᵢ ∈ C_c^+`, `Ψ` continuous. -/
def IsCyl (F : Measure (OneParticle d) → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (φ : ι → OneParticle d → ℝ) (Ψ : (ι → ℝ) → ℝ),
    (∀ i, CcNonneg (φ i)) ∧ Continuous Ψ ∧
    ∀ μ : Measure (OneParticle d), μ Set.univ ≤ 1 → F μ = Ψ fun i => tagPairing μ (φ i)

theorem IsCyl.congr {F G : Measure (OneParticle d) → ℝ} (hG : IsCyl G)
    (h : ∀ μ : Measure (OneParticle d), μ Set.univ ≤ 1 → F μ = G μ) : IsCyl F := by
  obtain ⟨ι, _, φ, Ψ, hφ, hΨ, hG⟩ := hG
  exact ⟨ι, inferInstance, φ, Ψ, hφ, hΨ, fun μ hμ => (h μ hμ).trans (hG μ hμ)⟩

theorem isCyl_const (c : ℝ) : IsCyl (d := d) fun _ => c :=
  ⟨Empty, inferInstance, fun _ _ => 0, fun _ => c, fun i => i.elim, continuous_const,
    fun _ _ => rfl⟩

theorem isCyl_pairing {φ : OneParticle d → ℝ} (hφ : CcNonneg φ) :
    IsCyl fun μ => tagPairing μ φ :=
  ⟨Unit, inferInstance, fun _ => φ, fun z => z (), fun _ => hφ, continuous_apply _,
    fun _ _ => rfl⟩

theorem IsCyl.comp₂ {F G : Measure (OneParticle d) → ℝ} (hF : IsCyl F) (hG : IsCyl G)
    (op : ℝ → ℝ → ℝ) (hop : Continuous fun q : ℝ × ℝ => op q.1 q.2) :
    IsCyl fun μ => op (F μ) (G μ) := by
  obtain ⟨ι, _, φ, Ψ, hφ, hΨ, hF⟩ := hF
  obtain ⟨κ, _, φ', Ψ', hφ', hΨ', hG⟩ := hG
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim φ φ',
    fun z => op (Ψ fun i => z (Sum.inl i)) (Ψ' fun j => z (Sum.inr j)), ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact hφ i
    · exact hφ' j
  · have h1 : Continuous fun z : ι ⊕ κ → ℝ => Ψ fun i => z (Sum.inl i) :=
      hΨ.comp (continuous_pi fun i => continuous_apply _)
    have h2 : Continuous fun z : ι ⊕ κ → ℝ => Ψ' fun j => z (Sum.inr j) :=
      hΨ'.comp (continuous_pi fun j => continuous_apply _)
    exact hop.comp (h1.prodMk h2)
  · intro μ hμ
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hF μ hμ, hG μ hμ]

theorem IsCyl.add {F G : Measure (OneParticle d) → ℝ} (hF : IsCyl F) (hG : IsCyl G) :
    IsCyl fun μ => F μ + G μ :=
  hF.comp₂ hG (· + ·) (by fun_prop)

theorem IsCyl.sub {F G : Measure (OneParticle d) → ℝ} (hF : IsCyl F) (hG : IsCyl G) :
    IsCyl fun μ => F μ - G μ :=
  hF.comp₂ hG (· - ·) (by fun_prop)

theorem IsCyl.mul {F G : Measure (OneParticle d) → ℝ} (hF : IsCyl F) (hG : IsCyl G) :
    IsCyl fun μ => F μ * G μ :=
  hF.comp₂ hG (· * ·) (by fun_prop)

theorem IsCyl.const_mul {F : Measure (OneParticle d) → ℝ} (hF : IsCyl F) (c : ℝ) :
    IsCyl fun μ => c * F μ :=
  (isCyl_const c).mul hF

theorem isCyl_sum {ι : Type} (s : Finset ι) {F : ι → Measure (OneParticle d) → ℝ}
    (hF : ∀ i ∈ s, IsCyl (F i)) : IsCyl fun μ => ∑ i ∈ s, F i μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCyl_const (d := d) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem isCyl_cylW {n : ℕ} {φ : Fin n → OneParticle d → ℝ} {Φ : (Fin n → ℝ) → ℝ}
    (hΦ : CylWeightData φ Φ) : IsCyl (cylW φ Φ) :=
  ⟨Fin n, inferInstance, φ, Φ, fun i => (hΦ.1 i).1, hΦ.2.1.continuous, fun _ _ => rfl⟩

/-- `μ ↦ ∫ψ dμ` for `ψ ∈ C_c` (`ψ = ψ⁺ − ψ⁻`). -/
theorem isCyl_integral {ψ : OneParticle d → ℝ} (hψc : Continuous ψ) (hψ : HasCompactSupport ψ) :
    IsCyl fun μ => ∫ x, ψ x ∂μ := by
  have hp : CcNonneg fun x => max (ψ x) 0 :=
    ⟨by fun_prop, hψ.comp_left (g := fun y : ℝ => max y 0) (by simp), fun x => le_max_right _ _⟩
  have hm : CcNonneg fun x => max (-ψ x) 0 :=
    ⟨by fun_prop, hψ.comp_left (g := fun y : ℝ => max (-y) 0) (by simp),
      fun x => le_max_right _ _⟩
  refine ((isCyl_pairing hp).sub (isCyl_pairing hm)).congr fun μ hμ => ?_
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  rw [tagPairing_eq_integral hp, tagPairing_eq_integral hm, ← integral_sub
    (hp.1.integrable_of_hasCompactSupport hp.2.1) (hm.1.integrable_of_hasCompactSupport hm.2.1)]
  congr 1; funext x
  rcases le_total 0 (ψ x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-! ### Measurability, boundedness, integrability along a measurable profile map -/

section Along

variable {α : Type*} [MeasurableSpace α] {m : Measure α} {ι' : α → Measure (OneParticle d)}

theorem IsCyl.exists_bound {F : Measure (OneParticle d) → ℝ} (hF : IsCyl F) :
    ∃ M : ℝ, ∀ μ : Measure (OneParticle d), μ Set.univ ≤ 1 → |F μ| ≤ M := by
  obtain ⟨ι, _, φ, Ψ, hφ, hΨ, hF⟩ := hF
  choose B hB0 hB using fun i => exists_bound_ccNonneg (hφ i)
  have hK : IsCompact (Set.univ.pi fun i => Set.Icc (0 : ℝ) (B i)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hΨ.continuousOn
  refine ⟨M, fun μ hμ => ?_⟩
  rw [hF μ hμ, ← Real.norm_eq_abs]
  exact hM _ fun i _ => tagPairing_mem_Icc hμ (hφ i) (hB i) (hB0 i)

theorem IsCyl.aestronglyMeasurable {F : Measure (OneParticle d) → ℝ} (hF : IsCyl F)
    (hι : Measurable ι') (hmass : ∀ᵐ a ∂m, ι' a Set.univ ≤ 1) :
    AEStronglyMeasurable (fun a => F (ι' a)) m := by
  obtain ⟨ι, _, φ, Ψ, hφ, hΨ, hF⟩ := hF
  have hmeas : Measurable fun a => Ψ fun i => tagPairing (ι' a) (φ i) :=
    hΨ.measurable.comp (measurable_pi_lambda _ fun i =>
      (measurable_tagPairing _ (hφ i).1.measurable).comp hι)
  exact hmeas.aestronglyMeasurable.congr (hmass.mono fun a ha => (hF _ ha).symm)

theorem IsCyl.integrable [IsFiniteMeasure m] {F : Measure (OneParticle d) → ℝ} (hF : IsCyl F)
    (hι : Measurable ι') (hmass : ∀ᵐ a ∂m, ι' a Set.univ ≤ 1) :
    Integrable (fun a => F (ι' a)) m := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  exact Integrable.of_bound (hF.aestronglyMeasurable hι hmass) M
    (hmass.mono fun a ha => by rw [Real.norm_eq_abs]; exact hM _ ha)

/-- Uniform limits of cylinder functionals on sub-probability measures. -/
def UCyl (F : Measure (OneParticle d) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ G, IsCyl G ∧ ∀ μ : Measure (OneParticle d), μ Set.univ ≤ 1 →
    |F μ - G μ| ≤ ε

theorem IsCyl.ucyl {F : Measure (OneParticle d) → ℝ} (hF : IsCyl F) : UCyl F :=
  fun ε hε => ⟨F, hF, fun μ _ => by simp [hε.le]⟩

theorem UCyl.add {F G : Measure (OneParticle d) → ℝ} (hF : UCyl F) (hG : UCyl G) :
    UCyl fun μ => F μ + G μ := by
  intro ε hε
  obtain ⟨F', hF', hFF⟩ := hF (ε / 2) (by positivity)
  obtain ⟨G', hG', hGG⟩ := hG (ε / 2) (by positivity)
  refine ⟨_, hF'.add hG', fun μ hμ => ?_⟩
  have h1 := hFF μ hμ; have h2 := hGG μ hμ
  calc |F μ + G μ - (F' μ + G' μ)| = |(F μ - F' μ) + (G μ - G' μ)| := by ring_nf
    _ ≤ |F μ - F' μ| + |G μ - G' μ| := abs_add_le _ _
    _ ≤ ε := by linarith

theorem UCyl.const_mul {F : Measure (OneParticle d) → ℝ} (hF : UCyl F) (c : ℝ) :
    UCyl fun μ => c * F μ := by
  intro ε hε
  obtain ⟨F', hF', hFF⟩ := hF (ε / (|c| + 1)) (by positivity)
  refine ⟨_, hF'.const_mul c, fun μ hμ => ?_⟩
  rw [← mul_sub, abs_mul]
  calc |c| * |F μ - F' μ| ≤ |c| * (ε / (|c| + 1)) :=
        mul_le_mul_of_nonneg_left (hFF μ hμ) (abs_nonneg c)
    _ ≤ (|c| + 1) * (ε / (|c| + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε := by field_simp

theorem UCyl.aestronglyMeasurable {F : Measure (OneParticle d) → ℝ} (hF : UCyl F)
    (hι : Measurable ι') (hmass : ∀ᵐ a ∂m, ι' a Set.univ ≤ 1) :
    AEStronglyMeasurable (fun a => F (ι' a)) m := by
  choose G hG hGF using fun k : ℕ => hF (1 / ((k : ℝ) + 1)) (by positivity)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (hG k).aestronglyMeasurable hι hmass) ?_
  filter_upwards [hmass] with a ha
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Real.norm_eq_abs, abs_sub_comm]; exact hGF k _ ha

theorem UCyl.exists_bound {F : Measure (OneParticle d) → ℝ} (hF : UCyl F) :
    ∃ M : ℝ, ∀ μ : Measure (OneParticle d), μ Set.univ ≤ 1 → |F μ| ≤ M := by
  obtain ⟨G, hG, hGF⟩ := hF 1 one_pos
  obtain ⟨M, hM⟩ := hG.exists_bound
  refine ⟨M + 1, fun μ hμ => ?_⟩
  have h1 := hGF μ hμ; have h2 := hM μ hμ
  calc |F μ| = |(F μ - G μ) + G μ| := by ring_nf
    _ ≤ |F μ - G μ| + |G μ| := abs_add_le _ _
    _ ≤ M + 1 := by linarith

theorem UCyl.integrable [IsFiniteMeasure m] {F : Measure (OneParticle d) → ℝ} (hF : UCyl F)
    (hι : Measurable ι') (hmass : ∀ᵐ a ∂m, ι' a Set.univ ≤ 1) :
    Integrable (fun a => F (ι' a)) m := by
  obtain ⟨M, hM⟩ := hF.exists_bound
  exact Integrable.of_bound (hF.aestronglyMeasurable hι hmass) M
    (hmass.mono fun a ha => by rw [Real.norm_eq_abs]; exact hM _ ha)

theorem abs_integral_sub_le [IsProbabilityMeasure m] {F G : Measure (OneParticle d) → ℝ}
    (hF : UCyl F) (hG : IsCyl G) (hι : Measurable ι') (hmass : ∀ᵐ a ∂m, ι' a Set.univ ≤ 1)
    {ε : ℝ} (hFG : ∀ μ : Measure (OneParticle d), μ Set.univ ≤ 1 → |F μ - G μ| ≤ ε) :
    |(∫ a, F (ι' a) ∂m) - ∫ a, G (ι' a) ∂m| ≤ ε := by
  rw [← integral_sub (hF.integrable hι hmass) (hG.integrable hι hmass), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε)
    (hmass.mono fun a ha => by rw [Real.norm_eq_abs]; exact hFG _ ha)).trans ?_
  simp

end Along

/-! ### Passage to cylinder law limits -/

section Limit

variable {N : ℕ → ℕ} {ν : ∀ k, Measure (ParticleConfig d (N k))}
  {Θ : Measure (Measure (OneParticle d))}

theorem IsCyl.tendsto (hmass : ∀ᵐ μ ∂Θ, μ Set.univ ≤ 1)
    (hlim : CylLawLimit ν Θ) {F : Measure (OneParticle d) → ℝ} (hF : IsCyl F) :
    Tendsto (fun k => ∫ X, F (tagMeasure X) ∂(ν k)) atTop (𝓝 (∫ μ, F μ ∂Θ)) := by
  obtain ⟨ι, _, φ, Ψ, hφ, hΨ, hF⟩ := hF
  choose B hB0 hB using fun i => exists_bound_ccNonneg (hφ i)
  set e := Fintype.equivFin ι
  set n := Fintype.card ι
  have hK : IsCompact (Set.univ.pi fun i => Set.Icc (0 : ℝ) (B i)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hΨ.continuousOn
  set cl : (Fin n → ℝ) → (ι → ℝ) := fun w i => max 0 (min (B i) (w (e i))) with hcl
  have hclc : Continuous cl := continuous_pi fun i => by fun_prop
  have hclm : ∀ w, cl w ∈ Set.univ.pi fun i => Set.Icc (0 : ℝ) (B i) := fun w i _ =>
    ⟨le_max_left _ _, max_le (hB0 i) (min_le_left _ _)⟩
  set Ψc : (Fin n → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun w => Ψ (cl w)) (hΨ.comp hclc) M fun w => hM _ (hclm w)
  have hφ' : ∀ j, CcNonneg (φ (e.symm j)) := fun j => hφ _
  have key : ∀ μ : Measure (OneParticle d), μ Set.univ ≤ 1 →
      Ψc (fun j => tagPairing μ (φ (e.symm j))) = F μ := by
    intro μ hμ
    rw [hF μ hμ]
    simp only [Ψc, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    congr 1; funext i
    simp only [hcl, Equiv.symm_apply_apply]
    obtain ⟨h0, h1⟩ := tagPairing_mem_Icc hμ (hφ i) (hB i) (hB0 i)
    rw [min_eq_right h1, max_eq_right h0]
  have h := hlim n (fun j => φ (e.symm j)) hφ' Ψc
  refine (h.congr fun k => integral_congr_ae (ae_of_all _ fun X => ?_)).trans ?_
  · exact key _ (tagMeasure_univ_le X)
  · rw [integral_congr_ae (hmass.mono fun μ hμ => key μ hμ)]

theorem UCyl.tendsto (hν : ∀ k, IsProbabilityMeasure (ν k))
    [IsProbabilityMeasure Θ] (hmass : ∀ᵐ μ ∂Θ, μ Set.univ ≤ 1)
    (hlim : CylLawLimit ν Θ) {F : Measure (OneParticle d) → ℝ} (hF : UCyl F) :
    Tendsto (fun k => ∫ X, F (tagMeasure X) ∂(ν k)) atTop (𝓝 (∫ μ, F μ ∂Θ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨G, hG, hFG⟩ := hF (ε / 3) (by positivity)
  have hGt := hG.tendsto hmass hlim
  rw [Metric.tendsto_atTop] at hGt
  obtain ⟨K, hK⟩ := hGt (ε / 3) (by positivity)
  refine ⟨K, fun k hk => ?_⟩
  have h1 := abs_integral_sub_le (m := ν k) hF hG measurable_tagMeasure
    (ae_of_all _ fun X => tagMeasure_univ_le X) hFG
  have h2 := abs_integral_sub_le (m := Θ) (ι' := id) hF hG measurable_id hmass hFG
  have h3 := hK k hk
  rw [Real.dist_eq] at h3 ⊢
  simp only [id] at h2
  calc |(∫ X, F (tagMeasure X) ∂ν k) - ∫ μ, F μ ∂Θ|
      = |((∫ X, F (tagMeasure X) ∂ν k) - ∫ X, G (tagMeasure X) ∂ν k) +
          ((∫ X, G (tagMeasure X) ∂ν k) - ∫ μ, G μ ∂Θ) +
          ((∫ μ, G μ ∂Θ) - ∫ μ, F μ ∂Θ)| := by ring_nf
    _ ≤ _ := abs_add_three _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [abs_sub_comm (∫ μ, G μ ∂Θ)]; linarith
    _ = ε := by ring

end Limit

end RieszPoincare.Providers.LD4L
