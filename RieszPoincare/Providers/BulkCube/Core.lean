module

public import RieszPoincare.Providers.BulkCube.Chain

@[expose] public section

/-!
# Unit-scale core of `lem:periodic-bulk-cube` (rectangular extension, App. A, L4659–L4740)

After rescaling, the box is `Q^n`, `Q = ∏_a [0, L_a]`, `L_a ∈ [1/2, 1]`, the multiplier is
removed, and `0 ≤ A ≤ D`. With `w = e^{-H}` (the partition function cancels from both sides)
we prove `∫_{Q^n} (f - c)² w ≤ C ∫_{Q^n} |∇f|² w` for the anchor mean `c = ⨍_{Gset} f`,
with `C = C(n, d, s, D)` uniform in `L`, `A` and `f` (`core_unit`).

Route (L4700–L4740): integrate the displacement kernel `K_X` (`kern`); split
`(f(X) - c)² ≤ 2 (f(X) - f(X_{1/2}))² + 2 (f(X_{1/2}) - c)²`;
* first term (`T1_bound`): segment estimate, `w(X) ≤ C w(X_t)` (off the null collision set),
  Tonelli and the change of variables `Y = X_t` with Jacobian `(1-t)^{dn} ≥ 2^{-dn}`;
* second term (`T2_bound`): `w ≤ 1`, the change of variables `Y = (X+V)/2` at fixed `X`
  (Jacobian `2^{-dn}`: bounded endpoint density), the endpoints lie in `⋃_π Fpi L π`, and
  `chain_bound` on each piece.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace RieszPoincare.Providers.BulkCube

variable {n d : ℕ}

/-! ### Generic tools -/

/-- Affine change of variables for the lower Lebesgue integral. -/
lemma lintegral_affine {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℝ ι → ENNReal)
    (hψ : Measurable ψ) (a : EuclideanSpace ℝ ι) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ x, ψ (a + r • x) = ENNReal.ofReal |(r ^ Fintype.card ι)⁻¹| * ∫⁻ x, ψ x := by
  have h := lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (f := fun y => ψ (a + y)) (g := fun x => r • x) (hψ.comp (measurable_const_add a))
    (measurable_const_smul r)
  rw [Measure.map_addHaar_smul volume hr, lintegral_smul_measure, smul_eq_mul,
    lintegral_add_left_eq_self, finrank_euclideanSpace] at h
  exact h.symm

lemma ofReal_indicator {α : Type*} (S : Set α) (g : α → ℝ) (x : α) :
    ENNReal.ofReal (S.indicator g x) = S.indicator (fun y => ENNReal.ofReal (g y)) x := by
  by_cases h : x ∈ S <;> simp [h]

/-- Configurations with a collision form a null set. -/
lemma ae_collisionFree (hd : 1 ≤ d) :
    ∀ᵐ X : EuclideanSpace ℝ (Fin n × Fin d) ∂volume,
      ∀ i j : Fin n, i ≠ j → particle X i ≠ particle X j := by
  set a : Fin d := ⟨0, hd⟩
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun X h => absurd hij h
  set ℓ : EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] ℝ :=
    EuclideanSpace.proj (i, a) - EuclideanSpace.proj (j, a)
  have hker : LinearMap.ker (ℓ : EuclideanSpace ℝ (Fin n × Fin d) →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro htop
    set X0 : EuclideanSpace ℝ (Fin n × Fin d) :=
      WithLp.toLp 2 (fun p => if p = (i, a) then 1 else 0)
    have hX0 : X0 ∈ LinearMap.ker (ℓ : EuclideanSpace ℝ (Fin n × Fin d) →ₗ[ℝ] ℝ) :=
      htop ▸ Submodule.mem_top
    have hne : (j, a) ≠ (i, a) := fun h => hij (congrArg Prod.fst h).symm
    simp [ℓ, X0, hne] at hX0
  have hnull := Measure.addHaar_submodule volume _ hker
  refine measure_mono_null (fun X hX => ?_) hnull
  have hX' : particle X i = particle X j := by
    by_contra h; exact hX (fun _ => h)
  have h1 : X (i, a) = X (j, a) := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z a) hX'
    simpa using this
  simp [ℓ, h1]

/-! ### The box -/

lemma measurableSet_boxConfig (L : Fin d → ℝ) : MeasurableSet (boxConfig (n := n) 0 L) :=
  (isClosed_boxConfig L).measurableSet

lemma isCompact_boxConfig {L : Fin d → ℝ} (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1) :
    IsCompact (boxConfig (n := n) 0 L) :=
  isCompact_of_unit (isClosed_boxConfig L) fun _ hY p => box_unit hL hY p

lemma boxB_subset {L : Fin d → ℝ} (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1) :
    boxB n d ⊆ boxConfig 0 L := by
  intro V hV p
  obtain ⟨h1, h2⟩ := hV p
  obtain ⟨h3, _⟩ := hL p.2
  simp only [Pi.zero_apply, zero_add, mem_Icc]
  constructor <;> linarith

lemma volume_le_one {S : Set (EuclideanSpace ℝ (Fin n × Fin d))}
    (hS : ∀ Y ∈ S, ∀ p, Y p ∈ Icc (0 : ℝ) 1) : volume S ≤ 1 := by
  rw [← CubePoincare.volume_unitCube (ι := Fin n × Fin d)]
  exact measure_mono fun Y hY p => hS Y hY p

lemma segment_mem_box {L : Fin d → ℝ} (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1)
    {X V : EuclideanSpace ℝ (Fin n × Fin d)} (hX : X ∈ boxConfig 0 L) (hV : V ∈ boxB n d)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (1 - t) • X + t • V ∈ boxConfig 0 L :=
  convex_boxConfig L hX (boxB_subset hL hV) (by linarith) ht0 (by ring)

/-! ### The weighted energy -/

lemma measurable_weight (A s : ℝ) :
    Measurable fun Y : EuclideanSpace ℝ (Fin n × Fin d) => Real.exp (-rieszInteraction A s Y) :=
  (measurable_rieszInteraction A s).neg.exp

lemma continuous_normGradSq (f : EuclideanSpace ℝ (Fin n × Fin d) → ℝ) (hf : ContDiff ℝ 1 f) :
    Continuous fun Y => ‖gradient f Y‖ ^ 2 := by
  simp_rw [CubePoincare.norm_gradient_eq]
  exact ((hf.continuous_fderiv (by norm_num)).norm).pow 2

/-- A continuous function times the weight is integrable on the box. -/
lemma integrableOn_mul_weight {L : Fin d → ℝ} (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) (s : ℝ) {g : EuclideanSpace ℝ (Fin n × Fin d) → ℝ} (hg : Continuous g) :
    IntegrableOn (fun Y => g Y * Real.exp (-rieszInteraction A s Y)) (boxConfig 0 L) := by
  refine (hg.norm.continuousOn.integrableOn_compact (isCompact_boxConfig hL)).mono'
    (hg.measurable.mul (measurable_weight A s)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun Y => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (exp_neg_interaction_le_one hA s Y)

/-! ### Midpoint geometry -/

lemma mid_apply (X V : EuclideanSpace ℝ (Fin n × Fin d)) (p : Fin n × Fin d) :
    ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V) p = X p / 2 + V p / 2 := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The displaced endpoint `X_{1/2}` is `δ`-separated in every coordinate. -/
lemma mid_sep {X V : EuclideanSpace ℝ (Fin n × Fin d)} (hk : kern X V ≠ 0) (a : Fin d)
    {i j : Fin n} (hij : i ≠ j) :
    ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V) (i, a) + sepδ n ≤
        ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V) (j, a) ∨
      ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V) (j, a) + sepδ n ≤
        ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V) (i, a) := by
  obtain ⟨_, hord⟩ := kern_ne_zero_props hk
  simp only [mid_apply, sepδ]
  rcases lexBefore_total X a hij with hl | hl
  · have := hord a i j hl; have := lexBefore_le X a hl
    left; linarith
  · have := hord a j i hl; have := lexBefore_le X a hl
    right; linarith

lemma mid_mem_Fpi (hd : 2 ≤ d) {L : Fin d → ℝ} (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1)
    {X V : EuclideanSpace ℝ (Fin n × Fin d)} (hX : X ∈ boxConfig 0 L) (hk : kern X V ≠ 0) :
    ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V) ∈ ⋃ π : Equiv.Perm (Fin n), Fpi hd L π := by
  set M := (1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V
  have hV := (kern_ne_zero_props hk).1
  set π := Tuple.sort (fun i : Fin n => M (i, a0 hd))
  refine mem_iUnion.2 ⟨π, segment_mem_box hL hX hV (by norm_num) (by norm_num), fun k k' hkk' => ?_⟩
  have hmono : M (π k, a0 hd) ≤ M (π k', a0 hd) :=
    Tuple.monotone_sort (fun i : Fin n => M (i, a0 hd)) hkk'.le
  have hne : π k ≠ π k' := fun h => hkk'.ne (π.injective h)
  rcases mid_sep hk (a0 hd) hne with h | h
  · exact h
  · have := sepδ_pos n
    have h' : M (π k', a0 hd) + sepδ n ≤ M (π k, a0 hd) := h
    linarith

/-! ### First term -/

/-- Pointwise segment bound with the weight (L4693–L4700). -/
lemma seg_weight_le {A D s : ℝ} (hA : 0 ≤ A) (hAD : A ≤ D) (hs : 0 < s)
    {L : Fin d → ℝ} (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1)
    (f : EuclideanSpace ℝ (Fin n × Fin d) → ℝ) (hf : ContDiff ℝ 1 f)
    {X V : EuclideanSpace ℝ (Fin n × Fin d)} (hX : X ∈ boxConfig 0 L)
    (hXc : ∀ i j : Fin n, i ≠ j → particle X i ≠ particle X j) (hk : kern X V ≠ 0) :
    ENNReal.ofReal ((f X - f ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V)) ^ 2 *
        Real.exp (-rieszInteraction A s X)) ≤
      ENNReal.ofReal (1 / 2 * (Fintype.card (Fin n × Fin d) : ℝ) ^ 2 *
          Real.exp (D * n ^ 2 * (gam n / 2) ^ (-s))) *
        ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (‖gradient f ((1 - t) • X + t • V)‖ ^ 2 *
          Real.exp (-rieszInteraction A s ((1 - t) • X + t • V))) := by
  set N : ℝ := (Fintype.card (Fin n × Fin d) : ℝ)
  set CH := D * n ^ 2 * (gam n / 2) ^ (-s)
  set wX := Real.exp (-rieszInteraction A s X)
  have hV := (kern_ne_zero_props hk).1
  have hVX : ‖V - X‖ ≤ N := norm_sub_le_card
    (fun p => box_unit hL (boxB_subset hL hV) p) (fun p => box_unit hL hX p)
  have hpath : Continuous fun t : ℝ => (1 - t) • X + t • V := by fun_prop
  have hgc : Continuous fun t : ℝ => ‖gradient f ((1 - t) • X + t • V)‖ ^ 2 :=
    (continuous_normGradSq f hf).comp hpath
  have hseg := segment_sq_le f hf X V
  rw [intervalIntegral.integral_of_le (by norm_num)] at hseg
  have hwX : 0 ≤ wX := (Real.exp_pos _).le
  have hI : IntegrableOn (fun t : ℝ => ‖gradient f ((1 - t) • X + t • V)‖ ^ 2) (Ioc 0 (1 / 2)) :=
    (hgc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h1 : (f X - f ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V)) ^ 2 * wX ≤
      (1 / 2 * N ^ 2 * wX) * ∫ t in Ioc (0 : ℝ) (1 / 2),
        ‖gradient f ((1 - t) • X + t • V)‖ ^ 2 := by
    have hint0 : 0 ≤ ∫ t in Ioc (0 : ℝ) (1 / 2), ‖gradient f ((1 - t) • X + t • V)‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
    have hN2 : ‖V - X‖ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hVX 2
    calc _ ≤ (1 / 2 * ‖V - X‖ ^ 2 * ∫ t in Ioc (0 : ℝ) (1 / 2),
          ‖gradient f ((1 - t) • X + t • V)‖ ^ 2) * wX := mul_le_mul_of_nonneg_right hseg hwX
      _ ≤ (1 / 2 * N ^ 2 * ∫ t in Ioc (0 : ℝ) (1 / 2),
          ‖gradient f ((1 - t) • X + t • V)‖ ^ 2) * wX := by gcongr
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall fun _ => sq_nonneg _), ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcmp := interaction_segment_le hk hXc hA hAD hs (t := t) ht.1.le ht.2
  have hw : wX ≤ Real.exp CH * Real.exp (-rieszInteraction A s ((1 - t) • X + t • V)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hg0 : 0 ≤ ‖gradient f ((1 - t) • X + t • V)‖ ^ 2 := sq_nonneg _
  calc 1 / 2 * N ^ 2 * wX * ‖gradient f ((1 - t) • X + t • V)‖ ^ 2
      ≤ 1 / 2 * N ^ 2 * (Real.exp CH * Real.exp (-rieszInteraction A s ((1 - t) • X + t • V))) *
          ‖gradient f ((1 - t) • X + t • V)‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- Constant of the segment term. -/
noncomputable def segConst (n d : ℕ) (s D : ℝ) : ℝ :=
  1 / 2 * (Fintype.card (Fin n × Fin d) : ℝ) ^ 2 * Real.exp (D * n ^ 2 * (gam n / 2) ^ (-s))

lemma segConst_nonneg (n d : ℕ) (s D : ℝ) : 0 ≤ segConst n d s D := by
  unfold segConst; positivity

/-- **First term** (L4700–L4711): `∫ w(X) ∫ |f(X) - f(X_{1/2})|² K_X(dV) dX ≤ C ∫ |∇f|² w`. -/
lemma T1_bound (hd : 1 ≤ d) {A D s : ℝ} (hA : 0 ≤ A) (hAD : A ≤ D) (hs : 0 < s)
    {L : Fin d → ℝ} (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1)
    (f : EuclideanSpace ℝ (Fin n × Fin d) → ℝ) (hf : ContDiff ℝ 1 f) :
    ∫⁻ X in boxConfig 0 L, ∫⁻ V, kern X V *
        ENNReal.ofReal ((f X - f ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V)) ^ 2 *
          Real.exp (-rieszInteraction A s X)) ≤
      ENNReal.ofReal (segConst n d s D * (1 / 2) * 2 ^ Fintype.card (Fin n × Fin d) *
        ∫ Y in boxConfig 0 L, ‖gradient f Y‖ ^ 2 * Real.exp (-rieszInteraction A s Y)) := by
  set N := Fintype.card (Fin n × Fin d)
  set Q := boxConfig (n := n) 0 L
  set B := boxB n d
  set I := Ioc (0 : ℝ) (1 / 2)
  have hQm : MeasurableSet Q := measurableSet_boxConfig L
  set Gw : EuclideanSpace ℝ (Fin n × Fin d) → ℝ :=
    fun Y => ‖gradient f Y‖ ^ 2 * Real.exp (-rieszInteraction A s Y)
  have hGw : Measurable Gw := (continuous_normGradSq f hf).measurable.mul (measurable_weight A s)
  have hGw0 : ∀ Y, 0 ≤ Gw Y := fun Y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  set E := ∫ Y in Q, Gw Y
  have hE0 : 0 ≤ E := setIntegral_nonneg hQm fun Y _ => hGw0 Y
  set F : EuclideanSpace ℝ (Fin n × Fin d) → EuclideanSpace ℝ (Fin n × Fin d) → ℝ → ENNReal :=
    fun X V t => ENNReal.ofReal (Gw ((1 - t) • X + t • V))
  have hFm : Measurable fun q : (EuclideanSpace ℝ (Fin n × Fin d) ×
      EuclideanSpace ℝ (Fin n × Fin d)) × ℝ => F q.1.1 q.1.2 q.2 :=
    ENNReal.measurable_ofReal.comp (hGw.comp (by fun_prop : Continuous fun q :
      (EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin n × Fin d)) × ℝ =>
        (1 - q.2) • q.1.1 + q.2 • q.1.2).measurable)
  -- step 1: pointwise segment bound, off the null collision set
  have step1 : ∫⁻ X in Q, ∫⁻ V, kern X V *
        ENNReal.ofReal ((f X - f ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V)) ^ 2 *
          Real.exp (-rieszInteraction A s X)) ≤
      ∫⁻ X in Q, ∫⁻ V in B, ENNReal.ofReal (segConst n d s D) * ∫⁻ t in I, F X V t := by
    refine lintegral_mono_ae ((ae_restrict_iff' hQm).2 ((ae_collisionFree hd).mono
      fun X hXc hXQ => ?_))
    rw [← lintegral_indicator measurableSet_boxB]
    refine lintegral_mono fun V => ?_
    by_cases hk : kern X V = 0
    · rw [hk, zero_mul]; exact bot_le
    · rw [kern_eq_one_of_ne_zero hk, one_mul,
        indicator_of_mem (kern_ne_zero_props hk).1]
      exact seg_weight_le hA hAD hs hL f hf hXQ hXc hk
  refine step1.trans ?_
  -- step 2: constants out, Tonelli
  have e1 : ∀ X, ∫⁻ V in B, ENNReal.ofReal (segConst n d s D) * ∫⁻ t in I, F X V t =
      ENNReal.ofReal (segConst n d s D) * ∫⁻ t in I, ∫⁻ V in B, F X V t := by
    intro X
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact lintegral_lintegral_swap ((hFm.comp (measurable_const.prodMk measurable_fst
      |>.prodMk measurable_snd)).aemeasurable)
  simp_rw [e1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm2 : Measurable fun q : EuclideanSpace ℝ (Fin n × Fin d) × ℝ =>
      ∫⁻ V in B, F q.1 V q.2 :=
    (hFm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
      measurable_fst.snd)).lintegral_prod_right'
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  have e2 : ∀ t, ∫⁻ X in Q, ∫⁻ V in B, F X V t = ∫⁻ V in B, ∫⁻ X in Q, F X V t := by
    intro t
    exact lintegral_lintegral_swap ((hFm.comp ((measurable_fst.prodMk measurable_snd).prodMk
      measurable_const)).aemeasurable)
  simp_rw [e2]
  -- step 3: change of variables `Y = X_t`
  set cst := ENNReal.ofReal (2 ^ N) * ENNReal.ofReal E
  have hψ : Measurable fun Y => ENNReal.ofReal (Q.indicator Gw Y) :=
    ENNReal.measurable_ofReal.comp (hGw.indicator hQm)
  have hint : ∫⁻ Y, ENNReal.ofReal (Q.indicator Gw Y) = ENNReal.ofReal E := by
    simp_rw [ofReal_indicator]
    rw [lintegral_indicator hQm, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_mul_weight hL hA s (continuous_normGradSq f hf))
      (Filter.Eventually.of_forall fun Y => hGw0 Y)]
  have step3 : ∀ t ∈ I, ∀ V ∈ B, ∫⁻ X in Q, F X V t ≤ cst := by
    intro t ht V hV
    have h1 : ∫⁻ X in Q, F X V t = ∫⁻ X in Q, ENNReal.ofReal (Q.indicator Gw
        (t • V + (1 - t) • X)) := by
      refine setLIntegral_congr_fun hQm fun X hX => ?_
      simp only [F]
      have hm : t • V + (1 - t) • X ∈ Q := by
        rw [add_comm]; exact segment_mem_box hL hX hV ht.1.le (by linarith [ht.2])
      rw [indicator_of_mem hm, add_comm]
    have h1t : (1 - t) ≠ 0 := by linarith [ht.2]
    rw [h1]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_affine _ hψ (t • V) h1t, hint]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
    have hpos : 0 < 1 - t := by linarith [ht.2]
    rw [abs_of_pos (inv_pos.2 (pow_pos hpos N)), ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 hpos.le) (by
      rw [inv_le_comm₀ hpos (by norm_num)]; linarith [ht.2]) N
  -- step 4: integrate the constant
  have hB1 : volume B ≤ 1 := volume_le_one fun Y hY p => by
    obtain ⟨h1, h2⟩ := hY p; exact ⟨by linarith, by linarith⟩
  have step4 : ∫⁻ t in I, ∫⁻ V in B, ∫⁻ X in Q, F X V t ≤ cst * ENNReal.ofReal (1 / 2) := by
    calc ∫⁻ t in I, ∫⁻ V in B, ∫⁻ X in Q, F X V t ≤ ∫⁻ t in I, cst := by
          refine setLIntegral_mono measurable_const fun t ht => ?_
          calc ∫⁻ V in B, ∫⁻ X in Q, F X V t ≤ ∫⁻ V in B, cst :=
                setLIntegral_mono measurable_const fun V hV => step3 t ht V hV
            _ = cst * volume B := setLIntegral_const _ _
            _ ≤ cst * 1 := by gcongr
            _ = cst := mul_one _
      _ = cst * ENNReal.ofReal (1 / 2) := by
          rw [setLIntegral_const, Real.volume_Ioc]; norm_num
  calc ENNReal.ofReal (segConst n d s D) * ∫⁻ t in I, ∫⁻ V in B, ∫⁻ X in Q, F X V t
      ≤ ENNReal.ofReal (segConst n d s D) * (cst * ENNReal.ofReal (1 / 2)) :=
        mul_le_mul_of_nonneg_left step4 bot_le
    _ = _ := by
        simp only [cst]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (segConst_nonneg n d s D)]
        congr 1; ring

/-! ### Second term -/

lemma measurableSet_iUnion_Fpi (hd : 2 ≤ d) {L : Fin d → ℝ} (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1) :
    MeasurableSet (⋃ π : Equiv.Perm (Fin n), Fpi hd L π) :=
  MeasurableSet.iUnion fun π => (isCompact_Fpi hd hL π).measurableSet

/-- **Second term** (L4706–L4740): `w ≤ 1`, the endpoint `X_{1/2}` has density at most
`2^{dn}` times that of `K_X` (change of variables `Y = (X+V)/2` at fixed `X`), it lies in
`⋃_π Fpi L π`, and each piece is controlled by `chain_bound`. -/
lemma T2_bound (hd : 2 ≤ d) {L : Fin d → ℝ} (hL : ∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1)
    (f : EuclideanSpace ℝ (Fin n × Fin d) → ℝ) (hf : ContDiff ℝ 1 f) (c : ℝ)
    (K : Equiv.Perm (Fin n) → ℝ) (E : ℝ) (hK : ∀ π, ∫ Y in Fpi hd L π, (f Y - c) ^ 2 ≤ K π * E) :
    ∫⁻ X in boxConfig 0 L, ∫⁻ V, kern X V *
        ENNReal.ofReal ((f ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V) - c) ^ 2) ≤
      ENNReal.ofReal (2 ^ Fintype.card (Fin n × Fin d)) *
        ∑ π : Equiv.Perm (Fin n), ENNReal.ofReal (K π * E) := by
  set N := Fintype.card (Fin n × Fin d)
  set Q := boxConfig (n := n) 0 L
  set U := ⋃ π : Equiv.Perm (Fin n), Fpi hd L π
  have hQm : MeasurableSet Q := measurableSet_boxConfig L
  have hUm : MeasurableSet U := measurableSet_iUnion_Fpi hd hL
  have hfc : Continuous f := hf.continuous
  set Ψ : EuclideanSpace ℝ (Fin n × Fin d) → ENNReal :=
    U.indicator fun Y => ENNReal.ofReal ((f Y - c) ^ 2)
  have hΨ : Measurable Ψ :=
    (ENNReal.measurable_ofReal.comp ((hfc.sub continuous_const).pow 2).measurable).indicator hUm
  have step1 : ∫⁻ X in Q, ∫⁻ V, kern X V *
        ENNReal.ofReal ((f ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V) - c) ^ 2) ≤
      ∫⁻ X in Q, ∫⁻ V, Ψ ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V) := by
    refine setLIntegral_mono' hQm fun X hX => lintegral_mono fun V => ?_
    by_cases hk : kern X V = 0
    · rw [hk, zero_mul]; exact bot_le
    · rw [kern_eq_one_of_ne_zero hk, one_mul]
      simp only [Ψ]
      rw [indicator_of_mem (mid_mem_Fpi hd hL hX hk)]
  refine step1.trans ?_
  have e1 : ∀ X : EuclideanSpace ℝ (Fin n × Fin d),
      ∫⁻ V, Ψ ((1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V) = ENNReal.ofReal (2 ^ N) * ∫⁻ Y, Ψ Y := by
    intro X
    rw [lintegral_affine Ψ hΨ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    congr 2
    rw [← inv_pow, inv_div, div_one, abs_of_pos (by positivity)]
  simp_rw [e1]
  rw [setLIntegral_const]
  have hQ1 : volume Q ≤ 1 := volume_le_one fun Y hY p => box_unit hL hY p
  have hU : ∫⁻ Y, Ψ Y ≤ ∑ π : Equiv.Perm (Fin n), ENNReal.ofReal (K π * E) := by
    rw [lintegral_indicator hUm]
    refine (lintegral_iUnion_le _ _).trans ?_
    rw [tsum_fintype]
    refine Finset.sum_le_sum fun π _ => ?_
    have hI : IntegrableOn (fun Y => (f Y - c) ^ 2) (Fpi hd L π) :=
      ((hfc.sub continuous_const).pow 2).continuousOn.integrableOn_compact (isCompact_Fpi hd hL π)
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hK π)
  calc (ENNReal.ofReal (2 ^ N) * ∫⁻ Y, Ψ Y) * volume Q
      ≤ (ENNReal.ofReal (2 ^ N) * ∫⁻ Y, Ψ Y) * 1 := by gcongr
    _ = ENNReal.ofReal (2 ^ N) * ∫⁻ Y, Ψ Y := mul_one _
    _ ≤ _ := by gcongr

/-! ### The unit-scale core -/

/-- **Unit-scale core** of the rectangular extension (L4659–L4740): for `L_a ∈ [1/2, 1]`,
`0 ≤ A ≤ D` and `w = e^{-H}`, `∫_{Q^n} (f - c)² w ≤ C ∫_{Q^n} |∇f|² w` for a constant `c`
(the anchor mean), with `C` depending only on `n, d, s, D`. -/
theorem core_unit (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : Fin d → ℝ, (∀ a, 1 / 2 ≤ L a ∧ L a ≤ 1) → ∀ A : ℝ, 0 ≤ A →
      A ≤ D → ∀ f : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, ContDiff ℝ 1 f → ∃ c : ℝ,
      ∫ X in boxConfig 0 L, (f X - c) ^ 2 * Real.exp (-rieszInteraction A s X) ≤
        C * ∫ X in boxConfig 0 L, ‖gradient f X‖ ^ 2 * Real.exp (-rieszInteraction A s X) := by
  have hd1 : 1 ≤ d := by omega
  choose K hK0 hK using fun π : Equiv.Perm (Fin n) => chain_bound (n := n) hd hs D π
  set N := Fintype.card (Fin n × Fin d)
  set κ := volume (box0 n d)
  have hκ0 : κ ≠ 0 := volume_box0_pos.ne'
  have hκt : κ ≠ ⊤ := volume_box0_lt_top.ne
  set κr := κ.toReal
  have hκr : 0 < κr := ENNReal.toReal_pos hκ0 hκt
  set c1 := segConst n d s D * (1 / 2) * 2 ^ N
  set c2 := (2 : ℝ) ^ N * ∑ π, K π
  have hc1 : 0 ≤ c1 := by have := segConst_nonneg n d s D; positivity
  have hc2 : 0 ≤ c2 := by
    have : 0 ≤ ∑ π, K π := Finset.sum_nonneg fun π _ => hK0 π
    positivity
  refine ⟨(2 * c1 + 2 * c2) / κr, by positivity, ?_⟩
  intro L hL A hA hAD f hf
  refine ⟨⨍ Z in Gset hd, f Z, ?_⟩
  set c := ⨍ Z in Gset hd, f Z
  set Q := boxConfig (n := n) 0 L
  have hQm : MeasurableSet Q := measurableSet_boxConfig L
  have hfc : Continuous f := hf.continuous
  set w : EuclideanSpace ℝ (Fin n × Fin d) → ℝ := fun Y => Real.exp (-rieszInteraction A s Y)
  have hwm : Measurable w := measurable_weight A s
  set E := ∫ Y in Q, ‖gradient f Y‖ ^ 2 * w Y
  have hE0 : 0 ≤ E := setIntegral_nonneg hQm fun Y _ =>
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  set LHS := ∫ X in Q, (f X - c) ^ 2 * w X
  -- the split
  set M : EuclideanSpace ℝ (Fin n × Fin d) → EuclideanSpace ℝ (Fin n × Fin d) →
      EuclideanSpace ℝ (Fin n × Fin d) := fun X V => (1 - 1 / 2 : ℝ) • X + (1 / 2 : ℝ) • V
  have hMc : Continuous fun q : EuclideanSpace ℝ (Fin n × Fin d) ×
      EuclideanSpace ℝ (Fin n × Fin d) => M q.1 q.2 := by fun_prop
  set φ1 : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin n × Fin d) → ENNReal :=
    fun q => kern q.1 q.2 * ENNReal.ofReal ((f q.1 - f (M q.1 q.2)) ^ 2 * w q.1)
  set φ2 : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin n × Fin d) → ENNReal :=
    fun q => kern q.1 q.2 * ENNReal.ofReal ((f (M q.1 q.2) - c) ^ 2)
  have hφ1 : Measurable φ1 := measurable_kern.mul (ENNReal.measurable_ofReal.comp
    ((((hfc.comp continuous_fst).sub (hfc.comp hMc)).pow 2).measurable.mul
      (hwm.comp measurable_fst)))
  have hφ2 : Measurable φ2 := measurable_kern.mul (ENNReal.measurable_ofReal.comp
    (((hfc.comp hMc).sub continuous_const).pow 2).measurable)
  have hLHS : ENNReal.ofReal LHS = ∫⁻ X in Q, ENNReal.ofReal ((f X - c) ^ 2 * w X) :=
    ofReal_integral_eq_lintegral_ofReal
      (integrableOn_mul_weight hL hA s ((hfc.sub continuous_const).pow 2))
      (Filter.Eventually.of_forall fun X => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hsplit : κ * ENNReal.ofReal LHS ≤
      2 * (∫⁻ X in Q, ∫⁻ V, φ1 (X, V)) + 2 * ∫⁻ X in Q, ∫⁻ V, φ2 (X, V) := by
    rw [hLHS, ← lintegral_const_mul' _ _ hκt]
    have e : ∀ X, κ * ENNReal.ofReal ((f X - c) ^ 2 * w X) =
        ∫⁻ V, kern X V * ENNReal.ofReal ((f X - c) ^ 2 * w X) := by
      intro X
      have hm : Measurable fun V => kern X V :=
        measurable_kern.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_mul_const _ hm, lintegral_kern]
    simp_rw [e]
    have hpt : ∀ X V, kern X V * ENNReal.ofReal ((f X - c) ^ 2 * w X) ≤
        2 * φ1 (X, V) + 2 * φ2 (X, V) := by
      intro X V
      simp only [φ1, φ2]
      have hw0 : 0 ≤ w X := (Real.exp_pos _).le
      have hw1 : w X ≤ 1 := exp_neg_interaction_le_one hA s X
      have hreal : (f X - c) ^ 2 * w X ≤
          2 * ((f X - f (M X V)) ^ 2 * w X) + 2 * (f (M X V) - c) ^ 2 := by
        have h1 : (f X - c) ^ 2 ≤ 2 * (f X - f (M X V)) ^ 2 + 2 * (f (M X V) - c) ^ 2 := by
          nlinarith [sq_nonneg ((f X - f (M X V)) - (f (M X V) - c))]
        have h2 : (f (M X V) - c) ^ 2 * w X ≤ (f (M X V) - c) ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) hw1
        nlinarith [mul_le_mul_of_nonneg_right h1 hw0]
      calc kern X V * ENNReal.ofReal ((f X - c) ^ 2 * w X)
          ≤ kern X V * ENNReal.ofReal (2 * ((f X - f (M X V)) ^ 2 * w X) +
              2 * (f (M X V) - c) ^ 2) := by gcongr
        _ = _ := by
          have ha : 0 ≤ 2 * ((f X - f (M X V)) ^ 2 * w X) :=
            mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hw0)
          have hb : 0 ≤ 2 * (f (M X V) - c) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
          rw [ENNReal.ofReal_add ha hb, ENNReal.ofReal_mul (p := 2) (by norm_num),
            ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
          generalize ENNReal.ofReal ((f X - f (M X V)) ^ 2 * w X) = a
          generalize ENNReal.ofReal ((f (M X V) - c) ^ 2) = b
          ring
    calc ∫⁻ X in Q, ∫⁻ V, kern X V * ENNReal.ofReal ((f X - c) ^ 2 * w X)
        ≤ ∫⁻ X in Q, ∫⁻ V, (2 * φ1 (X, V) + 2 * φ2 (X, V)) :=
          lintegral_mono fun X => lintegral_mono fun V => hpt X V
      _ = ∫⁻ X in Q, (2 * (∫⁻ V, φ1 (X, V)) + 2 * ∫⁻ V, φ2 (X, V)) := by
          refine lintegral_congr fun X => ?_
          have m1 : Measurable fun V => φ1 (X, V) :=
            hφ1.comp (measurable_const.prodMk measurable_id)
          have m2 : Measurable fun V => φ2 (X, V) :=
            hφ2.comp (measurable_const.prodMk measurable_id)
          rw [lintegral_add_left (m1.const_mul 2), lintegral_const_mul _ m1,
            lintegral_const_mul _ m2]
      _ = _ := by
          have m1 : Measurable fun X => ∫⁻ V, φ1 (X, V) := hφ1.lintegral_prod_right'
          have m2 : Measurable fun X => ∫⁻ V, φ2 (X, V) := hφ2.lintegral_prod_right'
          rw [lintegral_add_left (m1.const_mul 2), lintegral_const_mul _ m1,
            lintegral_const_mul _ m2]
  have hT1 := T1_bound hd1 hA hAD hs hL f hf
  have hT2 := T2_bound hd hL f hf c K E fun π => hK π L hL A hA hAD f hf
  have hfinal : ENNReal.ofReal (κr * LHS) ≤ ENNReal.ofReal ((2 * c1 + 2 * c2) * E) := by
    rw [ENNReal.ofReal_mul hκr.le, ENNReal.ofReal_toReal hκt]
    refine hsplit.trans ?_
    have h2 : ENNReal.ofReal (2 ^ N) * ∑ π : Equiv.Perm (Fin n), ENNReal.ofReal (K π * E) =
        ENNReal.ofReal (c2 * E) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun π _ => mul_nonneg (hK0 π) hE0,
        ← ENNReal.ofReal_mul (by positivity), ← Finset.sum_mul]
      simp only [c2]; ring_nf
    rw [h2] at hT2
    calc 2 * (∫⁻ X in Q, ∫⁻ V, φ1 (X, V)) + 2 * ∫⁻ X in Q, ∫⁻ V, φ2 (X, V)
        ≤ 2 * ENNReal.ofReal (c1 * E) + 2 * ENNReal.ofReal (c2 * E) := by
          gcongr
      _ = _ := by
          have h1 : 0 ≤ 2 * (c1 * E) := mul_nonneg (by norm_num) (mul_nonneg hc1 hE0)
          have h2 : 0 ≤ 2 * (c2 * E) := mul_nonneg (by norm_num) (mul_nonneg hc2 hE0)
          rw [show (2 * c1 + 2 * c2) * E = 2 * (c1 * E) + 2 * (c2 * E) by ring,
            ENNReal.ofReal_add h1 h2, ENNReal.ofReal_mul (p := 2) (by norm_num),
            ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_ofNat]
  have hreal : κr * LHS ≤ (2 * c1 + 2 * c2) * E :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfinal
  rw [div_mul_eq_mul_div, le_div_iff₀ hκr]
  linarith

end RieszPoincare.Providers.BulkCube
