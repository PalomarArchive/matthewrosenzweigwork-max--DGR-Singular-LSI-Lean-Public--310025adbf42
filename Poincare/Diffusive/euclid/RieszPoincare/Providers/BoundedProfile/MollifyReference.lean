import RieszPoincare.Providers.BoundedProfile.Mollifier
import RieszPoincare.Providers.BoundedProfile.Converse
import RieszPoincare.Providers.WholeMain.SmoothToRough
import RieszPoincare.Providers.Norm.Normalization

set_option autoImplicit false

/-!
# `thm:boundedprofile#mollify-reference` (source L3676–L3681)

"Mollification changes `b` uniformly by `O(Lε)`, preserves the appropriate derivative bounds,
and after normalizing changes the one-body Poincaré coefficient by at most `e^{O(Lε)}`.  The
passage to the original law is therefore valid at each fixed `N, β` by bounded density
comparison and closure."

* `mollN φ b = ρ ⋆ b − log ∫ e^{ρ⋆b}`: smooth, in the class with the same `L, κ, α`
  (`smoothBPClass_mollN`), `|mollN φ b − b| ≤ 2 L rOut`;
* `oneBodyPI_transfer`: bounded density comparison for the one-body Poincaré constant;
* `bpLaw_transfer`: bounded density comparison at fixed `N, β` (density ratio of the Gibbs laws
  in `[e^{-2Na}, e^{2Na}]`, through the unnormalized moments of `WholeMain.integral_gibbsLaw_eq`);
* `mollifyReference : MollifyReferenceStmt`: letting `rOut → 0` at fixed `N, β` (the
  "closure" step is the limit `e^{O(NLε)} → 1` of the comparison constant).
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.BoundedProfile

open RieszPoincare.Providers.WholeMain (gibbsMoment integral_gibbsLaw_eq gibbsMoment_one_ne_zero
  referencePartition_ne_zero)
open RieszPoincare.EuclidIBP (configHaar configEquiv)

variable {d : ℕ}

/-! ### Elementary comparisons -/

theorem integrable_exp_of_le {b b' : OneParticle d → ℝ} (hb'c : Continuous b')
    (hbi : Integrable fun x => Real.exp (b x)) {a : ℝ} (h : ∀ x, b' x ≤ b x + a) :
    Integrable fun x => Real.exp (b' x) := by
  refine (hbi.const_mul (Real.exp a)).mono' (Real.continuous_exp.comp hb'c).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [h x])

/-- The normalized mollification `ρ ⋆ b − log ∫ e^{ρ ⋆ b}`. -/
noncomputable def mollN (φ : ContDiffBump (0 : OneParticle d)) (b : OneParticle d → ℝ) :
    OneParticle d → ℝ :=
  fun x => moll φ b x - Real.log (∫ y, Real.exp (moll φ b y))

section Normalize

variable (φ : ContDiffBump (0 : OneParticle d)) {L : ℝ} (hL : 0 ≤ L) {b : OneParticle d → ℝ}
  (hLip : LipschitzWith L.toNNReal b) (hint : ∫ x, Real.exp (b x) = 1)

include hL hLip hint

theorem integral_exp_moll_bounds :
    0 < ∫ y, Real.exp (moll φ b y) ∧
      |Real.log (∫ y, Real.exp (moll φ b y))| ≤ L * φ.rOut := by
  set a := L * φ.rOut with ha
  have hbi := integrable_exp_of_integral_eq_one hint
  have hmc : Continuous (moll φ b) := (contDiff_moll φ hLip.continuous).continuous
  have hab := abs_moll_sub_le φ hL hLip
  have hup : ∀ x, moll φ b x ≤ b x + a := fun x => by linarith [(abs_le.1 (hab x)).2]
  have hlo : ∀ x, b x - a ≤ moll φ b x := fun x => by linarith [(abs_le.1 (hab x)).1]
  have hmi := integrable_exp_of_le hmc hbi hup
  have I1 : ∫ y, Real.exp (moll φ b y) ≤ Real.exp a := by
    calc ∫ y, Real.exp (moll φ b y) ≤ ∫ y, Real.exp a * Real.exp (b y) :=
          integral_mono hmi (hbi.const_mul _) fun y => by
            rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hup y])
      _ = Real.exp a := by rw [integral_const_mul, hint, mul_one]
  have I2 : Real.exp (-a) ≤ ∫ y, Real.exp (moll φ b y) := by
    calc Real.exp (-a) = ∫ y, Real.exp (-a) * Real.exp (b y) := by
          rw [integral_const_mul, hint, mul_one]
      _ ≤ ∫ y, Real.exp (moll φ b y) :=
          integral_mono (hbi.const_mul _) hmi fun y => by
            rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hlo y])
  have hpos : 0 < ∫ y, Real.exp (moll φ b y) := (Real.exp_pos _).trans_le I2
  refine ⟨hpos, abs_le.2 ⟨?_, ?_⟩⟩
  · have := Real.log_le_log (Real.exp_pos _) I2
    rwa [Real.log_exp] at this
  · have := Real.log_le_log hpos I1
    rwa [Real.log_exp] at this

theorem abs_mollN_sub_le (x : OneParticle d) : |mollN φ b x - b x| ≤ 2 * (L * φ.rOut) := by
  have h1 := abs_moll_sub_le φ hL hLip x
  have h2 := (integral_exp_moll_bounds φ hL hLip hint).2
  unfold mollN
  calc |moll φ b x - Real.log (∫ y, Real.exp (moll φ b y)) - b x|
      = |(moll φ b x - b x) - Real.log (∫ y, Real.exp (moll φ b y))| := by ring_nf
    _ ≤ |moll φ b x - b x| + |Real.log (∫ y, Real.exp (moll φ b y))| := abs_sub _ _
    _ ≤ 2 * (L * φ.rOut) := by linarith

theorem integral_exp_mollN : ∫ x, Real.exp (mollN φ b x) = 1 := by
  have hpos := (integral_exp_moll_bounds φ hL hLip hint).1
  unfold mollN
  simp_rw [Real.exp_sub, Real.exp_log hpos]
  rw [integral_div, div_self hpos.ne']

theorem bpClass_mollN {s κ α : ℝ} (hcl : BPClass s L κ α b) : BPClass s L κ α (mollN φ b) := by
  obtain ⟨-, -, -, halt⟩ := hcl
  refine ⟨hL, ?_, integral_exp_mollN φ hL hLip hint, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [mollN, dist_sub_right]
    exact (lipschitzWith_moll φ hL hLip).dist_le_mul x y
  · rcases halt with h | h
    · exact Or.inl (hessLowerAlt_sub_const (contDiff_moll φ hLip.continuous).continuous
        (hessLowerAlt_moll φ hLip.continuous h) _)
    · exact Or.inr (modulusAlt_sub_const (modulusAlt_moll φ hL hLip h) _)

end Normalize

theorem contDiff_mollN (φ : ContDiffBump (0 : OneParticle d)) {b : OneParticle d → ℝ}
    (hb : Continuous b) : ContDiff ℝ ∞ (mollN φ b) :=
  (contDiff_moll φ hb).sub contDiff_const

/-! ### Bounded density comparison: one body -/

theorem bpRef_eq_withDensity {b : OneParticle d → ℝ} (hint : ∫ x, Real.exp (b x) = 1) :
    bpRef b = volume.withDensity fun x => ENNReal.ofReal (Real.exp (b x)) := by
  unfold bpRef ReferenceLaw ReferencePartition
  simp [hint]

theorem integral_withDensity_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {p p' : α → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp'0 : ∀ x, 0 ≤ p' x) (hpm : Measurable p)
    (hp'm : Measurable p') {c : ℝ} (hle : ∀ x, p' x ≤ c * p x) {G : α → ℝ} (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable (fun x => p x * G x) ν) :
    ∫ x, G x ∂(ν.withDensity fun x => ENNReal.ofReal (p' x)) ≤
      c * ∫ x, G x ∂(ν.withDensity fun x => ENNReal.ofReal (p x)) := by
  rw [integral_withDensity_eq_integral_toReal_smul hp'm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hpm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp0 _), ENNReal.toReal_ofReal (hp'0 _), smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (hp'0 x) (hG0 x))
    (hGi.const_mul c) (Eventually.of_forall fun x => ?_)
  have := mul_le_mul_of_nonneg_right (hle x) (hG0 x)
  linarith [show c * p x * G x = c * (p x * G x) by ring]

theorem bpRef_isProbability (hd : 0 < d) {b : OneParticle d → ℝ}
    (hint : ∫ x, Real.exp (b x) = 1) : IsProbabilityMeasure (bpRef b) :=
  (RieszPoincare.Providers.Norm.gibbsLaw_expRef_isProbability (N := 1) hd one_pos le_rfl b
    hint).2.2.2.1

theorem integral_bpRef_le {b b' : OneParticle d → ℝ} (hbc : Continuous b) (hb'c : Continuous b')
    (hint : ∫ x, Real.exp (b x) = 1) (hint' : ∫ x, Real.exp (b' x) = 1) {a : ℝ}
    (h1 : ∀ x, b' x ≤ b x + a) {G : OneParticle d → ℝ} (hG0 : ∀ x, 0 ≤ G x)
    (hGm : AEStronglyMeasurable G volume) {M : ℝ} (hGM : ∀ x, G x ≤ M) :
    ∫ x, G x ∂bpRef b' ≤ Real.exp a * ∫ x, G x ∂bpRef b := by
  rw [bpRef_eq_withDensity hint, bpRef_eq_withDensity hint']
  refine integral_withDensity_le volume (fun x => (Real.exp_pos _).le)
    (fun x => (Real.exp_pos _).le) (Real.continuous_exp.comp hbc).measurable
    (Real.continuous_exp.comp hb'c).measurable (fun x => ?_) hG0 ?_
  · rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [h1 x])
  · refine (integrable_exp_of_integral_eq_one hint).mul_bdd (c := M) hGm
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 x)]
    exact hGM x

theorem bounded_of_continuous_compact {α : Type*} [TopologicalSpace α] {g : α → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) : ∃ M : ℝ, ∀ x, |g x| ≤ M := by
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgc
  exact ⟨M, fun x => by simpa [Real.norm_eq_abs] using hM x⟩

theorem continuous_gradient_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (gradient f) := by
  have : gradient f = fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) := rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv (by simp))

theorem hasCompactSupport_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hfc : HasCompactSupport f) :
    HasCompactSupport (gradient f) := by
  have : gradient f = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ f := rfl
  rw [this]
  exact (hfc.fderiv (𝕜 := ℝ)).comp_left (map_zero _)

/-- Bounded density comparison for the one-body Poincaré constant (L3678–L3679). -/
theorem oneBodyPI_transfer (hd : 0 < d) {b b' : OneParticle d → ℝ} (hbc : Continuous b)
    (hb'c : Continuous b') (hint : ∫ x, Real.exp (b x) = 1)
    (hint' : ∫ x, Real.exp (b' x) = 1) {a : ℝ} (h1 : ∀ x, b' x ≤ b x + a)
    (h2 : ∀ x, b x ≤ b' x + a) {C₁ : ℝ} (hPI : OneBodyPI C₁ b) :
    OneBodyPI (Real.exp (2 * a) * max C₁ 0) b' := by
  intro h hh hhc
  have := bpRef_isProbability hd hint
  have := bpRef_isProbability hd hint'
  obtain ⟨Mh, hMh⟩ := bounded_of_continuous_compact hh.continuous hhc
  set m := ∫ x, h x ∂bpRef b with hm
  have hgc : Continuous fun x => ‖gradient h x‖ ^ 2 :=
    ((continuous_gradient_of_contDiff hh).norm).pow 2
  have hgs : HasCompactSupport fun x => ‖gradient h x‖ ^ 2 :=
    ((hasCompactSupport_gradient hhc).norm).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  obtain ⟨Mg, hMg⟩ := bounded_of_continuous_compact hgc hgs
  have hsq : ∀ x, (h x - m) ^ 2 ≤ (Mh + |m|) ^ 2 := by
    intro x
    have := hMh x
    have h0 : |h x - m| ≤ Mh + |m| := (abs_sub _ _).trans (by linarith)
    calc (h x - m) ^ 2 = |h x - m| ^ 2 := (sq_abs _).symm
      _ ≤ (Mh + |m|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  -- `Var_{q'} h ≤ ∫ (h − m)² dq' ≤ e^a ∫ (h − m)² dq = e^a Var_q h`
  have v1 : LawVariance (bpRef b') h ≤ ∫ x, (h x - m) ^ 2 ∂bpRef b' := by
    unfold LawVariance
    rw [← variance_sub_const hh.continuous.aestronglyMeasurable m]
    exact variance_le_expectation_sq (hh.continuous.sub continuous_const).aestronglyMeasurable
  have v2 : ∫ x, (h x - m) ^ 2 ∂bpRef b' ≤ Real.exp a * ∫ x, (h x - m) ^ 2 ∂bpRef b :=
    integral_bpRef_le hbc hb'c hint hint' h1 (fun x => sq_nonneg _)
      ((hh.continuous.sub continuous_const).pow 2).aestronglyMeasurable hsq
  have v3 : ∫ x, (h x - m) ^ 2 ∂bpRef b = LawVariance (bpRef b) h := by
    unfold LawVariance
    rw [variance_eq_integral hh.continuous.aemeasurable]
  have v4 : LawVariance (bpRef b) h ≤ max C₁ 0 * ∫ x, ‖gradient h x‖ ^ 2 ∂bpRef b :=
    (hPI h hh hhc).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_nonneg fun _ => sq_nonneg _))
  have v5 : ∫ x, ‖gradient h x‖ ^ 2 ∂bpRef b ≤
      Real.exp a * ∫ x, ‖gradient h x‖ ^ 2 ∂bpRef b' :=
    integral_bpRef_le hb'c hbc hint' hint h2 (fun x => sq_nonneg _) hgc.aestronglyMeasurable
      (fun x => (le_abs_self _).trans (hMg x))
  have hea := (Real.exp_pos a).le
  have hmax := le_max_right C₁ 0
  calc LawVariance (bpRef b') h ≤ Real.exp a * (max C₁ 0 * ∫ x, ‖gradient h x‖ ^ 2 ∂bpRef b) :=
        v1.trans (v2.trans (by rw [v3]; exact mul_le_mul_of_nonneg_left v4 hea))
    _ ≤ Real.exp a * (max C₁ 0 * (Real.exp a * ∫ x, ‖gradient h x‖ ^ 2 ∂bpRef b')) := by
        gcongr
    _ = Real.exp (2 * a) * max C₁ 0 * ∫ x, ‖gradient h x‖ ^ 2 ∂bpRef b' := by
        rw [show 2 * a = a + a by ring, Real.exp_add]; ring

theorem oneBodyPI_mono {C C' : ℝ} {b : OneParticle d → ℝ} (h : OneBodyPI C b) (hCC : C ≤ C') :
    OneBodyPI C' b := fun g hg hgc =>
  (h g hg hgc).trans (mul_le_mul_of_nonneg_right hCC (integral_nonneg fun _ => sq_nonneg _))

/-! ### Bounded density comparison at fixed `N, β` -/

theorem particlePosition_configEquiv' {N : ℕ} (Y : Fin N → OneParticle d) (i : Fin N) :
    ParticlePosition (configEquiv d N Y) i = Y i := by
  have := RieszPoincare.EuclidIBP.configEquiv_symm_apply (configEquiv d N Y) i
  rw [ContinuousLinearEquiv.symm_apply_apply] at this
  exact this.symm

theorem integrable_prod_exp {N : ℕ} {b : OneParticle d → ℝ}
    (hbi : Integrable fun x => Real.exp (b x)) :
    Integrable (fun X : ParticleConfig d N => ∏ i, Real.exp (b (ParticlePosition X i)))
      (configHaar d N) := by
  let e : (Fin N → OneParticle d) ≃ᵐ ParticleConfig d N :=
    (configEquiv d N).toHomeomorph.toMeasurableEquiv
  have he : (⇑e : (Fin N → OneParticle d) → ParticleConfig d N) = configEquiv d N := rfl
  have hH : configHaar d N = Measure.map e (Measure.pi fun _ : Fin N => volume) := by
    rw [he]; rfl
  rw [hH, integrable_map_equiv]
  have : ((fun X : ParticleConfig d N => ∏ i, Real.exp (b (ParticlePosition X i))) ∘ e) =
      fun Y : Fin N → OneParticle d => ∏ i, Real.exp (b (Y i)) := by
    funext Y
    simp only [Function.comp_apply, he, particlePosition_configEquiv']
  rw [this]
  exact Integrable.fintype_prod (f := fun _ x => Real.exp (b x)) (fun _ => hbi)

theorem prod_exp_le {N : ℕ} {b b' : OneParticle d → ℝ} {a : ℝ} (h : ∀ x, b' x ≤ b x + a)
    (X : ParticleConfig d N) :
    ∏ i, Real.exp (b' (ParticlePosition X i)) ≤
      Real.exp (N * a) * ∏ i, Real.exp (b (ParticlePosition X i)) := by
  calc ∏ i, Real.exp (b' (ParticlePosition X i))
      ≤ ∏ i : Fin N, (Real.exp (b (ParticlePosition X i)) * Real.exp a) :=
        Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) fun i _ => by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (h _)
    _ = Real.exp (N * a) * ∏ i, Real.exp (b (ParticlePosition X i)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_nat_mul]
        ring

section Moments

variable {N : ℕ} {s κ : ℝ}

theorem gibbsMoment_le (hs : 0 < s) (hκ : 0 ≤ κ) {b b' : OneParticle d → ℝ}
    (hbi : Integrable fun x => Real.exp (b x)) {a : ℝ} (h : ∀ x, b' x ≤ b x + a)
    {F : ParticleConfig d N → ℝ} (hF0 : ∀ X, 0 ≤ F X) (hFm : Measurable F) {M : ℝ}
    (hFM : ∀ X, F X ≤ M) :
    gibbsMoment d N s κ (fun x => -b' x) F ≤
      Real.exp (N * a) * gibbsMoment d N s κ (fun x => -b x) F := by
  have hWm := RieszPoincare.Providers.Norm.measurable_interactionWeight (d := d) (N := N) s κ
  have hW0 := fun X : ParticleConfig d N => RieszPoincare.EuclidIBP.interactionWeight_nonneg s κ X
  have hW1 := fun X : ParticleConfig d N =>
    RieszPoincare.Providers.Norm.interactionWeight_le_one (d := d) (N := N) hs hκ X
  unfold gibbsMoment
  simp only [neg_neg]
  rw [← integral_const_mul]
  have hP := integrable_prod_exp (N := N) hbi
  have hint : Integrable (fun X => F X * (InteractionWeight s κ 0 X *
      ∏ i, Real.exp (b (ParticlePosition X i)))) (configHaar d N) := by
    have := hP.bdd_mul (c := M * 1) (f := fun X => F X * InteractionWeight s κ 0 X)
      (hFm.mul hWm).aestronglyMeasurable (Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF0 X) (hW0 X))]
        exact mul_le_mul (hFM X) (hW1 X) (hW0 X) ((hF0 X).trans (hFM X)))
    refine this.congr (Eventually.of_forall fun X => ?_)
    simp only; ring
  refine integral_mono_of_nonneg (Eventually.of_forall fun X => ?_) (hint.const_mul _)
    (Eventually.of_forall fun X => ?_)
  · exact mul_nonneg (hF0 X) (mul_nonneg (hW0 X)
      (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le))
  · have := prod_exp_le (N := N) h X
    have h0 : 0 ≤ F X * InteractionWeight s κ 0 X := mul_nonneg (hF0 X) (hW0 X)
    calc F X * (InteractionWeight s κ 0 X * ∏ i, Real.exp (b' (ParticlePosition X i)))
        = (F X * InteractionWeight s κ 0 X) * ∏ i, Real.exp (b' (ParticlePosition X i)) := by
          ring
      _ ≤ (F X * InteractionWeight s κ 0 X) *
          (Real.exp (N * a) * ∏ i, Real.exp (b (ParticlePosition X i))) :=
          mul_le_mul_of_nonneg_left this h0
      _ = Real.exp (N * a) *
          (F X * (InteractionWeight s κ 0 X * ∏ i, Real.exp (b (ParticlePosition X i)))) := by
          ring

theorem gibbsMoment_nonneg {b : OneParticle d → ℝ} {F : ParticleConfig d N → ℝ}
    (hF0 : ∀ X, 0 ≤ F X) : 0 ≤ gibbsMoment d N s κ (fun x => -b x) F :=
  integral_nonneg fun X => mul_nonneg (hF0 X) (mul_nonneg
    (RieszPoincare.EuclidIBP.interactionWeight_nonneg s κ X)
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))

end Moments

/-- Bounded density comparison of Gibbs expectations at fixed `N, β`. -/
theorem integral_bpLaw_le (hd0 : 0 < d) {N : ℕ} (hN0 : 0 < N) {s bds β : ℝ} (hs : 0 < s)
    (hκ : 0 ≤ s * bds * β) {b b' : OneParticle d → ℝ} (hbc : Continuous b)
    (hb'c : Continuous b') (hint : ∫ x, Real.exp (b x) = 1)
    (hint' : ∫ x, Real.exp (b' x) = 1) {a : ℝ} (h1 : ∀ x, b' x ≤ b x + a)
    (h2 : ∀ x, b x ≤ b' x + a) {F : ParticleConfig d N → ℝ} (hF0 : ∀ X, 0 ≤ F X)
    (hFm : Measurable F) {M : ℝ} (hFM : ∀ X, F X ≤ M) :
    ∫ X, F X ∂bpLaw d N s bds β b' ≤ Real.exp (2 * N * a) * ∫ X, F X ∂bpLaw d N s bds β b := by
  have hbi := integrable_exp_of_integral_eq_one hint
  have hb'i := integrable_exp_of_integral_eq_one hint'
  have hbi' : Integrable fun x => Real.exp (-(fun y => -b y) x) := by simpa using hbi
  have hb'i' : Integrable fun x => Real.exp (-(fun y => -b' y) x) := by simpa using hb'i
  have hVc : Continuous fun y => -b y := hbc.neg
  have hV'c : Continuous fun y => -b' y := hb'c.neg
  simp only [bpLaw, bpRef]
  rw [integral_gibbsLaw_eq hN0 hs hκ _ hV'c (referencePartition_ne_zero hb'i') F,
    integral_gibbsLaw_eq hN0 hs hκ _ hVc (referencePartition_ne_zero hbi') F]
  set M' := gibbsMoment d N s (s * bds * β) (fun y => -b' y) (fun _ => 1)
  set M0 := gibbsMoment d N s (s * bds * β) (fun y => -b y) (fun _ => 1)
  have hM'0 : 0 < M' := lt_of_le_of_ne (gibbsMoment_nonneg fun _ => zero_le_one)
    (gibbsMoment_one_ne_zero hd0 hN0 hs hκ hV'c hb'i').symm
  have hM00 : 0 < M0 := lt_of_le_of_ne (gibbsMoment_nonneg fun _ => zero_le_one)
    (gibbsMoment_one_ne_zero hd0 hN0 hs hκ hVc hbi').symm
  have hF' := gibbsMoment_le (N := N) hs hκ hbi h1 hF0 hFm hFM
  have h1' := gibbsMoment_le (N := N) hs hκ hb'i h2 (F := fun _ => (1 : ℝ))
    (fun _ => zero_le_one) measurable_const (fun _ => le_rfl)
  have hFnn : 0 ≤ gibbsMoment d N s (s * bds * β) (fun y => -b y) F := gibbsMoment_nonneg hF0
  have heN := Real.exp_pos ((N : ℝ) * a)
  -- `M_{b'}(F)/M_{b'}(1) ≤ e^{Na} M_b(F) / (e^{-Na} M_b(1))`
  rw [div_le_iff₀ hM'0]
  have e2 : Real.exp (2 * N * a) = Real.exp (N * a) * Real.exp (N * a) := by
    rw [← Real.exp_add]; ring_nf
  calc gibbsMoment d N s (s * bds * β) (fun y => -b' y) F
      ≤ Real.exp (N * a) * gibbsMoment d N s (s * bds * β) (fun y => -b y) F := hF'
    _ = Real.exp (N * a) * (gibbsMoment d N s (s * bds * β) (fun y => -b y) F / M0) * M0 := by
        field_simp
    _ ≤ Real.exp (N * a) * (gibbsMoment d N s (s * bds * β) (fun y => -b y) F / M0) *
          (Real.exp (N * a) * M') := by
        gcongr
    _ = Real.exp (2 * N * a) * (gibbsMoment d N s (s * bds * β) (fun y => -b y) F / M0) * M' := by
        rw [e2]; ring

/-- Bounded density comparison at fixed `N, β` for the labeled inequality (L3679–L3681). -/
theorem bpLaw_transfer (hd0 : 0 < d) {N : ℕ} (hN0 : 0 < N) {s bds β : ℝ} (hs : 0 < s)
    (hκ : 0 ≤ s * bds * β) {b b' : OneParticle d → ℝ} (hbc : Continuous b)
    (hb'c : Continuous b') (hint : ∫ x, Real.exp (b x) = 1)
    (hint' : ∫ x, Real.exp (b' x) = 1) {a : ℝ} (h1 : ∀ x, b' x ≤ b x + a)
    (h2 : ∀ x, b x ≤ b' x + a) {C : ℝ} (hC : 0 ≤ C) {f : ParticleConfig d N → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hineq : LawVariance (bpLaw d N s bds β b') f ≤ C * PhysicalEnergy (bpLaw d N s bds β b') f) :
    LawVariance (bpLaw d N s bds β b) f ≤
      Real.exp (4 * N * a) * (C * PhysicalEnergy (bpLaw d N s bds β b) f) := by
  have := (RieszPoincare.Providers.Norm.gibbsLaw_expRef_isProbability (N := N) hd0 hs hκ b
    hint).1
  have := (RieszPoincare.Providers.Norm.gibbsLaw_expRef_isProbability (N := N) hd0 hs hκ b'
    hint').1
  obtain ⟨Mf, hMf⟩ := bounded_of_continuous_compact hf.continuous hfc
  set m := ∫ X, f X ∂bpLaw d N s bds β b' with hm
  have hgc : Continuous fun X => ‖EuclideanGradient f X‖ ^ 2 :=
    ((continuous_gradient_of_contDiff hf).norm).pow 2
  have hgs : HasCompactSupport fun X => ‖EuclideanGradient f X‖ ^ 2 :=
    ((hasCompactSupport_gradient hfc).norm).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  obtain ⟨Mg, hMg⟩ := bounded_of_continuous_compact hgc hgs
  have hsq : ∀ X, (f X - m) ^ 2 ≤ (Mf + |m|) ^ 2 := by
    intro X
    have := hMf X
    have h0 : |f X - m| ≤ Mf + |m| := (abs_sub _ _).trans (by linarith)
    calc (f X - m) ^ 2 = |f X - m| ^ 2 := (sq_abs _).symm
      _ ≤ (Mf + |m|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have v1 : LawVariance (bpLaw d N s bds β b) f ≤ ∫ X, (f X - m) ^ 2 ∂bpLaw d N s bds β b := by
    unfold LawVariance
    rw [← variance_sub_const hf.continuous.aestronglyMeasurable m]
    exact variance_le_expectation_sq (hf.continuous.sub continuous_const).aestronglyMeasurable
  have v2 : ∫ X, (f X - m) ^ 2 ∂bpLaw d N s bds β b ≤
      Real.exp (2 * N * a) * ∫ X, (f X - m) ^ 2 ∂bpLaw d N s bds β b' :=
    integral_bpLaw_le hd0 hN0 hs hκ hb'c hbc hint' hint h2 h1 (fun X => sq_nonneg _)
      ((hf.continuous.sub continuous_const).pow 2).measurable hsq
  have v3 : ∫ X, (f X - m) ^ 2 ∂bpLaw d N s bds β b' = LawVariance (bpLaw d N s bds β b') f := by
    unfold LawVariance
    rw [variance_eq_integral hf.continuous.aemeasurable]
  have v4 : PhysicalEnergy (bpLaw d N s bds β b') f ≤
      Real.exp (2 * N * a) * PhysicalEnergy (bpLaw d N s bds β b) f :=
    integral_bpLaw_le hd0 hN0 hs hκ hbc hb'c hint hint' h1 h2 (fun X => sq_nonneg _)
      hgc.measurable (fun X => (le_abs_self _).trans (hMg X))
  have he := (Real.exp_pos (2 * N * a)).le
  calc LawVariance (bpLaw d N s bds β b) f
      ≤ Real.exp (2 * N * a) * (C * PhysicalEnergy (bpLaw d N s bds β b') f) :=
        v1.trans (v2.trans (by rw [v3]; exact mul_le_mul_of_nonneg_left hineq he))
    _ ≤ Real.exp (2 * N * a) * (C * (Real.exp (2 * N * a) *
          PhysicalEnergy (bpLaw d N s bds β b) f)) := by gcongr
    _ = Real.exp (4 * N * a) * (C * PhysicalEnergy (bpLaw d N s bds β b) f) := by
        rw [show 4 * (N : ℝ) * a = 2 * N * a + 2 * N * a by ring, Real.exp_add]; ring

/-! ### The reduction -/

/-- The bump of outer radius `1/(k+1)`. -/
noncomputable def bumpK (d k : ℕ) : ContDiffBump (0 : OneParticle d) where
  rIn := 1 / ((k : ℝ) + 1) / 2
  rOut := 1 / ((k : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

/-- **`thm:boundedprofile#mollify-reference`** (L3676–L3681). -/
theorem mollifyReference : MollifyReferenceStmt := by
  intro hS d s bds hP B L C₁ κ α
  obtain ⟨C, hC0, hC⟩ := hS d s bds hP B L (Real.exp (2 * (2 * L)) * max C₁ 0) κ α
  refine ⟨C, hC0, ?_⟩
  intro N hN β hβ0 hβB b hcl hPI f hf hfc
  obtain ⟨hd, hs1, hs2, hb⟩ := hP
  have hd0 : 0 < d := by omega
  have hN0 : 0 < N := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have hκ : 0 ≤ s * bds * β := by positivity
  obtain ⟨hL, hLip, hint, halt⟩ := hcl
  have hbc : Continuous b := hLip.continuous
  -- the comparison at each mollification scale `1/(k+1)`
  have hk : ∀ k : ℕ, LawVariance (bpLaw d N s bds β b) f ≤
      Real.exp (4 * N * (2 * (L * (1 / ((k : ℝ) + 1))))) *
        (C * PhysicalEnergy (bpLaw d N s bds β b) f) := by
    intro k
    set φ := bumpK d k with hφ
    have hr : φ.rOut = 1 / ((k : ℝ) + 1) := rfl
    have hr1 : φ.rOut ≤ 1 := by
      rw [hr, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    set b' := mollN φ b with hb'
    have hb'c : Continuous b' := (contDiff_mollN φ hbc).continuous
    have hint' := integral_exp_mollN φ hL hLip hint
    have habs := abs_mollN_sub_le φ hL hLip hint
    have h1 : ∀ x, b' x ≤ b x + 2 * (L * φ.rOut) := fun x => by
      linarith [(abs_le.1 (habs x)).2]
    have h2 : ∀ x, b x ≤ b' x + 2 * (L * φ.rOut) := fun x => by
      linarith [(abs_le.1 (habs x)).1]
    have hPI' : OneBodyPI (Real.exp (2 * (2 * L)) * max C₁ 0) b' := by
      refine oneBodyPI_mono (oneBodyPI_transfer hd0 hbc hb'c hint hint' h1 h2 hPI) ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (le_max_right _ _)
      have := mul_le_mul_of_nonneg_left hr1 hL
      linarith
    have hclass : SmoothBPClass s L κ α (Real.exp (2 * (2 * L)) * max C₁ 0) b' :=
      ⟨contDiff_mollN φ hbc, bpClass_mollN φ hL hLip hint ⟨hL, hLip, hint, halt⟩, hPI'⟩
    exact bpLaw_transfer hd0 hN0 hs hκ hbc hb'c hint hint' h1 h2 hC0 hf hfc
      (hC N hN β hβ0 hβB b' hclass f hf hfc)
  -- letting the mollification scale go to zero
  have hlim : Tendsto (fun k : ℕ => Real.exp (4 * N * (2 * (L * (1 / ((k : ℝ) + 1))))) *
      (C * PhysicalEnergy (bpLaw d N s bds β b) f)) atTop
      (𝓝 (C * PhysicalEnergy (bpLaw d N s bds β b) f)) := by
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun k : ℕ => Real.exp (4 * N * (2 * (L * (1 / ((k : ℝ) + 1)))))) atTop
        (𝓝 1) := by
      have h2 : Tendsto (fun k : ℕ => 4 * (N : ℝ) * (2 * (L * (1 / ((k : ℝ) + 1)))))
          atTop (𝓝 0) := by
        simpa using ((h0.const_mul L).const_mul 2).const_mul (4 * (N : ℝ))
      have := (Real.continuous_exp.tendsto 0).comp h2
      rw [Real.exp_zero] at this
      exact this
    simpa using h1.mul_const (C * PhysicalEnergy (bpLaw d N s bds β b) f)
  exact ge_of_tendsto' hlim hk

end RieszPoincare.Providers.BoundedProfile
