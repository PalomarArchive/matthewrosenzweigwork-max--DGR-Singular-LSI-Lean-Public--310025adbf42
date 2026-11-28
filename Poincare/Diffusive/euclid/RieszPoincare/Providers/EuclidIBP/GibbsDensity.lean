import RieszPoincare.Providers.EuclidIBP.FlatKernel
import RieszPoincare.Providers.EuclidIBP.Density

/-!
# The Euclidean Gibbs law has a `C¹` density against Haar measure

For `s > 0`, `coupling ≥ 0`, `N > 0` and `V ∈ C¹`, the law
`GibbsLaw (ReferenceLaw V 1) s coupling 0` is `configHaar d N` with a `C¹`, nonnegative density
`ρ`, and `Dρ = -ρ • DU` **everywhere**, where `U = Σ_i V(x_i) + PairInteraction`.
Off collisions this is the chain rule for `ρ = K e^{-U}`; on collisions (`coupling > 0`)
`ρ = 0` is a minimum, so both sides vanish.
-/

open MeasureTheory Measure Filter Topology

namespace RieszPoincare.EuclidIBP

variable {d N : ℕ}

/-- One-particle reference density of `ReferenceLaw V (fun _ => 1)`. -/
noncomputable def refDensity (V : OneParticle d → ℝ) (x : OneParticle d) : ℝ :=
  (ReferencePartition V (fun _ => 1))⁻¹ * (1 * Real.exp (-V x))

lemma referenceLaw_eq (V : OneParticle d → ℝ) :
    ReferenceLaw V (fun _ => 1) = volume.withDensity fun x => ENNReal.ofReal (refDensity V x) :=
  rfl

lemma refDensity_nonneg (V : OneParticle d → ℝ) (x : OneParticle d) : 0 ≤ refDensity V x := by
  have hZ : 0 ≤ ReferencePartition V (fun _ : OneParticle d => (1 : ℝ)) :=
    integral_nonneg fun y => by positivity
  unfold refDensity
  positivity

/-- The flat (collision-continuous) form of the interaction weight. -/
noncomputable def flatWeight (d N : ℕ) (s coupling : ℝ) (X : ParticleConfig d N) : ℝ :=
  ∏ i : Fin N, ∏ j : Fin N,
    if i < j then flatPairFactor (coupling / N / s) s (ParticlePosition X i - ParticlePosition X j)
    else 1

lemma interactionWeight_eq_flatWeight {s coupling : ℝ} (hc : 0 < coupling)
    (X : ParticleConfig d N) :
    InteractionWeight s coupling 0 X = flatWeight d N s coupling X := by
  unfold InteractionWeight
  simp only [hc.ne', if_false]
  split_ifs with h
  · obtain ⟨-, i, j, hij, heq⟩ := h
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hij, heq, flatPairFactor_zero]
  · unfold PairInteraction flatWeight
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · have hz : ParticlePosition X i - ParticlePosition X j ≠ 0 := by
        intro h0
        exact h ⟨rfl, i, j, hij, sub_eq_zero.mp h0⟩
      simp only [hij, if_true, flatPairFactor_of_ne hz, RieszKernel]
      congr 1
      ring
    · simp [hij]

lemma contDiff_flatWeight {s coupling : ℝ} (hs : 0 < s) (hc : 0 < coupling) (hN : 0 < N) :
    ContDiff ℝ 1 (flatWeight d N s coupling) := by
  have ha : 0 < coupling / N / s := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  unfold flatWeight
  refine contDiff_prod fun i _ => contDiff_prod fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, if_true]
    exact (contDiff_flatPairFactor ha hs).comp
      ((posCLM d N i).contDiff.sub (posCLM d N j).contDiff)
  · simp only [hij, if_false]
    exact contDiff_const

lemma interactionWeight_nonneg (s coupling : ℝ) (X : ParticleConfig d N) :
    0 ≤ InteractionWeight s coupling 0 X := by
  unfold InteractionWeight
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact (Real.exp_pos _).le

/-- The density of the Euclidean Gibbs law against `configHaar d N`. -/
noncomputable def gibbsDensity (d N : ℕ) (V : OneParticle d → ℝ) (s coupling : ℝ)
    (X : ParticleConfig d N) : ℝ :=
  (∏ i, refDensity V (ParticlePosition X i)) *
    ((GibbsPartition (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0)⁻¹ *
      InteractionWeight s coupling 0 X)

/-- The energy `U = Σ_i V(x_i) + H_N` (with the junk value of the kernel on collisions). -/
noncomputable def gibbsEnergy (d N : ℕ) (V : OneParticle d → ℝ) (s coupling : ℝ)
    (X : ParticleConfig d N) : ℝ :=
  ∑ i, V (ParticlePosition X i) + PairInteraction s coupling 0 X

lemma gibbsPartition_nonneg (V : OneParticle d → ℝ) (s coupling : ℝ) :
    0 ≤ GibbsPartition (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0 :=
  integral_nonneg fun X => interactionWeight_nonneg s coupling X

lemma gibbsDensity_nonneg (V : OneParticle d → ℝ) (s coupling : ℝ) (X : ParticleConfig d N) :
    0 ≤ gibbsDensity d N V s coupling X := by
  unfold gibbsDensity
  have h1 := gibbsPartition_nonneg (N := N) V s coupling
  have h2 := interactionWeight_nonneg s coupling X
  have h3 : 0 ≤ ∏ i, refDensity V (ParticlePosition X i) :=
    Finset.prod_nonneg fun i _ => refDensity_nonneg V _
  positivity

lemma interactionWeight_eq_cases {s coupling : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    (hN : 0 < N) :
    ∃ W : ParticleConfig d N → ℝ, ContDiff ℝ 1 W ∧
      ∀ X, InteractionWeight s coupling 0 X = W X := by
  rcases hc.eq_or_lt with h0 | hpos
  · subst h0
    exact ⟨fun _ => 1, contDiff_const, fun X => by simp [InteractionWeight]⟩
  · exact ⟨_, contDiff_flatWeight hs hpos hN, interactionWeight_eq_flatWeight hpos⟩

theorem contDiff_gibbsDensity {V : OneParticle d → ℝ} (hV : ContDiff ℝ 1 V) {s coupling : ℝ}
    (hs : 0 < s) (hc : 0 ≤ coupling) (hN : 0 < N) :
    ContDiff ℝ 1 (gibbsDensity d N V s coupling) := by
  obtain ⟨W, hW, hIW⟩ := interactionWeight_eq_cases (d := d) (N := N) hs hc hN
  have : gibbsDensity d N V s coupling = fun X =>
      (∏ i, refDensity V (ParticlePosition X i)) *
        ((GibbsPartition (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0)⁻¹ * W X) := by
    funext X; simp only [gibbsDensity, hIW]
  rw [this]
  refine ContDiff.mul (contDiff_prod fun i _ => ?_) (contDiff_const.mul hW)
  unfold refDensity
  exact contDiff_const.mul (contDiff_const.mul ((hV.comp (posCLM d N i).contDiff).neg.exp))

theorem gibbsLaw_eq_withDensity (V : OneParticle d → ℝ) (hV : Continuous V) {s coupling : ℝ}
    (hs : 0 < s) (hc : 0 ≤ coupling) (hN : 0 < N) :
    GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0 =
      (configHaar d N).withDensity fun X => ENNReal.ofReal (gibbsDensity d N V s coupling X) := by
  obtain ⟨W, hW, hIW⟩ := interactionWeight_eq_cases (d := d) (N := N) hs hc hN
  have hq : Continuous (refDensity V) := by
    unfold refDensity; fun_prop
  unfold GibbsLaw
  rw [referenceLaw_eq, configurationReference_withDensity _ hq (refDensity_nonneg V),
    ← referenceLaw_eq, ← withDensity_mul]
  · congr 1
    funext X
    simp only [Pi.mul_apply, gibbsDensity]
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => refDensity_nonneg V _)]
  · refine ENNReal.measurable_ofReal.comp ?_
    exact (continuous_finsetProd _ fun i _ => hq.comp (posCLM d N i).continuous).measurable
  · refine ENNReal.measurable_ofReal.comp ?_
    have : (fun X : ParticleConfig d N =>
        (GibbsPartition (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0)⁻¹ *
          InteractionWeight s coupling 0 X) = fun X =>
        (GibbsPartition (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0)⁻¹ * W X := by
      funext X; rw [hIW]
    rw [this]
    exact (continuous_const.mul hW.continuous).measurable

lemma isClosed_collisionSet : IsClosed (CollisionSet d N) := by
  have : CollisionSet d N = ⋃ i : Fin N, ⋃ j : Fin N,
      {X : ParticleConfig d N | i < j ∧ ParticlePosition X i = ParticlePosition X j} := by
    ext X; simp [CollisionSet]
  rw [this]
  refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
  by_cases hij : i < j
  · simp only [hij, true_and]
    exact isClosed_eq (posCLM d N i).continuous (posCLM d N j).continuous
  · simp [hij]

/-- The energy is differentiable off collisions (and everywhere when `coupling = 0`). -/
theorem differentiableAt_gibbsEnergy {V : OneParticle d → ℝ} (hV : Differentiable ℝ V)
    (s coupling : ℝ) {X : ParticleConfig d N}
    (hX : coupling = 0 ∨ X ∉ CollisionSet d N) :
    DifferentiableAt ℝ (gibbsEnergy d N V s coupling) X := by
  have hVsum : DifferentiableAt ℝ (fun X : ParticleConfig d N => ∑ i, V (ParticlePosition X i)) X :=
    DifferentiableAt.fun_sum fun i _ => (hV _).comp X (posCLM d N i).differentiableAt
  unfold gibbsEnergy
  refine hVsum.add ?_
  rcases hX with h0 | hX
  · subst h0
    have : PairInteraction (d := d) (N := N) s 0 0 = fun _ => 0 := by
      funext Y; simp [PairInteraction]
    rw [this]; exact differentiableAt_const _
  · have hterm : ∀ i j : Fin N, DifferentiableAt ℝ (fun Y : ParticleConfig d N =>
        if i < j then RieszKernel s 0 (ParticlePosition Y i - ParticlePosition Y j) else 0) X := by
      intro i j
      by_cases hij : i < j
      · simp only [hij, if_true]
        have hz : ParticlePosition X i - ParticlePosition X j ≠ 0 := by
          intro h0; exact hX ⟨i, j, hij, sub_eq_zero.mp h0⟩
        have hfun : (fun Y : ParticleConfig d N =>
            RieszKernel s 0 (ParticlePosition Y i - ParticlePosition Y j)) =
            fun Y => ‖posCLM d N i Y - posCLM d N j Y‖ ^ (-s) * s⁻¹ := by
          funext Y; simp [RieszKernel, div_eq_mul_inv]
        rw [hfun]
        have hd : DifferentiableAt ℝ (fun Y : ParticleConfig d N =>
            posCLM d N i Y - posCLM d N j Y) X :=
          (posCLM d N i).differentiableAt.sub (posCLM d N j).differentiableAt
        exact ((hd.norm (𝕜 := ℝ) hz).rpow_const (Or.inl (norm_ne_zero_iff.mpr hz))).mul_const s⁻¹
      · simp only [hij, if_false]
        exact differentiableAt_const _
    show DifferentiableAt ℝ (fun Y : ParticleConfig d N => (coupling / (N : ℝ)) * ∑ i : Fin N,
      ∑ j : Fin N, if i < j then RieszKernel s 0 (ParticlePosition Y i - ParticlePosition Y j)
        else 0) X
    exact (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      hterm i j).const_mul _

/-- Off collisions (or for `coupling = 0`), `ρ = K e^{-U}`. -/
lemma gibbsDensity_eq_exp (V : OneParticle d → ℝ) (s coupling : ℝ) {X : ParticleConfig d N}
    (hX : coupling = 0 ∨ X ∉ CollisionSet d N) :
    gibbsDensity d N V s coupling X =
      ((GibbsPartition (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0)⁻¹ *
        (ReferencePartition V (fun _ => 1))⁻¹ ^ N) *
        Real.exp (-gibbsEnergy d N V s coupling X) := by
  have hIW : InteractionWeight s coupling 0 X = Real.exp (-PairInteraction s coupling 0 X) := by
    rcases hX with h0 | hX
    · subst h0; simp [InteractionWeight, PairInteraction]
    · unfold InteractionWeight
      by_cases h0 : coupling = 0
      · subst h0; simp [PairInteraction]
      · simp [h0, hX]
  unfold gibbsDensity gibbsEnergy refDensity
  rw [hIW, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    neg_add, Real.exp_add, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp only [one_mul]
  ring

/-- The key pointwise identity `Dρ = -ρ • DU`, valid at **every** configuration. -/
theorem fderiv_gibbsDensity {V : OneParticle d → ℝ} (hV : ContDiff ℝ 1 V) (s coupling : ℝ)
    (X : ParticleConfig d N) :
    fderiv ℝ (gibbsDensity d N V s coupling) X =
      -(gibbsDensity d N V s coupling X) • fderiv ℝ (gibbsEnergy d N V s coupling) X := by
  by_cases hX : coupling = 0 ∨ X ∉ CollisionSet d N
  · set K := (GibbsPartition (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0)⁻¹ *
        (ReferencePartition V (fun _ => 1))⁻¹ ^ N
    have hev : gibbsDensity d N V s coupling =ᶠ[𝓝 X]
        fun Y => K * Real.exp (-gibbsEnergy d N V s coupling Y) := by
      rcases hX with h0 | hX'
      · exact Eventually.of_forall fun Y => gibbsDensity_eq_exp V s coupling (Or.inl h0)
      · filter_upwards [isClosed_collisionSet.isOpen_compl.mem_nhds hX'] with Y hY
        exact gibbsDensity_eq_exp V s coupling (Or.inr hY)
    have hU := differentiableAt_gibbsEnergy (hV.differentiable one_ne_zero) s coupling hX
    have hder := ((hU.hasFDerivAt.neg).exp).const_mul K
    rw [(hder.congr_of_eventuallyEq hev).fderiv, gibbsDensity_eq_exp V s coupling hX]
    rw [smul_neg, smul_neg, smul_smul, neg_smul]
    rfl
  · push Not at hX
    obtain ⟨hc0, hXC⟩ := hX
    have hρ0 : gibbsDensity d N V s coupling X = 0 := by
      simp [gibbsDensity, InteractionWeight, hc0, hXC]
    have hmin : IsLocalMin (gibbsDensity d N V s coupling) X :=
      Eventually.of_forall fun Y => by
        rw [hρ0]; exact gibbsDensity_nonneg V s coupling Y
    rw [hmin.fderiv_eq_zero, hρ0, neg_zero, zero_smul]

end RieszPoincare.EuclidIBP
