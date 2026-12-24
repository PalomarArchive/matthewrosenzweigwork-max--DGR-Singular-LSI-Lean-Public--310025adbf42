module

public import RieszPoincare.Providers.SmoothCase.MBLogJensen.Unfold

@[expose] public section

set_option autoImplicit false

/-!
# Bounded weak gradient ⇒ Lipschitz representative on `𝕋^d`

Part of `eq:macrobnd#jensen-sup-bound` (L838–L853): if `∇h = F` in distributions on `𝕋^d`
(`MacroBnd.HasWeakGrad`) and `|F| ≤ L`, then `h` has a representative that is `L`-Lipschitz for
the torus distance.

Proof route (deviation from the source's one-line "W^{1,∞} = Lip"): lift `h` to the periodic
`H = h ∘ π` on `ℝ^d`, mollify with normed `ContDiffBump`s `ψ_n` (`rOut_n ≤ 1/8`).  The derivative
of `ψ_n ⋆ H` is computed by testing the weak-gradient identity against the smooth field
`v(t) = ψ_n(s(t - π x)) e` (periodization, `Unfold.lean`), giving `|∇(ψ_n ⋆ H)| ≤ L`.  Mathlib's
a.e. convergence of bump convolutions (`ae_convolution_tendsto_right_of_locallyIntegrable`)
yields `|H y - H y'| ≤ L |y - y'|` on a full, lattice-invariant set `S`, hence
`≤ L · torusDist`; the McShane infimum over `S` is the representative.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff RealInnerProductSpace Convolution

namespace RieszPoincare.Providers.SmoothCase.MBLogJensen

open RieszPoincareDraft RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel
open RieszPoincare.Providers.SmoothCase.MacroBnd (HasWeakGrad SmoothField)

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Derivative of an even function: `Dψ(-y) e = -Dψ(y) e`. -/
lemma fderiv_even {ψ : (E d) → ℝ} (hψ : Differentiable ℝ ψ) (hψe : ∀ y, ψ (-y) = ψ y)
    (y e : E d) : fderiv ℝ ψ (-y) e = -(fderiv ℝ ψ y e) := by
  have h1 : HasFDerivAt ψ ((fderiv ℝ ψ (-y)).comp (-ContinuousLinearMap.id ℝ (E d))) y := by
    have := (hψ (-y)).hasFDerivAt.comp y ((hasFDerivAt_id y).neg)
    have heq : (ψ ∘ Neg.neg : (E d) → ℝ) = ψ := funext fun z => by simp [hψe]
    rwa [heq] at this
  have := congrArg (fun L => L e) h1.fderiv
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.coe_id', id_eq, map_neg] at this
  linarith

/-- Divergence of a field `P(z) e` (scalar lift `P` times a constant vector). -/
lemma torusDiv_smul_const {P : (E d) → ℝ} (hP : Differentiable ℝ P) (e : E d)
    {v : UnitAddTorus (Fin d) → E d} (hv : ∀ z, v (torusProj d z) = P z • e)
    (t : UnitAddTorus (Fin d)) : torusDiv v t = fderiv ℝ P (torusRep d t) e := by
  unfold torusDiv
  have hj : ∀ j, (fun z => v (torusProj d z) j) = fun z => P z * e j := fun j =>
    funext fun z => by rw [hv]; simp [smul_eq_mul]
  simp_rw [hj]
  simp_rw [fderiv_mul_const (hP _), ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [RieszPoincare.Providers.TorusIBP.clm_apply_eq_sum (fderiv ℝ P (torusRep d t)) e]

/-- Support bound for the derivative of a function supported in `ball 0 r`. -/
lemma norm_le_of_fderiv_ne_zero {ψ : (E d) → ℝ} {r : ℝ} (hψs : ∀ y, ψ y ≠ 0 → ‖y‖ < r)
    {y : E d} (hy : fderiv ℝ ψ y ≠ 0) : ‖y‖ ≤ r := by
  have h1 : y ∈ tsupport ψ := support_fderiv_subset ℝ hy
  have h2 : Function.support ψ ⊆ Metric.closedBall 0 r := fun z hz => by
    simpa using (hψs z hz).le
  have h3 : tsupport ψ ⊆ Metric.closedBall 0 r := closure_minimal h2 Metric.isClosed_closedBall
  simpa using h3 h1

/-- **Core identity**: `∫ Dψ(x - y) e · H(y) dy = ∫_{𝕋^d} ψ(s(t - π x)) ⟨F(t), e⟩ dt` for an even
smooth `ψ` supported in `ball 0 (1/8)`, when `∇h = F` weakly. -/
theorem conv_deriv_identity {h : UnitAddTorus (Fin d) → ℝ} {F : UnitAddTorus (Fin d) → E d}
    (hW : HasWeakGrad h F) (hhm : Measurable h) {ψ : (E d) → ℝ} (hψc : ContDiff ℝ ∞ ψ)
    (hψs : ∀ y, ψ y ≠ 0 → ‖y‖ < 1 / 8) (hψe : ∀ y, ψ (-y) = ψ y) (x e : E d) :
    ∫ y, fderiv ℝ ψ (x - y) e * h (torusProj d y) =
      ∫ t, ψ (shortLift d (t - torusProj d x)) * ⟪F t, e⟫ := by
  have hψd : Differentiable ℝ ψ := hψc.differentiable (by simp)
  have hψs4 : ∀ y, ψ y ≠ 0 → ‖y‖ < 1 / 4 := fun y hy => by linarith [hψs y hy]
  have hfc : Continuous (fderiv ℝ ψ) := hψc.continuous_fderiv (by simp)
  have hU := integral_unfold x (f := fun y => fderiv ℝ ψ (x - y) e) (G := h)
    ((hfc.comp (continuous_const.sub continuous_id)).clm_apply continuous_const).measurable
    (fun y hy => by
      have h1 : fderiv ℝ ψ (x - y) ≠ 0 := fun h0 => hy (by simp [h0])
      have := norm_le_of_fderiv_ne_zero hψs h1
      rw [norm_sub_rev] at this
      linarith) hhm
  rw [hU]
  -- the test field
  set v : UnitAddTorus (Fin d) → E d := fun t => ψ (shortLift d (t - torusProj d x)) • e with hv
  have hvl : ∀ z, v (torusProj d z) = per ψ (z - x) • e := fun z => by
    simp only [hv, per, TorusPair.torusProj_sub]
  have hPd : Differentiable ℝ (fun z => per ψ (z - x)) :=
    ((contDiff_per hψs4 hψc).differentiable (by simp)).comp
      (differentiable_id.sub (differentiable_const _))
  have hvs : SmoothField v := by
    unfold SmoothField
    simp_rw [hvl]
    exact ((contDiff_per hψs4 hψc).comp (contDiff_id.sub contDiff_const)).smul contDiff_const
  have hdiv : ∀ t, torusDiv v t = fderiv ℝ ψ (shortLift d (t - torusProj d x)) e := fun t => by
    rw [torusDiv_smul_const hPd e hvl, fderiv_comp_sub, fderiv_per hψs4,
      TorusPair.torusProj_sub, torusProj_torusRep]
  have hw := hW.2.2 v hvs
  simp_rw [hdiv] at hw
  have hl : ∀ t, fderiv ℝ ψ (x - (x + shortLift d (t - torusProj d x))) e * h t =
      -(h t * fderiv ℝ ψ (shortLift d (t - torusProj d x)) e) := fun t => by
    rw [sub_add_cancel_left, fderiv_even hψd hψe]; ring
  simp_rw [hl]
  rw [integral_neg, hw, neg_neg]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [hv, inner_smul_right]

lemma continuous_torusProj' (d : ℕ) : Continuous (torusProj d) := by
  unfold torusProj
  exact continuous_pi fun j =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))

/-- The periodic lift of an integrable measurable function is locally integrable. -/
lemma locallyIntegrable_lift {h : UnitAddTorus (Fin d) → ℝ} (hhm : Measurable h)
    (hi : Integrable h) : LocallyIntegrable (fun y => h (torusProj d y)) volume := by
  intro x
  refine ⟨Metric.ball x (1 / 4), Metric.ball_mem_nhds x (by norm_num), ?_⟩
  have hHm : Measurable fun y : E d => h (torusProj d y) :=
    hhm.comp (continuous_torusProj' d).measurable
  refine ⟨hHm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  set f : (E d) → ℝ≥0∞ := (Metric.ball x (1 / 4)).indicator fun _ => 1 with hf
  have e1 : ∫⁻ y in Metric.ball x (1 / 4), ‖h (torusProj d y)‖ₑ =
      ∫⁻ y, f y * ‖h (torusProj d (y))‖ₑ := by
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Metric.ball x (1 / 4)
    · rw [hf, Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_mul]
    · rw [hf, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  rw [e1, lintegral_unfold x (f := f) (G := fun t => ‖h t‖ₑ)
    (measurable_const.indicator Metric.isOpen_ball.measurableSet)
    (fun y hy => by
      have : y ∈ Metric.ball x (1 / 4) := by
        by_contra hn; exact hy (by rw [hf, Set.indicator_of_notMem hn])
      rw [Metric.mem_ball, dist_eq_norm] at this
      linarith) hhm.enorm]
  refine lt_of_le_of_lt (lintegral_mono fun t => ?_) hi.2
  have : f (x + shortLift d (t - torusProj d x)) ≤ 1 := by
    simp only [hf]; exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
  calc f (x + shortLift d (t - torusProj d x)) * ‖h t‖ₑ ≤ 1 * ‖h t‖ₑ := by gcongr
    _ = ‖h t‖ₑ := one_mul _

/-- **Mollified Lipschitz bound**: `|∇(ψ ⋆ H)| ≤ L` for a normed bump `ψ` with `rOut ≤ 1/8`. -/
theorem moll_lipschitz {h : UnitAddTorus (Fin d) → ℝ} {F : UnitAddTorus (Fin d) → E d}
    (hW : HasWeakGrad h F) (hhm : Measurable h) {Lb : ℝ} (hLb : 0 ≤ Lb)
    (hF : ∀ t, ‖F t‖ ≤ Lb) (φ : ContDiffBump (0 : E d)) (hφ : φ.rOut ≤ 1 / 8) (x y : E d) :
    ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => h (torusProj d y))) x -
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y => h (torusProj d y))) y‖ ≤ Lb * ‖x - y‖ := by
  set ψ := φ.normed volume with hψdef
  set H : (E d) → ℝ := fun y => h (torusProj d y) with hH
  have hψc : ContDiff ℝ ∞ ψ := φ.contDiff_normed
  have hψs : ∀ y, ψ y ≠ 0 → ‖y‖ < 1 / 8 := fun y hy => by
    have : y ∈ Function.support ψ := hy
    rw [hψdef, φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at this
    linarith
  have hψe : ∀ y, ψ (-y) = ψ y := fun y => φ.normed_neg y
  have hHli : LocallyIntegrable H volume := locallyIntegrable_lift hhm hW.1
  set L' := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip with hL'
  have hflip : (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) = H ⋆[L', volume] ψ :=
    (convolution_flip _).symm
  rw [hflip]
  have hcs : HasCompactSupport ψ := φ.hasCompactSupport_normed
  have hD : ∀ z, HasFDerivAt (H ⋆[L', volume] ψ)
      ((H ⋆[L'.precompR (E d), volume] fderiv ℝ ψ) z) z := fun z =>
    hcs.hasFDerivAt_convolution_right L' hHli (hψc.of_le (by simp)) z
  -- bound on `∫ ψ(s(t - π z))`
  have hfc : Continuous (fderiv ℝ ψ) := hψc.continuous_fderiv (by simp)
  set C := 1 / volume.real (Metric.closedBall (0 : E d) φ.rIn) with hC
  have hψle : ∀ y, ψ y ≤ C := fun y => φ.normed_le_div_measure_closedBall_rIn volume y
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => φ.nonneg_normed y
  have hbound : ∀ z, ‖(H ⋆[L'.precompR (E d), volume] fderiv ℝ ψ) z‖ ≤ Lb := by
    intro z
    refine ContinuousLinearMap.opNorm_le_bound _ hLb fun e => ?_
    rw [convolution_precompR_apply L' hHli (hcs.fderiv ℝ) hfc z e]
    have hconv : (H ⋆[L', volume] fun a => fderiv ℝ ψ a e) z =
        ∫ y, fderiv ℝ ψ (z - y) e * h (torusProj d y) := by
      rw [convolution_def]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [hL', hH, smul_eq_mul, mul_comm]
    rw [hconv, conv_deriv_identity hW hhm hψc hψs hψe z e]
    set c : UnitAddTorus (Fin d) → E d := fun t => shortLift d (t - torusProj d z) with hc
    have hcm : Measurable c := measurable_shortLift.comp (measurable_id.sub_const _)
    have hψcm : Measurable fun t => ψ (c t) := hψc.continuous.measurable.comp hcm
    haveI := torus_volume_isProbability d
    have hint : Integrable (fun t => ψ (c t)) := by
      refine Integrable.mono' (integrable_const C) hψcm.aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      rw [Real.norm_of_nonneg (hψ0 _)]; exact hψle _
    have hone : ∫ t, ψ (c t) = 1 := by
      have hU := integral_unfold z (f := fun y => ψ (z - y)) (G := fun _ => (1 : ℝ))
        (hψc.continuous.comp (continuous_const.sub continuous_id)).measurable
        (fun y hy => by
          have := hψs _ hy; rw [norm_sub_rev] at this; linarith) measurable_const
      simp only [mul_one, sub_add_cancel_left, hψe] at hU
      rw [← hU, integral_sub_left_eq_self (fun y => ψ y) volume z]
      exact φ.integral_normed
    calc ‖∫ t, ψ (c t) * ⟪F t, e⟫‖ ≤ ∫ t, ψ (c t) * (Lb * ‖e‖) := by
          refine norm_integral_le_of_norm_le (hint.mul_const _) (ae_of_all _ fun t => ?_)
          rw [norm_mul, Real.norm_of_nonneg (hψ0 _)]
          refine mul_le_mul_of_nonneg_left ?_ (hψ0 _)
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hF t) (norm_nonneg _))
      _ = Lb * ‖e‖ := by rw [integral_mul_const, hone, one_mul]
  have := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hD z).hasFDerivWithinAt) (fun z _ => hbound z) (mem_univ y) (mem_univ x)
  exact this

/-- The bump family `rIn = 1/(16(n+1))`, `rOut = 1/(8(n+1))`. -/
noncomputable def bump (d : ℕ) (n : ℕ) : ContDiffBump (0 : E d) where
  rIn := 1 / (16 * ((n : ℝ) + 1))
  rOut := 1 / (8 * ((n : ℝ) + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < n + 1 := by positivity
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

lemma bump_rOut_le (n : ℕ) : (bump d n).rOut ≤ 1 / 8 := by
  show 1 / (8 * ((n : ℝ) + 1)) ≤ 1 / 8
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma bump_rOut_tendsto : Tendsto (fun n => (bump d n).rOut) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 8)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  show 1 / 8 * (1 / ((n : ℝ) + 1)) = 1 / (8 * ((n : ℝ) + 1))
  rw [one_div_mul_one_div]

lemma bump_ratio (n : ℕ) : (bump d n).rOut ≤ 2 * (bump d n).rIn := by
  show 1 / (8 * ((n : ℝ) + 1)) ≤ 2 * (1 / (16 * ((n : ℝ) + 1)))
  have : (0 : ℝ) < n + 1 := by positivity
  rw [mul_one_div, show (16 : ℝ) * ((n : ℝ) + 1) = 2 * (8 * ((n : ℝ) + 1)) by ring,
    div_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0), one_div]

lemma lift_periodic (h : UnitAddTorus (Fin d) → ℝ) (y k : E d) (hk : torusProj d k = 0) :
    h (torusProj d (y + k)) = h (torusProj d y) := by
  rw [TorusPair.torusProj_add, hk, add_zero]

lemma conv_periodic (ψ : (E d) → ℝ) (h : UnitAddTorus (Fin d) → ℝ) (y k : E d)
    (hk : torusProj d k = 0) :
    (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => h (torusProj d y))) (y + k) =
      (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => h (torusProj d y))) y := by
  simp only [convolution_lsmul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [add_sub_right_comm, lift_periodic h _ _ hk]

/-- Lipschitz representative, measurable case. -/
theorem lipschitz_rep_of_measurable {h : UnitAddTorus (Fin d) → ℝ}
    {F : UnitAddTorus (Fin d) → E d} {Lb : ℝ} (hLb : 0 ≤ Lb) (hW : HasWeakGrad h F)
    (hhm : Measurable h) (hF : ∀ t, ‖F t‖ ≤ Lb) :
    ∃ h' : UnitAddTorus (Fin d) → ℝ, (∀ x y, |h' x - h' y| ≤ Lb * torusDist x y) ∧
      h' =ᵐ[volume] h := by
  set H : (E d) → ℝ := fun y => h (torusProj d y) with hH
  have hHli : LocallyIntegrable H volume := locallyIntegrable_lift hhm hW.1
  set Hn : ℕ → (E d) → ℝ :=
    fun n => (bump d n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H with hHn
  have hconv : ∀ᵐ y ∂(volume : Measure (E d)), Tendsto (fun n => Hn n y) atTop (𝓝 (H y)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) bump_rOut_tendsto
      (Eventually.of_forall bump_ratio) hHli
  have hlip : ∀ n y y', |Hn n y - Hn n y'| ≤ Lb * ‖y - y'‖ := fun n y y' => by
    rw [← Real.norm_eq_abs]
    exact moll_lipschitz hW hhm hLb hF (bump d n) (bump_rOut_le n) y y'
  have hper : ∀ n y k, torusProj d k = 0 → Hn n (y + k) = Hn n y := fun n y k hk =>
    conv_periodic _ h y k hk
  have hHper : ∀ y k, torusProj d k = 0 → H (y + k) = H y := fun y k hk =>
    lift_periodic h y k hk
  set S : Set (E d) := {y | Tendsto (fun n => Hn n y) atTop (𝓝 (H y))} with hS
  have hSinv : ∀ y ∈ S, ∀ k, torusProj d k = 0 → y + k ∈ S := fun y hy k hk => by
    simp only [hS, Set.mem_setOf_eq] at hy ⊢
    simp_rw [hper _ y k hk, hHper y k hk]
    exact hy
  have hSlip : ∀ y ∈ S, ∀ y' ∈ S, |H y - H y'| ≤ Lb * ‖y - y'‖ := fun y hy y' hy' =>
    le_of_tendsto' ((Filter.Tendsto.sub hy hy').abs) fun n => hlip n y y'
  have hSdist : ∀ y ∈ S, ∀ y' ∈ S,
      |H y - H y'| ≤ Lb * torusDist (torusProj d y) (torusProj d y') := by
    intro y hy y' hy'
    set c := shortLift d (torusProj d y - torusProj d y') with hc
    set k := (y - y') - c with hk
    have hkp : torusProj d k = 0 := by
      rw [hk, TorusPair.torusProj_sub, TorusPair.torusProj_sub, hc, torusProj_shortLift,
        sub_self]
    have h1 := hSlip y hy (y' + k) (hSinv y' hy' k hkp)
    rw [hHper y' k hkp] at h1
    have h2 : y - (y' + k) = c := by rw [hk]; abel
    rw [h2] at h1
    rwa [torusDist_eq]
  obtain ⟨y₀, hy₀⟩ := hconv.exists
  haveI : Nonempty S := ⟨⟨y₀, hy₀⟩⟩
  set h' : UnitAddTorus (Fin d) → ℝ :=
    fun p => ⨅ y : S, (H y + Lb * torusDist p (torusProj d y)) with hh'
  have hbdd : ∀ p, BddBelow (range fun y : S => H y + Lb * torusDist p (torusProj d y)) := by
    intro p
    refine ⟨H y₀ - Lb * Real.sqrt d, ?_⟩
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    have h1 := (abs_le.mp (hSdist y hy y₀ hy₀)).1
    have h2 := mul_le_mul_of_nonneg_left (torusDist_le_sqrt (torusProj d y) (torusProj d y₀)) hLb
    have h3 := mul_nonneg hLb (torusDist_nonneg p (torusProj d y))
    linarith
  have hval : ∀ y ∈ S, h' (torusProj d y) = H y := by
    intro y hy
    refine le_antisymm ?_ (le_ciInf fun y' => ?_)
    · have := ciInf_le (hbdd (torusProj d y)) ⟨y, hy⟩
      simpa [torusDist_self] using this
    · have := (abs_le.mp (hSdist y hy y'.1 y'.2)).2
      linarith
  have hone : ∀ p q, h' p ≤ h' q + Lb * torusDist p q := by
    intro p q
    have : h' p - Lb * torusDist p q ≤ h' q := by
      refine le_ciInf fun y => ?_
      have h1 : h' p ≤ H y + Lb * torusDist p (torusProj d y) := ciInf_le (hbdd p) y
      have h2 := mul_le_mul_of_nonneg_left (torusDist_triangle p q (torusProj d y)) hLb
      linarith
    linarith
  have hlip' : ∀ x y, |h' x - h' y| ≤ Lb * torusDist x y := fun x y =>
    abs_sub_le_iff.mpr ⟨by linarith [hone x y], by
      have := hone y x; rw [torusDist_comm] at this; linarith⟩
  refine ⟨h', hlip', ?_⟩
  -- measurability of `h'`
  have hcont : Continuous fun y : E d => h' (torusProj d y) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨Lb, hLb⟩) fun a b => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    refine (hlip' _ _).trans (mul_le_mul_of_nonneg_left ?_ hLb)
    rw [torusDist_eq]
    exact norm_shortLift_le (by rw [TorusPair.torusProj_sub])
  have hmeas : Measurable h' := by
    have : h' = (fun y => h' (torusProj d y)) ∘ torusRep d :=
      funext fun p => by simp [torusProj_torusRep]
    rw [this]
    exact hcont.measurable.comp (torusRep_measurable d)
  rw [Filter.EventuallyEq, ← measurePreserving_coverMap.map_eq,
    ae_map_iff measurePreserving_coverMap.measurable.aemeasurable
      (measurableSet_eq_fun hmeas hhm), ← Measure.restrict_pi_pi]
  refine ae_restrict_of_ae ?_
  have hS' : ∀ᵐ u ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)),
      (WithLp.toLp 2 u : E d) ∈ S :=
    (PiLp.volume_preserving_toLp (Fin d)).quasiMeasurePreserving.ae hconv
  filter_upwards [hS'] with u hu
  rw [coverMap_eq_torusProj, hval _ hu]

/-- **Bounded weak gradient ⇒ Lipschitz representative** (`eq:macrobnd#jensen-sup-bound`,
first clause). -/
theorem lipschitz_rep {h : UnitAddTorus (Fin d) → ℝ} {F : UnitAddTorus (Fin d) → E d}
    {Lb : ℝ} (hLb : 0 ≤ Lb) (hW : HasWeakGrad h F) (hF : ∀ t, ‖F t‖ ≤ Lb) :
    ∃ h' : UnitAddTorus (Fin d) → ℝ, (∀ x y, |h' x - h' y| ≤ Lb * torusDist x y) ∧
      h' =ᵐ[volume] h := by
  have hsm := hW.1.aestronglyMeasurable
  set hm := hsm.mk h with hhm
  have hmm : Measurable hm := hsm.stronglyMeasurable_mk.measurable
  have hae : h =ᵐ[volume] hm := hsm.ae_eq_mk
  have hW' : HasWeakGrad hm F := by
    refine ⟨hW.1.congr hae, hW.2.1, fun v hv => ?_⟩
    rw [← hW.2.2 v hv]
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht
    rw [ht]
  obtain ⟨h', h1, h2⟩ := lipschitz_rep_of_measurable hLb hW' hmm hF
  exact ⟨h', h1, h2.trans hae.symm⟩

end RieszPoincare.Providers.SmoothCase.MBLogJensen
