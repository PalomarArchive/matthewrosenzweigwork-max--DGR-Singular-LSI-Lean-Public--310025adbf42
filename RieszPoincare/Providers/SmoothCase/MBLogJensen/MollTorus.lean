module

public import RieszPoincare.Providers.SmoothCase.MBLogJensen.SmoothIBP

@[expose] public section

set_option autoImplicit false

/-!
# Mollification on `𝕋^d`: `L¹` convergence and derivatives

`moll n f = K_n ⋆ f` (Haar convolution on `𝕋^d`) with `K_n(q) = ψ_n(s(q))`, `ψ_n` the normed bump
of `LipRep.bump`.  We prove
* `moll_lift`: the lift of `moll n f` is the Euclidean convolution `ψ_n ⋆ (f ∘ π)`;
* `integral_norm_moll_le`: `‖K_n ⋆ f‖₁ ≤ ‖f‖₁`;
* `moll_tendsto_L1`: `‖K_n ⋆ f - f‖₁ → 0` for `f ∈ L¹(𝕋^d; X)` (density of bounded continuous
  functions, Mathlib);
* `moll_fderiv`: if `∇h = F` weakly then `D(ψ_n ⋆ (h ∘ π))(x) e = ⟪(K_n ⋆ F)(π x), e⟫`.
Infrastructure for `eq:macrobnd#log-density-H1`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff RealInnerProductSpace Convolution BoundedContinuousFunction

namespace RieszPoincare.Providers.SmoothCase.MBLogJensen

open RieszPoincareDraft RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel
open RieszPoincare.Providers.SmoothCase.MacroBnd (HasWeakGrad SmoothField)

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Unfolding**, vector-valued form. -/
theorem integral_unfold_smul (x : E d) {f : (E d) → ℝ} (hfm : Measurable f)
    (hf : ∀ y, f y ≠ 0 → ‖y - x‖ < 1 / 2) {G : UnitAddTorus (Fin d) → X}
    (hG : StronglyMeasurable G) :
    ∫ y, f y • G (torusProj d y) = ∫ t, f (x + shortLift d (t - torusProj d x)) • G t := by
  set K : (E d) → X := fun u => f (x + u) • G (torusProj d (x + u)) with hK
  set Ψ : UnitAddTorus (Fin d) → X :=
    fun t => f (x + shortLift d t) • G (torusProj d x + t) with hΨ
  have e1 : ∫ y, f y • G (torusProj d y) = ∫ u, K u :=
    (integral_add_left_eq_self (fun y => f y • G (torusProj d y)) x).symm
  have e2 : ∫ u, K u = ∫ u : Fin d → ℝ, K (WithLp.toLp 2 u) :=
    ((PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding K).symm
  have e3 : ∫ u : Fin d → ℝ, K (WithLp.toLp 2 u) = ∫ u in box d, K (WithLp.toLp 2 u) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    have h := half_le_norm_of_not_mem_box hu
    have : f (x + WithLp.toLp 2 u) = 0 := by
      by_contra hne
      have := hf _ hne
      rw [add_sub_cancel_left] at this
      linarith
    simp [hK, this]
  have e4 : ∫ u in box d, K (WithLp.toLp 2 u) = ∫ u in box d, Ψ (coverMap d u) := by
    refine setIntegral_congr_fun measurableSet_box fun u hu => ?_
    simp only [hK, hΨ]
    rw [box_aux hf hu, TorusPair.torusProj_add, coverMap_eq_torusProj]
  have hΨm : StronglyMeasurable Ψ :=
    (hfm.comp (measurable_const.add measurable_shortLift)).stronglyMeasurable.smul
      (hG.comp_measurable (measurable_const_add _))
  have e5 : ∫ u in box d, Ψ (coverMap d u) = ∫ t, Ψ t := by
    rw [box, show (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ => volume from rfl,
      Measure.restrict_pi_pi, ← measurePreserving_coverMap.map_eq]
    exact (integral_map measurePreserving_coverMap.measurable.aemeasurable
      hΨm.aestronglyMeasurable).symm
  have e6 : ∫ t, Ψ t = ∫ t, Ψ (t - torusProj d x) :=
    (integral_sub_right_eq_self Ψ (torusProj d x)).symm
  rw [e1, e2, e3, e4, e5, e6]
  simp only [hΨ, add_sub_cancel]

/-! ### The kernels -/

/-- Haar measure on `𝕋^d` is negation-invariant (regular Haar measure on an abelian group). -/
instance torus_isNegInvariant (d : ℕ) :
    (volume : Measure (UnitAddTorus (Fin d))).IsNegInvariant := by
  have : (volume : Measure (UnitAddTorus (Fin d))).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact MeasureTheory.Measure.IsAddHaarMeasure.isNegInvariant_of_regular (μ := volume)

/-- The normed Euclidean bump `ψ_n`. -/
noncomputable abbrev psi (d n : ℕ) : (E d) → ℝ := (bump d n).normed volume

/-- The torus kernel `K_n(q) = ψ_n(s(q))`. -/
noncomputable def Kn (d n : ℕ) (q : UnitAddTorus (Fin d)) : ℝ := psi d n (shortLift d q)

/-- Torus mollification `moll n f = K_n ⋆ f`. -/
noncomputable def moll (n : ℕ) (f : UnitAddTorus (Fin d) → X) : UnitAddTorus (Fin d) → X :=
  Kn d n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

lemma psi_supp (n : ℕ) (y : E d) (hy : psi d n y ≠ 0) : ‖y‖ < 1 / 8 := by
  have : y ∈ Function.support (psi d n) := hy
  rw [psi, (bump d n).support_normed_eq, Metric.mem_ball, dist_zero_right] at this
  linarith [bump_rOut_le (d := d) n]

lemma psi_even (n : ℕ) (y : E d) : psi d n (-y) = psi d n y := (bump d n).normed_neg y

lemma psi_nonneg (n : ℕ) (y : E d) : 0 ≤ psi d n y := (bump d n).nonneg_normed y

lemma psi_le (n : ℕ) (y : E d) :
    psi d n y ≤ 1 / volume.real (Metric.closedBall (0 : E d) (bump d n).rIn) :=
  (bump d n).normed_le_div_measure_closedBall_rIn volume y

lemma Kn_nonneg (n : ℕ) (q : UnitAddTorus (Fin d)) : 0 ≤ Kn d n q := psi_nonneg n _

lemma Kn_measurable (n : ℕ) : Measurable (Kn d n) :=
  (bump d n).continuous_normed.measurable.comp measurable_shortLift

lemma Kn_even (n : ℕ) (q : UnitAddTorus (Fin d)) : Kn d n (-q) = Kn d n q := by
  unfold Kn
  by_cases h1 : psi d n (shortLift d q) = 0
  · by_cases h2 : psi d n (shortLift d (-q)) = 0
    · rw [h1, h2]
    · exfalso
      have hn := psi_supp n _ h2
      have : shortLift d q = -shortLift d (-q) := by
        rw [← shortLift_torusProj_of_norm (a := -shortLift d (-q)) (by rw [norm_neg]; linarith),
          TorusPair.torusProj_neg, torusProj_shortLift, neg_neg]
      apply h2
      rw [← h1, this, psi_even]
  · have hn := psi_supp n _ h1
    have : shortLift d (-q) = -shortLift d q := by
      rw [← shortLift_torusProj_of_norm (a := -shortLift d q) (by rw [norm_neg]; linarith),
        TorusPair.torusProj_neg, torusProj_shortLift]
    rw [this, psi_even]

lemma Kn_integral (n : ℕ) : ∫ t, Kn d n t = 1 := by
  have := integral_unfold (0 : E d) (f := psi d n) (G := fun _ => (1 : ℝ))
    (bump d n).continuous_normed.measurable
    (fun y hy => by rw [sub_zero]; linarith [psi_supp n y hy]) measurable_const
  simp only [mul_one, zero_add, torusProj_zero, sub_zero] at this
  show ∫ t, psi d n (shortLift d t) = 1
  rw [← this]
  exact (bump d n).integral_normed

lemma Kn_integrable (n : ℕ) : Integrable (Kn d n) := by
  haveI := torus_volume_isProbability d
  refine Integrable.mono'
    (integrable_const (1 / volume.real (Metric.closedBall (0 : E d) (bump d n).rIn)))
    (Kn_measurable n).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [Real.norm_of_nonneg (Kn_nonneg n q)]
  exact psi_le n _

lemma integrable_Kn_smul (n : ℕ) (p : UnitAddTorus (Fin d)) {f : UnitAddTorus (Fin d) → X}
    (hf : Integrable f) : Integrable fun t => Kn d n (p - t) • f t := by
  refine Integrable.mono' (hf.norm.const_mul
    (1 / volume.real (Metric.closedBall (0 : E d) (bump d n).rIn)))
    (((Kn_measurable n).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Kn_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (psi_le n _) (norm_nonneg _)

lemma moll_apply (n : ℕ) (f : UnitAddTorus (Fin d) → X) (p : UnitAddTorus (Fin d)) :
    moll n f p = ∫ t, Kn d n (p - t) • f t := convolution_lsmul_swap

/-- The lift of `moll n f` is the Euclidean mollification of the lift. -/
theorem moll_lift (n : ℕ) {f : UnitAddTorus (Fin d) → X} (hf : StronglyMeasurable f) (x : E d) :
    moll n f (torusProj d x) =
      (psi d n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => f (torusProj d y)) x := by
  rw [moll_apply, convolution_lsmul_swap,
    integral_unfold_smul x (f := fun y => psi d n (x - y))
      ((bump d n).continuous_normed.comp (continuous_const.sub continuous_id)).measurable
      (fun y hy => by have := psi_supp n _ hy; rw [norm_sub_rev] at this; linarith) hf]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [sub_add_cancel_left, psi_even, ← neg_sub t (torusProj d x), Kn_even]
  rfl

lemma moll_integrable (n : ℕ) {f : UnitAddTorus (Fin d) → X} (hf : Integrable f) :
    Integrable (moll n f) :=
  (Kn_integrable n).integrable_convolution _ hf

lemma moll_sub (n : ℕ) {f g : UnitAddTorus (Fin d) → X} (hf : Integrable f)
    (hg : Integrable g) (p : UnitAddTorus (Fin d)) :
    moll n f p - moll n g p = moll n (f - g) p := by
  rw [moll_apply, moll_apply, moll_apply,
    ← integral_sub (integrable_Kn_smul n p hf) (integrable_Kn_smul n p hg)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp [smul_sub]

/-- `‖K_n ⋆ h‖₁ ≤ ‖h‖₁`. -/
theorem integral_norm_moll_le (n : ℕ) {h : UnitAddTorus (Fin d) → X} (hh : Integrable h) :
    ∫ p, ‖moll n h p‖ ≤ ∫ p, ‖h p‖ := by
  haveI := torus_volume_isProbability d
  have hb : ∀ p, ‖moll n h p‖ ≤
      (Kn d n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun t => ‖h t‖) p := fun p => by
    rw [moll, convolution_lsmul, convolution_lsmul]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [norm_smul, Real.norm_of_nonneg (Kn_nonneg _ _), smul_eq_mul]
  have hI : Integrable (Kn d n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun t => ‖h t‖) :=
    (Kn_integrable n).integrable_convolution _ hh.norm
  calc ∫ p, ‖moll n h p‖
      ≤ ∫ p, (Kn d n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun t => ‖h t‖) p :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hI (ae_of_all _ hb)
    _ = ∫ p, ‖h p‖ := by
        rw [integral_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) (Kn_integrable n) hh.norm,
          Kn_integral]
        simp

lemma norm_moll_le_of_bound (n : ℕ) {g : UnitAddTorus (Fin d) → X} {C : ℝ}
    (hg : ∀ t, ‖g t‖ ≤ C) (p : UnitAddTorus (Fin d)) : ‖moll n g p‖ ≤ C := by
  rw [moll, convolution_lsmul]
  calc ‖∫ t, Kn d n t • g (p - t)‖ ≤ ∫ t, Kn d n t * C := by
        refine norm_integral_le_of_norm_le ((Kn_integrable n).mul_const _)
          (ae_of_all _ fun t => ?_)
        rw [norm_smul, Real.norm_of_nonneg (Kn_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hg _) (Kn_nonneg _ _)
    _ = C := by rw [integral_mul_const, Kn_integral, one_mul]

/-- Pointwise convergence for continuous functions. -/
lemma moll_tendsto_of_continuous {g : UnitAddTorus (Fin d) → X} (hg : Continuous g)
    (p : UnitAddTorus (Fin d)) : Tendsto (fun n => moll n g p) atTop (𝓝 (g p)) := by
  obtain ⟨x, rfl⟩ : ∃ x, torusProj d x = p := ⟨_, torusProj_torusRep d p⟩
  simp_rw [moll_lift _ hg.stronglyMeasurable]
  exact ContDiffBump.convolution_tendsto_right_of_continuous bump_rOut_tendsto
    (hg.comp (continuous_torusProj' d)) x

lemma moll_tendsto_L1_of_bcf (g : UnitAddTorus (Fin d) →ᵇ X) :
    Tendsto (fun n => ∫ p, ‖moll n g p - g p‖) atTop (𝓝 0) := by
  haveI := torus_volume_isProbability d
  have hgi : Integrable (g : UnitAddTorus (Fin d) → X) :=
    Integrable.mono' (integrable_const ‖g‖) g.continuous.aestronglyMeasurable
      (ae_of_all _ fun t => g.norm_coe_le_norm t)
  have := tendsto_integral_of_dominated_convergence (fun _ => 2 * ‖g‖)
    (F := fun n p => ‖moll n g p - g p‖) (f := fun _ => (0 : ℝ))
    (fun n => ((moll_integrable n hgi).sub hgi).norm.aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ fun p => by
      rw [norm_norm]
      refine (norm_sub_le _ _).trans ?_
      have h1 := norm_moll_le_of_bound n (fun t => g.norm_coe_le_norm t) p
      have h2 := g.norm_coe_le_norm p
      linarith)
    (ae_of_all _ fun p => by
      have := ((moll_tendsto_of_continuous g.continuous p).sub
        (tendsto_const_nhds (x := g p))).norm
      simpa using this)
  simpa using this

/-- **`L¹` convergence of torus mollification.** -/
theorem moll_tendsto_L1 {f : UnitAddTorus (Fin d) → X} (hf : Integrable f) :
    Tendsto (fun n => ∫ p, ‖moll n f p - f p‖) atTop (𝓝 0) := by
  haveI := torus_volume_isProbability d
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg1, hgi⟩ := hf.exists_boundedContinuous_integral_sub_le (ε := ε / 4)
    (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (moll_tendsto_L1_of_bcf g) (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hN' := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hN' ⊢
  have hfg : Integrable (f - (g : UnitAddTorus (Fin d) → X)) := hf.sub hgi
  have hpt : ∀ p, ‖moll n f p - f p‖ ≤
      ‖moll n (f - (g : UnitAddTorus (Fin d) → X)) p‖ + ‖moll n g p - g p‖ + ‖f p - g p‖ :=
      fun p => by
    have : moll n f p - f p = moll n (f - (g : UnitAddTorus (Fin d) → X)) p +
        (moll n g p - g p) - (f p - g p) := by
      rw [← moll_sub n hf hgi p]; abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_add_le (moll n (f - (g : UnitAddTorus (Fin d) → X)) p) (moll n g p - g p)]
  have hI1 : Integrable fun p => ‖moll n (f - (g : UnitAddTorus (Fin d) → X)) p‖ :=
    (moll_integrable n hfg).norm
  have hI2 : Integrable fun p => ‖moll n g p - g p‖ := ((moll_integrable n hgi).sub hgi).norm
  have hI3 : Integrable fun p => ‖f p - g p‖ := hfg.norm
  calc ∫ p, ‖moll n f p - f p‖
      ≤ ∫ p, (‖moll n (f - (g : UnitAddTorus (Fin d) → X)) p‖ + ‖moll n g p - g p‖ +
          ‖f p - g p‖) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((hI1.add hI2).add hI3) (ae_of_all _ hpt)
    _ = (∫ p, ‖moll n (f - (g : UnitAddTorus (Fin d) → X)) p‖) + (∫ p, ‖moll n g p - g p‖) +
          ∫ p, ‖f p - g p‖ := by
        have hI12 : Integrable fun p =>
            ‖moll n (f - (g : UnitAddTorus (Fin d) → X)) p‖ + ‖moll n g p - g p‖ := hI1.add hI2
        rw [integral_add hI12 hI3, integral_add hI1 hI2]
    _ ≤ ε / 4 + ε / 4 + ε / 4 := by
        have h1 := integral_norm_moll_le n hfg
        simp only [Pi.sub_apply] at h1
        exact add_le_add (add_le_add (h1.trans hg1) hN'.le) hg1
    _ < ε := by linarith

/-! ### Derivative of the lifted mollification -/

/-- If `∇h = F` weakly, the lift `ψ_n ⋆ (h ∘ π)` is `C¹` with
`D(ψ_n ⋆ (h ∘ π))(x) e = ⟪(K_n ⋆ F)(π x), e⟫`. -/
theorem moll_fderiv {h : UnitAddTorus (Fin d) → ℝ} {F : UnitAddTorus (Fin d) → E d}
    (hW : HasWeakGrad h F) (hhm : Measurable h) (n : ℕ) :
    ContDiff ℝ 1 (psi d n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun y => h (torusProj d y)) ∧
      ∀ x e, fderiv ℝ (psi d n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun y => h (torusProj d y)) x e = ⟪moll n F (torusProj d x), e⟫ := by
  set ψ := psi d n with hψdef
  set H : (E d) → ℝ := fun y => h (torusProj d y) with hH
  have hψc : ContDiff ℝ ∞ ψ := (bump d n).contDiff_normed
  have hHli : LocallyIntegrable H volume := locallyIntegrable_lift hhm hW.1
  have hcs : HasCompactSupport ψ := (bump d n).hasCompactSupport_normed
  have hC1 : ContDiff ℝ 1 (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) :=
    hcs.contDiff_convolution_left _ (hψc.of_le (by simp)) hHli
  refine ⟨hC1, fun x e => ?_⟩
  set L' := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip with hL'
  have hflip : (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) = H ⋆[L', volume] ψ :=
    (convolution_flip _).symm
  rw [hflip]
  have hD := hcs.hasFDerivAt_convolution_right L' hHli (hψc.of_le (by simp)) x
  have hfc : Continuous (fderiv ℝ ψ) := hψc.continuous_fderiv (by simp)
  rw [hD.fderiv, convolution_precompR_apply L' hHli (hcs.fderiv ℝ) hfc x e]
  have hconv : (H ⋆[L', volume] fun a => fderiv ℝ ψ a e) x =
      ∫ y, fderiv ℝ ψ (x - y) e * h (torusProj d y) := by
    rw [convolution_def]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [hL', hH, smul_eq_mul, mul_comm]
  rw [hconv, conv_deriv_identity hW hhm hψc (psi_supp n) (psi_even n) x e, moll_apply,
    real_inner_comm, ← integral_inner (integrable_Kn_smul n _ hW.2.1) e]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [inner_smul_right]
  rw [← neg_sub t (torusProj d x), Kn_even, real_inner_comm]
  rfl

end RieszPoincare.Providers.SmoothCase.MBLogJensen
