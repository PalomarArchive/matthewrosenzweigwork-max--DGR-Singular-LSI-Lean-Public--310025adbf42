import RieszPoincare.Providers.WholeMain.Interfaces
import RieszPoincare.Providers.Norm.Normalization
import RieszPoincare.Providers.WholeTail.WholeTailReduction
import RieszPoincare.Providers.EuclidMacro.QBounds

set_option autoImplicit false

/-!
# `sec:closeeu#smooth-to-rough-limit` (source L3386–L3390)

At fixed `N, β`: if continuous wells `V_k → V` locally uniformly with a common Gaussian envelope
`V_k ≥ c|x|² − C₁`, then for a compact smooth test `f` the inequality
`Var_{P_k} f ≤ C ℰ_{P_k}(f)` passes to `P = P_V`.

Route (as in the source): every expectation is a ratio of unnormalized moments
`M_V(F) = ∫ F(X) w(X) ∏ᵢ e^{-V(xᵢ)} dX` (the one-particle normalization `Z_V` cancels);
the interaction weight `w ∈ [0,1]` and the envelope give the Gaussian majorant, so dominated
convergence moves `M_{V_k}(F) → M_V(F)` for `F ∈ {f, f², |∇f|²}`; the limiting partition function
is positive (`gibbsLaw_isProbability`), and `Var = E f² − (E f)²`.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WholeMain

open RieszPoincare.EuclidIBP (configHaar refDensity referenceLaw_eq
  configurationReference_withDensity gibbsLaw_eq_withDensity gibbsDensity)

variable {d N : ℕ}

/-- The unnormalized moment `M_V(F) = ∫ F(X) w(X) ∏ᵢ e^{-V(xᵢ)} dX`. -/
noncomputable def gibbsMoment (d N : ℕ) (s κ : ℝ) (V : OneParticle d → ℝ)
    (F : ParticleConfig d N → ℝ) : ℝ :=
  ∫ X, F X * (InteractionWeight s κ 0 X * ∏ i, Real.exp (-V (ParticlePosition X i)))
    ∂configHaar d N

theorem norm_sq_config (X : ParticleConfig d N) :
    ‖X‖ ^ 2 = ∑ i, ‖ParticlePosition X i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [ParticlePosition]

theorem integrable_gauss_configHaar {c : ℝ} (hc : 0 < c) :
    Integrable (fun X : ParticleConfig d N => Real.exp (-c * ‖X‖ ^ 2)) (configHaar d N) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := ParticleConfig d N) (b := (c : ℂ)) (by simpa using hc) 0 0).norm
  have hv : Integrable (fun X : ParticleConfig d N => Real.exp (-c * ‖X‖ ^ 2)) := by
    refine h.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow]
  have hH : (configHaar d N) = (Measure.addHaarScalarFactor (configHaar d N) volume : ℝ≥0∞) •
      (volume : Measure (ParticleConfig d N)) := Measure.isAddLeftInvariant_eq_smul _ _
  rw [hH]
  exact hv.smul_measure ENNReal.coe_ne_top

/-- Expectations under the whole-space Gibbs law are ratios of unnormalized moments. -/
theorem integral_gibbsLaw_eq (hN : 0 < N) {s κ : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ)
    (V : OneParticle d → ℝ) (hV : Continuous V) (hZ : ReferencePartition V (fun _ => 1) ≠ 0)
    (F : ParticleConfig d N → ℝ) :
    ∫ X, F X ∂GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s κ 0 =
      gibbsMoment d N s κ V F / gibbsMoment d N s κ V (fun _ => 1) := by
  set Z := ReferencePartition V (fun _ => 1) with hZdef
  have hq : Continuous (refDensity V) := by unfold refDensity; fun_prop
  have hprod : ∀ X : ParticleConfig d N, ∏ i, refDensity V (ParticlePosition X i) =
      (Z⁻¹) ^ N * ∏ i, Real.exp (-V (ParticlePosition X i)) := by
    intro X
    simp only [refDensity, one_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← hZdef]
  have hWm := RieszPoincare.Providers.Norm.measurable_interactionWeight (d := d) (N := N) s κ
  have hPm : Measurable fun X : ParticleConfig d N => ∏ i, refDensity V (ParticlePosition X i) :=
    (continuous_finsetProd _ fun i _ =>
      hq.comp (RieszPoincare.EuclidIBP.posCLM d N i).continuous).measurable
  have hPm' : Measurable fun X : ParticleConfig d N =>
      ENNReal.ofReal (∏ i, refDensity V (ParticlePosition X i)) :=
    ENNReal.measurable_ofReal.comp hPm
  -- the partition function
  have hZG : GibbsPartition (N := N) (ReferenceLaw V (fun _ => 1)) s κ 0 =
      (Z⁻¹) ^ N * gibbsMoment d N s κ V (fun _ => 1) := by
    unfold GibbsPartition
    rw [referenceLaw_eq, configurationReference_withDensity _ hq
      (RieszPoincare.EuclidIBP.refDensity_nonneg V),
      integral_withDensity_eq_integral_toReal_smul hPm'
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    unfold gibbsMoment
    rw [← integral_const_mul]
    congr 1; funext X
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ =>
      RieszPoincare.EuclidIBP.refDensity_nonneg V _), hprod, smul_eq_mul]
    ring
  have hρm : Measurable fun X => gibbsDensity d N V s κ X := by
    unfold gibbsDensity
    exact hPm.mul (measurable_const.mul hWm)
  have hρm' : Measurable fun X => ENNReal.ofReal (gibbsDensity d N V s κ X) :=
    ENNReal.measurable_ofReal.comp hρm
  rw [gibbsLaw_eq_withDensity V hV hs hκ hN,
    integral_withDensity_eq_integral_toReal_smul hρm'
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hZinv : (Z⁻¹) ^ N ≠ 0 := pow_ne_zero _ (inv_ne_zero hZ)
  have e : ∀ X, (ENNReal.ofReal (gibbsDensity d N V s κ X)).toReal • F X =
      ((Z⁻¹) ^ N * (GibbsPartition (N := N) (ReferenceLaw V (fun _ => 1)) s κ 0)⁻¹) *
        (F X * (InteractionWeight s κ 0 X * ∏ i, Real.exp (-V (ParticlePosition X i)))) := by
    intro X
    rw [ENNReal.toReal_ofReal (RieszPoincare.EuclidIBP.gibbsDensity_nonneg V s κ X),
      smul_eq_mul, gibbsDensity, hprod]
    ring
  simp_rw [e]
  rw [integral_const_mul, hZG]
  unfold gibbsMoment
  by_cases hM : gibbsMoment d N s κ V (fun _ => 1) = 0
  · unfold gibbsMoment at hM
    rw [hM]; simp
  · unfold gibbsMoment at hM
    field_simp

/-- Dominated convergence for the unnormalized moments. -/
theorem tendsto_gibbsMoment {s κ : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ)
    {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ} (hVs : ∀ k, Continuous (Vs k))
    (hconv : ∀ x, Tendsto (fun k => Vs k x) atTop (𝓝 (V x)))
    {c C₁ : ℝ} (hc : 0 < c) (henv : ∀ k x, c * ‖x‖ ^ 2 - C₁ ≤ Vs k x)
    {F : ParticleConfig d N → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ X, ‖F X‖ ≤ M) :
    Tendsto (fun k => gibbsMoment d N s κ (Vs k) F) atTop (𝓝 (gibbsMoment d N s κ V F)) := by
  have hWm := RieszPoincare.Providers.Norm.measurable_interactionWeight (d := d) (N := N) s κ
  unfold gibbsMoment
  refine tendsto_integral_of_dominated_convergence
    (fun X => M * (Real.exp (N * C₁) * Real.exp (-c * ‖X‖ ^ 2))) (fun k => ?_)
    ((integrable_gauss_configHaar hc).const_mul _ |>.const_mul _) (fun k => ?_) ?_
  · refine (hF.mul (hWm.mul (Finset.measurable_prod _ fun i _ => ?_))).aestronglyMeasurable
    exact Real.measurable_exp.comp ((hVs k).measurable.comp
      (RieszPoincare.EuclidIBP.posCLM d N i).continuous.measurable).neg
  · refine Eventually.of_forall fun X => ?_
    have hW0 := RieszPoincare.EuclidIBP.interactionWeight_nonneg (d := d) (N := N) s κ X
    have hW1 := RieszPoincare.Providers.Norm.interactionWeight_le_one (d := d) (N := N) hs hκ X
    have hP0 : 0 ≤ ∏ i, Real.exp (-Vs k (ParticlePosition X i)) :=
      Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    have hP : ∏ i, Real.exp (-Vs k (ParticlePosition X i)) ≤
        Real.exp (N * C₁) * Real.exp (-c * ‖X‖ ^ 2) := by
      calc ∏ i, Real.exp (-Vs k (ParticlePosition X i))
          ≤ ∏ i : Fin N, Real.exp (C₁ - c * ‖ParticlePosition X i‖ ^ 2) :=
            Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le)
              fun i _ => Real.exp_le_exp.2 (by linarith [henv k (ParticlePosition X i)])
        _ = Real.exp (N * C₁) * Real.exp (-c * ‖X‖ ^ 2) := by
            rw [← Real.exp_sum, ← Real.exp_add, norm_sq_config, Finset.sum_sub_distrib,
              ← Finset.mul_sum]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring_nf
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM X)
    rw [norm_mul, Real.norm_eq_abs (InteractionWeight s κ 0 X * _),
      abs_of_nonneg (mul_nonneg hW0 hP0)]
    refine mul_le_mul (hM X) ?_ (mul_nonneg hW0 hP0) hM0
    calc InteractionWeight s κ 0 X * ∏ i, Real.exp (-Vs k (ParticlePosition X i))
        ≤ 1 * ∏ i, Real.exp (-Vs k (ParticlePosition X i)) :=
          mul_le_mul_of_nonneg_right hW1 hP0
      _ ≤ Real.exp (N * C₁) * Real.exp (-c * ‖X‖ ^ 2) := by rw [one_mul]; exact hP
  · refine Eventually.of_forall fun X => ?_
    refine tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => ?_))
    exact (Real.continuous_exp.tendsto _).comp (hconv _).neg

theorem integrable_exp_neg_of_envelope {c C₁ : ℝ} (hc : 0 < c) {W : OneParticle d → ℝ}
    (hW : Continuous W) (hWenv : ∀ x, c * ‖x‖ ^ 2 - C₁ ≤ W x) :
    Integrable fun x => Real.exp (-W x) := by
  refine ((RieszPoincare.EuclidMacro.integrable_exp_neg_mul_sq_norm (d := d) hc).const_mul
    (Real.exp C₁)).mono' (Real.continuous_exp.comp hW.neg).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [hWenv x])

theorem referencePartition_ne_zero {W : OneParticle d → ℝ}
    (hW : Integrable fun x => Real.exp (-W x)) : ReferencePartition W (fun _ => 1) ≠ 0 := by
  unfold ReferencePartition
  simp only [one_mul]
  exact (integral_exp_pos hW).ne'

theorem gibbsMoment_one_ne_zero (hd0 : 0 < d) (hN0 : 0 < N) {s κ : ℝ} (hs : 0 < s)
    (hκ : 0 ≤ κ) {W : OneParticle d → ℝ} (hWc : Continuous W)
    (hW : Integrable fun x => Real.exp (-W x)) :
    gibbsMoment d N s κ W (fun _ => 1) ≠ 0 := by
  have := (RieszPoincare.Providers.Norm.gibbsLaw_isProbability (N := N) hd0 hs hκ W hW).1
  intro h0
  have h := integral_gibbsLaw_eq hN0 hs hκ W hWc (referencePartition_ne_zero hW) (fun _ => 1)
  rw [h0, div_zero] at h
  simp at h

theorem lawVariance_wholeLaw_eq (hd0 : 0 < d) {s b β : ℝ} (hs : 0 < s) (hκ : 0 ≤ s * b * β)
    {W : OneParticle d → ℝ} (hW : Integrable fun x => Real.exp (-W x))
    {f : ParticleConfig d N → ℝ} (hfc : Continuous f) {M : ℝ} (hM : ∀ X, ‖f X‖ ≤ M) :
    LawVariance (wholeLaw d N s b β W) f =
      (∫ X, f X ^ 2 ∂wholeLaw d N s b β W) - (∫ X, f X ∂wholeLaw d N s b β W) ^ 2 := by
  have := (RieszPoincare.Providers.Norm.gibbsLaw_isProbability (N := N) hd0 hs hκ W hW).1
  have hmem : MemLp f 2 (wholeLaw d N s b β W) :=
    MemLp.of_bound hfc.aestronglyMeasurable M (Eventually.of_forall hM)
  unfold LawVariance
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]

theorem tendsto_integral_wholeLaw (hd0 : 0 < d) (hN0 : 0 < N) {s b β : ℝ} (hs : 0 < s)
    (hκ : 0 ≤ s * b * β) {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ}
    (hVs : ∀ k, Continuous (Vs k)) (hVc : Continuous V)
    (hpt : ∀ x, Tendsto (fun k => Vs k x) atTop (𝓝 (V x)))
    {c C₁ : ℝ} (hc : 0 < c) (henv : ∀ k x, c * ‖x‖ ^ 2 - C₁ ≤ Vs k x)
    (henvV : ∀ x, c * ‖x‖ ^ 2 - C₁ ≤ V x)
    {F : ParticleConfig d N → ℝ} (hF : Continuous F) {M : ℝ} (hM : ∀ X, ‖F X‖ ≤ M) :
    Tendsto (fun k => ∫ X, F X ∂wholeLaw d N s b β (Vs k)) atTop
      (𝓝 (∫ X, F X ∂wholeLaw d N s b β V)) := by
  have hIV := integrable_exp_neg_of_envelope hc hVc henvV
  have e : ∀ k, ∫ X, F X ∂wholeLaw d N s b β (Vs k) =
      gibbsMoment d N s (s * b * β) (Vs k) F / gibbsMoment d N s (s * b * β) (Vs k) (fun _ => 1) :=
    fun k => integral_gibbsLaw_eq hN0 hs hκ (Vs k) (hVs k)
      (referencePartition_ne_zero (integrable_exp_neg_of_envelope hc (hVs k) (henv k))) F
  have e' : ∫ X, F X ∂wholeLaw d N s b β V =
      gibbsMoment d N s (s * b * β) V F / gibbsMoment d N s (s * b * β) V (fun _ => 1) :=
    integral_gibbsLaw_eq hN0 hs hκ V hVc (referencePartition_ne_zero hIV) F
  simp only [e, e']
  have h1 : ∀ X : ParticleConfig d N, ‖(fun _ => (1 : ℝ)) X‖ ≤ 1 := fun _ => by simp
  exact (tendsto_gibbsMoment hs hκ hVs hpt hc henv hF.measurable hM).div
    (tendsto_gibbsMoment hs hκ hVs hpt hc henv measurable_const h1)
    (gibbsMoment_one_ne_zero hd0 hN0 hs hκ hVc hIV)

/-- **Node `sec:closeeu#smooth-to-rough-limit`** (L3386–L3390). -/
theorem smoothToRoughLimit : SmoothToRoughLimitStmt := by
  intro d N s b β C hd hN hs hsd hb hβ Vs V hVs hconv henv f hf hfc hk
  obtain ⟨c, C₁, hc, henv⟩ := henv
  have hd0 : 0 < d := by omega
  have hN0 : 0 < N := by omega
  have hκ : 0 ≤ s * b * β := by positivity
  have hpt : ∀ x, Tendsto (fun k => Vs k x) atTop (𝓝 (V x)) := fun x =>
    (tendstoLocallyUniformlyOn_univ.2 hconv).tendsto_at (Set.mem_univ x)
  have hVc : Continuous V := hconv.continuous (Frequently.of_forall hVs)
  have henvV : ∀ x, c * ‖x‖ ^ 2 - C₁ ≤ V x := fun x =>
    ge_of_tendsto (hpt x) (Eventually.of_forall fun k => henv k x)
  have hfcont : Continuous f := hf.continuous
  have hgcont : Continuous (gradient f) :=
    RieszPoincare.WholeTail.continuous_gradient_of_contDiff (hf.of_le (by norm_cast))
  have hgsupp : HasCompactSupport fun X => ‖gradient f X‖ ^ 2 := by
    refine HasCompactSupport.intro hfc.isCompact fun X hX => ?_
    rw [RieszPoincare.WholeTail.gradient_eq_zero_of_notMem_tsupport hX]
    simp
  have hsqsupp : HasCompactSupport fun X => f X ^ 2 := by
    refine HasCompactSupport.intro hfc.isCompact fun X hX => ?_
    rw [image_eq_zero_of_notMem_tsupport hX]
    simp
  have hsqc : Continuous fun X => f X ^ 2 := hfcont.pow 2
  have hgnc : Continuous fun X => ‖gradient f X‖ ^ 2 := hgcont.norm.pow 2
  obtain ⟨M₁, hM₁⟩ : ∃ M, ∀ X, ‖f X‖ ≤ M := hfcont.bounded_above_of_compact_support hfc
  obtain ⟨M₂, hM₂⟩ : ∃ M, ∀ X, ‖f X ^ 2‖ ≤ M :=
    hsqc.bounded_above_of_compact_support hsqsupp
  obtain ⟨M₃, hM₃⟩ : ∃ M, ∀ X, ‖‖gradient f X‖ ^ 2‖ ≤ M :=
    hgnc.bounded_above_of_compact_support hgsupp
  have hL1 := tendsto_integral_wholeLaw (b := b) (β := β) hd0 hN0 hs hκ hVs hVc hpt hc henv
    henvV hfcont hM₁
  have hL2 := tendsto_integral_wholeLaw (b := b) (β := β) hd0 hN0 hs hκ hVs hVc hpt hc henv
    henvV hsqc hM₂
  have hL3 := tendsto_integral_wholeLaw (b := b) (β := β) hd0 hN0 hs hκ hVs hVc hpt hc henv
    henvV hgnc hM₃
  rw [lawVariance_wholeLaw_eq hd0 hs hκ (integrable_exp_neg_of_envelope hc hVc henvV) hfcont hM₁]
  have hk' : ∀ k, (∫ X, f X ^ 2 ∂wholeLaw d N s b β (Vs k)) -
      (∫ X, f X ∂wholeLaw d N s b β (Vs k)) ^ 2 ≤
        C * PhysicalEnergy (wholeLaw d N s b β (Vs k)) f := by
    intro k
    rw [← lawVariance_wholeLaw_eq hd0 hs hκ
      (integrable_exp_neg_of_envelope hc (hVs k) (henv k)) hfcont hM₁]
    exact hk k
  have hL3' : Tendsto (fun k => PhysicalEnergy (wholeLaw d N s b β (Vs k)) f) atTop
      (𝓝 (PhysicalEnergy (wholeLaw d N s b β V) f)) := by
    unfold PhysicalEnergy EuclideanGradient
    exact hL3
  exact le_of_tendsto_of_tendsto' (hL2.sub (hL1.pow 2)) (hL3'.const_mul C) hk'

end RieszPoincare.Providers.WholeMain
