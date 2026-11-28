import RieszPoincare.Providers.LD4L.Kernel

set_option autoImplicit false

/-!
# Proofs of the LD4-L sub-steps (E-67)

* `ld4LFarPass : LD4LFarPassStep` (L-a/L-b): `W·farIntegrand_β = A − (σβ/2)·W·PFr` with `A` a
  cylinder functional and `W·PFr` a uniform limit of cylinder functionals; both pass to the
  cylinder law limit (`IsCyl.tendsto`, `UCyl.tendsto`), and `β_{τk} → β`.
* `ld4LNear : LD4LNearStep` (L-c pre-limit): on `μ̃_X` the double integral is the normalized
  double sum, `|q_v − q_vχ_r| ≤ b s L_v r^{t−s}|xᵢ−xⱼ|^{-t}` (`abs_pairForce_sub_pfR_le`), and
  `β_k N^{-2} E∑_{i≠j}|xᵢ−xⱼ|^{-t} ≤ C` (first half of `BPSeqShearBound`).
* `ld4LTheta : LD4LThetaStep` (L-c limit): Giry measurability via `capM`, domination by
  `b s L_v (1 + pairEnergy t μ)` and the single-measure diagonal error.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.LD4L

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.BPLimit RieszPoincare.Providers.LD4
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidLimFirst

theorem bpParams_s_pos {d : ℕ} {s bds : ℝ} (hP : BPParams d s bds) : 0 < s := by
  obtain ⟨hd, hs1, -, -⟩ := hP
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem distinctPairSum_nonneg {d N : ℕ} (t : ℝ) (X : ParticleConfig d N) :
    0 ≤ distinctPairSum t X := by
  unfold distinctPairSum
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

theorem cylW_bound {d n : ℕ} {φ : Fin n → OneParticle d → ℝ} {Φ : (Fin n → ℝ) → ℝ}
    (hΦ : CylWeightData φ Φ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ μ, |cylW φ Φ μ| ≤ M := by
  obtain ⟨M0, hM0⟩ := hΦ.2.2.1
  exact ⟨max M0 0, le_max_right _ _, fun μ => (hM0 _).trans (le_max_left _ _)⟩

/-! ### L-a/L-b -/

theorem ld4LFarPass : LD4LFarPassStep := by
  intro d s bds hP B L C₁ κ α N βs bs g hseq τ hτ β hβ Θ hΘ hmass hlim v hv hvc σ r hr n φ Φ hΦ
  have hs := bpParams_s_pos hP
  have hb : 0 ≤ bds := hP.2.2.2.le
  obtain ⟨Lv, hLv, hvL⟩ := exists_lip hv hvc
  set A : Measure (OneParticle d) → ℝ := fun μ => cylW φ Φ μ *
    (σ * ∫ x, divergence v x ∂μ - L * ∫ x, ‖v x‖ ∂μ) with hAdef
  set P : Measure (OneParticle d) → ℝ := fun μ => cylW φ Φ μ * PFr s bds v r μ with hPdef
  have hA : IsCyl A :=
    (isCyl_cylW hΦ).mul (((isCyl_integral (continuous_divergence hv)
      (hasCompactSupport_divergence hvc)).const_mul σ).sub
      ((isCyl_integral hv.continuous.norm hvc.norm).const_mul L))
  have hPu : UCyl P := (isCyl_cylW hΦ).mul_ucyl (ucyl_PFr hs hb hv.continuous hvc hvL hLv.le hr)
  have heq : ∀ (β' : ℝ) (μ : Measure (OneParticle d)),
      cylW φ Φ μ * farIntegrand s bds β' L σ r v μ = A μ - σ * β' / 2 * P μ := by
    intro β' μ; simp only [hAdef, hPdef, farIntegrand, PFr]; ring
  have hν : ∀ k, IsProbabilityMeasure (bpNu d s bds N βs bs g (τ k)) :=
    fun k => bpNu_isProbability hP hseq (τ k)
  have hmassν : ∀ k, ∀ᵐ X ∂(bpNu d s bds N βs bs g (τ k)), tagMeasure X Set.univ ≤ 1 :=
    fun k => ae_of_all _ fun X => tagMeasure_univ_le X
  have hpre : ∀ k, ∫ X, cylW φ Φ (tagMeasure X) *
        farIntegrand s bds (βs (τ k)) L σ r v (tagMeasure X) ∂(bpNu d s bds N βs bs g (τ k)) =
      (∫ X, A (tagMeasure X) ∂(bpNu d s bds N βs bs g (τ k))) -
        σ * βs (τ k) / 2 * ∫ X, P (tagMeasure X) ∂(bpNu d s bds N βs bs g (τ k)) := by
    intro k
    simp_rw [heq]
    rw [integral_sub (hA.integrable measurable_tagMeasure (hmassν k))
      ((hPu.integrable measurable_tagMeasure (hmassν k)).const_mul _), integral_const_mul]
  have hAi : Integrable A Θ := hA.integrable (ι' := id) measurable_id hmass
  have hPi : Integrable P Θ := hPu.integrable (ι' := id) measurable_id hmass
  have hlimΘ : ∫ μ, cylW φ Φ μ * farIntegrand s bds β L σ r v μ ∂Θ =
      (∫ μ, A μ ∂Θ) - σ * β / 2 * ∫ μ, P μ ∂Θ := by
    simp_rw [heq]
    rw [integral_sub hAi (hPi.const_mul _), integral_const_mul]
  refine Tendsto.congr (fun k => (hpre k).symm) ?_
  rw [hlimΘ]
  exact (hA.tendsto hmass hlim).sub (((hβ.const_mul σ).div_const 2).mul
    (hPu.tendsto hν hmass hlim))

/-! ### L-c, pre-limit -/

theorem ld4LNear : LD4LNearStep := by
  intro d s bds hP B L C₁ κ α N βs bs g hseq t C hst htd hsh v hv hvc σ hσ n φ Φ hΦ
  have hs := bpParams_s_pos hP
  have hb' : 0 < bds := hP.2.2.2
  have hb : 0 ≤ bds := hb'.le
  have ht : 0 < t := hs.trans hst
  obtain ⟨Lv, hLv, hvL⟩ := exists_lip hv hvc
  obtain ⟨M, hM0, hM⟩ := cylW_bound hΦ
  refine ⟨M * (bds * s * Lv) / 2 * max C 0, fun r hr k => ?_⟩
  have hNk : 0 < N k := by have := hseq.2.1 k; omega
  have hβk : 0 ≤ βs k := (hseq.2.2.1 k).1
  have := bpNu_isProbability hP hseq k
  set ν := bpNu d s bds N βs bs g k with hνdef
  set c := bds * s * Lv * r ^ (t - s) with hcdef
  have hc0 : 0 ≤ c := by have := Real.rpow_nonneg hr.le (t - s); positivity
  set h : ParticleConfig d (N k) → ℝ := fun X => -(σ * βs k / 2) * (cylW φ Φ (tagMeasure X) *
    (PF s bds v (tagMeasure X) - PFr s bds v r (tagMeasure X))) with hhdef
  have hfg : ∀ X : ParticleConfig d (N k),
      cylW φ Φ (tagMeasure X) * ldIntegrand s bds (βs k) L σ v (tagMeasure X) =
        cylW φ Φ (tagMeasure X) * farIntegrand s bds (βs k) L σ r v (tagMeasure X) + h X := by
    intro X; simp only [hhdef, ldIntegrand, ldDefect_eq, farIntegrand, PFr]; ring
  -- pointwise diagonal bound on `μ̃_X`
  have hpt : ∀ X : ParticleConfig d (N k),
      |PF s bds v (tagMeasure X) - PFr s bds v r (tagMeasure X)| ≤
        ((N k : ℝ)⁻¹) ^ 2 * (c * distinctPairSum t X) := by
    intro X
    unfold PF PFr
    rw [integral_prod_tagMeasure hNk, integral_prod_tagMeasure hNk, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      abs_pairForce_sub_pfR_le hs hb hst.le hvL hLv.le hr _).trans (le_of_eq ?_)
    rw [distinctPairSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp [Real.zero_rpow (show -t ≠ 0 by linarith)]
    · rw [if_pos hij, tagPos, tagPos, sub_sub_sub_cancel_right]
  have hhb : ∀ X : ParticleConfig d (N k),
      |h X| ≤ M * c / 2 * (βs k / (N k : ℝ) ^ 2 * distinctPairSum t X) := by
    intro X
    have hd0 := distinctPairSum_nonneg t X
    have hσβ : |σ * βs k / 2| ≤ βs k / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hβk, abs_two]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hβk hσ) zero_le_two
    calc |h X| = |σ * βs k / 2| * (|cylW φ Φ (tagMeasure X)| *
          |PF s bds v (tagMeasure X) - PFr s bds v r (tagMeasure X)|) := by
          simp only [hhdef, abs_mul, abs_neg]
      _ ≤ βs k / 2 * (M * (((N k : ℝ)⁻¹) ^ 2 * (c * distinctPairSum t X))) :=
          mul_le_mul hσβ (mul_le_mul (hM _) (hpt X) (abs_nonneg _) hM0)
            (by positivity) (by positivity)
      _ = M * c / 2 * (βs k / (N k : ℝ) ^ 2 * distinctPairSum t X) := by
          rw [inv_pow]; field_simp
  have hK0 : 0 ≤ M * c / 2 := by positivity
  have hlin : ∫⁻ X, ‖h X‖ₑ ∂ν ≤ ENNReal.ofReal (M * c / 2) * ENNReal.ofReal C := by
    calc ∫⁻ X, ‖h X‖ₑ ∂ν ≤ ∫⁻ X, ENNReal.ofReal (M * c / 2) *
          (ENNReal.ofReal (βs k / (N k : ℝ) ^ 2) * ENNReal.ofReal (distinctPairSum t X)) ∂ν := by
          refine lintegral_mono fun X => ?_
          calc ‖h X‖ₑ = ENNReal.ofReal |h X| := by rw [← ofReal_norm, Real.norm_eq_abs]
            _ ≤ ENNReal.ofReal (M * c / 2 * (βs k / (N k : ℝ) ^ 2 * distinctPairSum t X)) :=
                ENNReal.ofReal_le_ofReal (hhb X)
            _ = _ := by rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (M * c / 2) * (ENNReal.ofReal (βs k / (N k : ℝ) ^ 2) *
          ∫⁻ X, ENNReal.ofReal (distinctPairSum t X) ∂ν) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by gcongr; exact (hsh k).1
  -- measurability of `h`
  have hmν : ∀ᵐ X ∂ν, tagMeasure X Set.univ ≤ 1 := ae_of_all _ fun X => tagMeasure_univ_le X
  have hW := (isCyl_cylW hΦ).aestronglyMeasurable measurable_tagMeasure hmν
  have hPF : AEStronglyMeasurable (fun X : ParticleConfig d (N k) =>
      PF s bds v (tagMeasure X)) ν := by
    have hm := ((stronglyMeasurable_integral_prod_capM
      (measurable_pairForce s bds hv.continuous).stronglyMeasurable).comp_measurable
        measurable_tagMeasure).aestronglyMeasurable (μ := ν)
    refine hm.congr (ae_of_all _ fun X => ?_)
    simp only [Function.comp_apply, capM_of_le (tagMeasure_univ_le X)]; rfl
  have hPFr : AEStronglyMeasurable (fun X : ParticleConfig d (N k) =>
      PFr s bds v r (tagMeasure X)) ν := by
    have hm := ((stronglyMeasurable_integral_prod_capM
      (continuous_pfR s bds hv.continuous hr).measurable.stronglyMeasurable).comp_measurable
        measurable_tagMeasure).aestronglyMeasurable (μ := ν)
    refine hm.congr (ae_of_all _ fun X => ?_)
    simp only [Function.comp_apply, capM_of_le (tagMeasure_univ_le X)]; rfl
  have hhm : AEStronglyMeasurable h ν :=
    (hW.mul (hPF.sub hPFr)).const_mul _
  have hhi : Integrable h ν :=
    ⟨hhm, lt_of_le_of_lt hlin (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩
  have hgi := (ucyl_cylW_far hs hb hv hvc (βs k) L σ hr hΦ).integrable measurable_tagMeasure hmν
  rw [show (fun X : ParticleConfig d (N k) =>
      cylW φ Φ (tagMeasure X) * ldIntegrand s bds (βs k) L σ v (tagMeasure X)) =
      fun X => cylW φ Φ (tagMeasure X) * farIntegrand s bds (βs k) L σ r v (tagMeasure X) + h X
      from funext hfg, integral_add hgi hhi, add_sub_cancel_left]
  have h1 := (enorm_integral_le_lintegral_enorm h).trans hlin
  rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul hK0,
    ENNReal.ofReal_le_ofReal_iff'] at h1
  have hC : M * c / 2 * C ≤ M * c / 2 * max C 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hK0
  have hC' : 0 ≤ M * c / 2 * max C 0 := mul_nonneg hK0 (le_max_right _ _)
  have heq : M * c / 2 * max C 0 = M * (bds * s * Lv) / 2 * max C 0 * r ^ (t - s) := by
    rw [hcdef]; ring
  rw [← heq]
  rcases h1 with h1 | h1
  · linarith
  · linarith

/-! ### L-c, limit -/

theorem ld4LTheta : LD4LThetaStep := by
  intro d s bds hP t hst htd β hβ Θ hΘ hmass hE v hv hvc L σ hσ
  have hs := bpParams_s_pos hP
  have hb' : 0 < bds := hP.2.2.2
  have hb : 0 ≤ bds := hb'.le
  obtain ⟨Lv, hLv, hvL⟩ := exists_lip hv hvc
  have hDi : Integrable (fun μ : Measure (OneParticle d) => ∫ x, divergence v x ∂μ) Θ :=
    (isCyl_integral (continuous_divergence hv) (hasCompactSupport_divergence hvc)).integrable
      (ι' := id) measurable_id hmass
  have hVi : Integrable (fun μ : Measure (OneParticle d) => ∫ x, ‖v x‖ ∂μ) Θ :=
    (isCyl_integral hv.continuous.norm hvc.norm).integrable (ι' := id) measurable_id hmass
  have hPFi : 0 < β → Integrable (fun μ => PF s bds v μ) Θ := by
    intro hβ0
    have hEβ := hE hβ0
    refine ⟨?_, ?_⟩
    · have hm := stronglyMeasurable_integral_prod_capM
        (measurable_pairForce s bds hv.continuous).stronglyMeasurable
      exact hm.aestronglyMeasurable.congr (hmass.mono fun μ hμ => by
        simp only [capM_of_le hμ]; rfl)
    · unfold HasFiniteIntegral
      calc ∫⁻ μ, ‖PF s bds v μ‖ₑ ∂Θ
          ≤ ∫⁻ μ, ENNReal.ofReal (bds * s * Lv) * (1 + pairEnergy t μ) ∂Θ :=
            lintegral_mono_ae (hmass.mono fun μ hμ => enorm_PF_le hs hb hst.le hvL hLv.le hμ)
        _ = ENNReal.ofReal (bds * s * Lv) * (1 + ∫⁻ μ, pairEnergy t μ ∂Θ) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hEβ⟩)
  have hldi : Integrable (fun μ => ldIntegrand s bds β L σ v μ) Θ := by
    rcases hβ.lt_or_eq with hβ0 | hβ0
    · have : (fun μ => ldIntegrand s bds β L σ v μ) = fun μ =>
          σ * (∫ x, divergence v x ∂μ) - L * (∫ x, ‖v x‖ ∂μ) - σ * β / 2 * PF s bds v μ := by
        funext μ; simp only [ldIntegrand, ldDefect_eq]; ring
      rw [this]
      exact ((hDi.const_mul σ).sub (hVi.const_mul L)).sub ((hPFi hβ0).const_mul _)
    · subst hβ0
      have : (fun μ => ldIntegrand s bds 0 L σ v μ) = fun μ =>
          σ * (∫ x, divergence v x ∂μ) - L * (∫ x, ‖v x‖ ∂μ) := by
        funext μ; simp only [ldIntegrand, ldDefect_eq]; ring
      rw [this]
      exact (hDi.const_mul σ).sub (hVi.const_mul L)
  refine ⟨hldi, fun n φ Φ hΦ => ?_⟩
  obtain ⟨M, hM0, hM⟩ := cylW_bound hΦ
  have hWm : AEStronglyMeasurable (cylW φ Φ) Θ :=
    (isCyl_cylW hΦ).aestronglyMeasurable (ι' := id) measurable_id hmass
  refine ⟨β / 2 * M * (bds * s * Lv) * (∫⁻ μ, pairEnergy t μ ∂Θ).toReal, fun r hr => ?_⟩
  rcases hβ.lt_or_eq with hβ0 | hβ0
  swap
  · subst hβ0
    have : (fun μ => cylW φ Φ μ * ldIntegrand s bds 0 L σ v μ) =
        fun μ => cylW φ Φ μ * farIntegrand s bds 0 L σ r v μ := by
      funext μ; simp only [ldIntegrand, ldDefect_eq, farIntegrand]; ring
    rw [this, sub_self, abs_zero]
    simp
  have hEβ := hE hβ0
  have hf : Integrable (fun μ => cylW φ Φ μ * ldIntegrand s bds β L σ v μ) Θ :=
    hldi.bdd_mul hWm (ae_of_all _ fun μ => by rw [Real.norm_eq_abs]; exact hM μ)
  have hg : Integrable (fun μ => cylW φ Φ μ * farIntegrand s bds β L σ r v μ) Θ :=
    (ucyl_cylW_far hs hb hv hvc β L σ hr hΦ).integrable (ι' := id) measurable_id hmass
  rw [← integral_sub hf hg]
  have hpt : ∀ μ, cylW φ Φ μ * ldIntegrand s bds β L σ v μ -
      cylW φ Φ μ * farIntegrand s bds β L σ r v μ =
        -(σ * β / 2) * (cylW φ Φ μ * (PF s bds v μ - PFr s bds v r μ)) := by
    intro μ; simp only [ldIntegrand, ldDefect_eq, farIntegrand, PFr]; ring
  simp_rw [hpt]
  set c := bds * s * Lv * r ^ (t - s) with hcdef
  have hc0 : 0 ≤ c := by have := Real.rpow_nonneg hr.le (t - s); positivity
  have hσβ : |σ * β / 2| ≤ β / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg hβ, abs_two]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hβ hσ) zero_le_two
  have hpe : ∀ᵐ μ ∂Θ, ‖-(σ * β / 2) * (cylW φ Φ μ * (PF s bds v μ - PFr s bds v r μ))‖ₑ ≤
      ENNReal.ofReal (β / 2 * M) * (ENNReal.ofReal c * pairEnergy t μ) := by
    filter_upwards [hmass] with μ hμ
    have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
    have h1 := ofReal_abs_PF_sub_PFr_le_fin hs hb hst.le hv.continuous hvL hLv hr hb' μ
    rw [← ofReal_norm, Real.norm_eq_abs]
    calc ENNReal.ofReal |-(σ * β / 2) * (cylW φ Φ μ * (PF s bds v μ - PFr s bds v r μ))|
        ≤ ENNReal.ofReal (β / 2 * M * |PF s bds v μ - PFr s bds v r μ|) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_mul, abs_mul, abs_neg, mul_assoc]
          exact mul_le_mul hσβ (mul_le_mul_of_nonneg_right (hM μ) (abs_nonneg _))
            (by positivity) (by positivity)
      _ = ENNReal.ofReal (β / 2 * M) * ENNReal.ofReal |PF s bds v μ - PFr s bds v r μ| :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ _ := by gcongr
  have hlin : ∫⁻ μ, ‖-(σ * β / 2) * (cylW φ Φ μ * (PF s bds v μ - PFr s bds v r μ))‖ₑ ∂Θ ≤
      ENNReal.ofReal (β / 2 * M) * (ENNReal.ofReal c * ∫⁻ μ, pairEnergy t μ ∂Θ) :=
    (lintegral_mono_ae hpe).trans_eq (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top])
  have h1 := (enorm_integral_le_lintegral_enorm _).trans hlin
  have hfin : ENNReal.ofReal (β / 2 * M) * (ENNReal.ofReal c * ∫⁻ μ, pairEnergy t μ ∂Θ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEβ.ne)
  rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hc0,
    Real.norm_eq_abs] at h1
  refine h1.trans (le_of_eq ?_)
  rw [hcdef]; ring

/-- **LD-4 limit passage** (`LD4.LD4LimitPassStep`, source L3926–L3932). -/
theorem ld4LimitPass : LD4LimitPassStep :=
  ld4LimitPass_of_steps ld4LFarPass ld4LNear ld4LTheta

end RieszPoincare.Providers.LD4L
