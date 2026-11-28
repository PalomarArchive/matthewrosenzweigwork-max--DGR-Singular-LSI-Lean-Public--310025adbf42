import RieszPoincare.Providers.EuclidLimFirst.Energy

/-!
# `Θ`-integrability of the pair functional

Under a law `Θ` on `P(ℝ^d)` with `E_Θ[pairEnergy t μ] < ∞` (`s ≤ t`), the pair functional
`PF μ = ∬ q_v dμdμ` is `Θ`-integrable and `E_Θ|PF − PFr| ≤ b s L r^{t−s} E_Θ[energy]`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal BoundedContinuousFunction

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro

variable {d : ℕ}

lemma measurable_pairEnergy {t : ℝ} (ht : 0 < t) :
    Measurable fun μ : ProbabilityMeasure (OneParticle d) =>
      pairEnergy t (μ : Measure (OneParticle d)) := by
  have : (fun μ : ProbabilityMeasure (OneParticle d) => pairEnergy t (μ : Measure (OneParticle d)))
      = fun μ : ProbabilityMeasure (OneParticle d) => ⨆ M : ℕ, ENNReal.ofReal
          (∫ p, kapBCF ht.le M p ∂((μ : Measure (OneParticle d)).prod μ)) := by
    funext μ; exact pairEnergy_eq_iSup ht _
  rw [this]
  exact Measurable.iSup fun M => (continuous_pairIntegral _).measurable.ennreal_ofReal

variable {s b L t : ℝ} {v : OneParticle d → OneParticle d}
  {Θ : Measure (ProbabilityMeasure (OneParticle d))}

lemma lintegral_PF_sub_PFr_le (hs : 0 < s) (hb : 0 < b) (hst : s ≤ t) (hvc : Continuous v)
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 < L) {r : ℝ} (hr : 0 < r) :
    ∫⁻ μ, ENNReal.ofReal |PF s b v (μ : Measure (OneParticle d)) - PFr s b v r μ| ∂Θ ≤
      ENNReal.ofReal (b * s * L * r ^ (t - s)) *
        ∫⁻ μ, pairEnergy t (μ : Measure (OneParticle d)) ∂Θ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun μ => ofReal_abs_PF_sub_PFr_le hs hb.le hst hvc hv hL hr hb _

lemma aestronglyMeasurable_PF (hs : 0 < s) (hb : 0 < b) (hst : s < t) (hvc : Continuous v)
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 < L)
    (hE : ∫⁻ μ, pairEnergy t (μ : Measure (OneParticle d)) ∂Θ < ⊤) :
    AEStronglyMeasurable (fun μ : ProbabilityMeasure (OneParticle d) =>
      PF s b v (μ : Measure (OneParticle d))) Θ := by
  have ht : 0 < t := hs.trans hst
  have hfin : ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ,
      pairEnergy t (μ : Measure (OneParticle d)) < ⊤ :=
    ae_lt_top (measurable_pairEnergy ht) hE.ne
  set r : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hr : ∀ m, 0 < r m := fun m => by positivity
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun m (μ : ProbabilityMeasure (OneParticle d)) =>
      PFr s b v (r m) (μ : Measure (OneParticle d)))
    (fun m => (continuous_PFr hs hb.le hvc hv hL.le (hr m)).aestronglyMeasurable) ?_
  filter_upwards [hfin] with μ hμ
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Tendsto (fun m => b * s * L * r m ^ (t - s) *
      (pairEnergy t (μ : Measure (OneParticle d))).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => r m ^ (t - s)) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (t - s) (Or.inr (by linarith))).tendsto).comp hr0
      rwa [Real.zero_rpow (by linarith)] at this
    have := ((h1.const_mul (b * s * L)).mul_const
      (pairEnergy t (μ : Measure (OneParticle d))).toReal)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hc
  rw [Real.norm_eq_abs, abs_sub_comm]
  have h := ofReal_abs_PF_sub_PFr_le (t := t) hs hb.le hst.le hvc hv hL (hr m) hb
    (μ : Measure (OneParticle d))
  have hc0 : 0 ≤ b * s * L * r m ^ (t - s) := by
    have := Real.rpow_nonneg (hr m).le (t - s); positivity
  rw [← ENNReal.ofReal_toReal hμ.ne, ← ENNReal.ofReal_mul hc0] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

lemma integrable_PF [IsFiniteMeasure Θ] (hs : 0 < s) (hb : 0 < b) (hst : s < t)
    (hvc : Continuous v) (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 < L)
    (hE : ∫⁻ μ, pairEnergy t (μ : Measure (OneParticle d)) ∂Θ < ⊤) :
    Integrable (fun μ : ProbabilityMeasure (OneParticle d) =>
      PF s b v (μ : Measure (OneParticle d))) Θ := by
  refine ⟨aestronglyMeasurable_PF hs hb hst hvc hv hL hE, ?_⟩
  unfold HasFiniteIntegral
  have hpt : ∀ μ : ProbabilityMeasure (OneParticle d), ‖PF s b v (μ : Measure (OneParticle d))‖ₑ
      ≤ ENNReal.ofReal (b * s * L * (1 / 2) ^ (-s)) +
        ENNReal.ofReal |PF s b v (μ : Measure (OneParticle d)) - PFr s b v 1 μ| := by
    intro μ
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, ← ENNReal.ofReal_add (by positivity)
      (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := abs_PFr_le hs hb.le hv hL.le one_pos (μ : Measure (OneParticle d))
    calc |PF s b v μ| ≤ |PFr s b v 1 μ| + |PF s b v μ - PFr s b v 1 μ| := by
          have := abs_add_le (PFr s b v 1 μ) (PF s b v μ - PFr s b v 1 μ)
          simpa using this
      _ ≤ _ := by linarith
  calc ∫⁻ μ, ‖PF s b v (μ : Measure (OneParticle d))‖ₑ ∂Θ
      ≤ ∫⁻ μ, (ENNReal.ofReal (b * s * L * (1 / 2) ^ (-s)) +
          ENNReal.ofReal |PF s b v (μ : Measure (OneParticle d)) - PFr s b v 1 μ|) ∂Θ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (b * s * L * (1 / 2) ^ (-s)) * Θ Set.univ +
          ∫⁻ μ, ENNReal.ofReal |PF s b v (μ : Measure (OneParticle d)) - PFr s b v 1 μ| ∂Θ := by
        rw [lintegral_add_left measurable_const, lintegral_const]
    _ < ⊤ := by
        refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (measure_lt_top _ _), ?_⟩
        exact (lintegral_PF_sub_PFr_le hs hb hst.le hvc hv hL one_pos).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)

lemma integral_abs_PF_sub_PFr_le [IsFiniteMeasure Θ] (hs : 0 < s) (hb : 0 < b) (hst : s < t)
    (hvc : Continuous v) (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 < L)
    (hE : ∫⁻ μ, pairEnergy t (μ : Measure (OneParticle d)) ∂Θ < ⊤) {r : ℝ} (hr : 0 < r) :
    ∫ μ, |PF s b v (μ : Measure (OneParticle d)) - PFr s b v r μ| ∂Θ ≤
      b * s * L * r ^ (t - s) * (∫⁻ μ, pairEnergy t (μ : Measure (OneParticle d)) ∂Θ).toReal := by
  have hc0 : 0 ≤ b * s * L * r ^ (t - s) := by
    have := Real.rpow_nonneg hr.le (t - s); positivity
  have hm : AEStronglyMeasurable (fun μ : ProbabilityMeasure (OneParticle d) =>
      |PF s b v (μ : Measure (OneParticle d)) - PFr s b v r μ|) Θ :=
    ((aestronglyMeasurable_PF hs hb hst hvc hv hL hE).sub
      (continuous_PFr hs hb.le hvc hv hL.le hr).aestronglyMeasurable).norm
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun μ => abs_nonneg _) hm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (lintegral_PF_sub_PFr_le hs hb hst.le hvc hv hL hr).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_toReal hE.ne]

end RieszPoincare.EuclidLimFirst
