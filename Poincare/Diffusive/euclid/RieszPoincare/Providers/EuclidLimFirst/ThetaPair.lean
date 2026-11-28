import RieszPoincare.Providers.EuclidLimFirst.PairCutoff

/-!
# The pair functional on `P(ℝ^d)`

`PF μ = ∬ q_v dμdμ` and its cutoff `PFr μ = ∬ q_v χ_r dμdμ`.  If the mean `t`-energy of `μ`
is finite (`s ≤ t`), `q_v ∈ L¹(μ⊗μ)` and `|PF − PFr| ≤ b s L r^{t−s} · pairEnergy t μ`
(`ofReal_abs_PF_sub_PFr_le`), which is the uniform diagonal error of L2672–L2685 at the level
of a single limit measure.  Integrated against a law `Θ` with finite expected energy, `PF` is
`Θ`-integrable (`integrable_PF`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal BoundedContinuousFunction

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro

variable {d : ℕ}

/-- `PF μ = ∫ q_v d(μ⊗μ)`. -/
noncomputable def PF (s b : ℝ) (v : OneParticle d → OneParticle d)
    (μ : Measure (OneParticle d)) : ℝ :=
  ∫ p, pairForce s b v p ∂(μ.prod μ)

/-- `PFr μ = ∫ q_v χ_r d(μ⊗μ)`. -/
noncomputable def PFr (s b : ℝ) (v : OneParticle d → OneParticle d) (r : ℝ)
    (μ : Measure (OneParticle d)) : ℝ :=
  ∫ p, pfR s b v r p ∂(μ.prod μ)

lemma measurable_pairForce (s b : ℝ) {v : OneParticle d → OneParticle d} (hv : Continuous v) :
    Measurable (pairForce s b v) := by
  have hg : Measurable (gradient (rieszG (d := d) s b)) := by
    have : gradient (rieszG (d := d) s b) =
        fun z => (InnerProductSpace.toDual ℝ (OneParticle d)).symm (fderiv ℝ (rieszG s b) z) :=
      rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ (OneParticle d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ _)
  unfold pairForce
  exact ((hv.comp continuous_fst).sub (hv.comp continuous_snd)).measurable.inner
    (hg.comp (measurable_fst.sub measurable_snd))

lemma lintegral_prod_edist (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ] (t : ℝ) :
    ∫⁻ p, edist p.1 p.2 ^ (-t) ∂(μ.prod μ) = pairEnergy t μ := by
  rw [lintegral_prod _ ((continuous_fst.edist continuous_snd).measurable.pow_const _).aemeasurable]
  rfl

lemma ofReal_rpow_le_edist {t : ℝ} (ht : 0 ≤ t) (x y : OneParticle d) :
    ENNReal.ofReal (‖x - y‖ ^ (-t)) ≤ edist x y ^ (-t) := by
  by_cases hxy : x = y
  · subst hxy
    rcases ht.lt_or_eq with ht | ht
    · rw [edist_self, ENNReal.zero_rpow_of_neg (by linarith)]; exact le_top
    · subst ht; simp
  · rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy))]

lemma rpow_neg_le_one_add {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (z : OneParticle d) :
    ‖z‖ ^ (-s) ≤ 1 + ‖z‖ ^ (-t) := by
  by_cases hz : z = 0
  · subst hz; rw [norm_zero, Real.zero_rpow (by linarith)]
    have := Real.rpow_nonneg (le_refl (0 : ℝ)) (-t); linarith
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz
  rcases le_or_gt 1 ‖z‖ with h1 | h1
  · have : ‖z‖ ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    have := Real.rpow_nonneg hzp.le (-t); linarith
  · have : ‖z‖ ^ (-s) ≤ ‖z‖ ^ (-t) :=
      Real.rpow_le_rpow_of_exponent_ge hzp h1.le (by linarith)
    linarith

lemma integrable_pairForce {s b L t : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hst : s ≤ t)
    {v : OneParticle d → OneParticle d} (hvc : Continuous v)
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ] (hE : pairEnergy t μ < ⊤) :
    Integrable (pairForce s b v) (μ.prod μ) := by
  refine ⟨(measurable_pairForce s b hvc).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hpt : ∀ p : OneParticle d × OneParticle d, ‖pairForce s b v p‖ₑ ≤
      ENNReal.ofReal (b * s * L) * (1 + edist p.1 p.2 ^ (-t)) := by
    intro p
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
    calc ENNReal.ofReal |pairForce s b v p| ≤ ENNReal.ofReal (b * s * L * (1 + ‖p.1 - p.2‖ ^ (-t))) :=
          ENNReal.ofReal_le_ofReal ((abs_pairForce_le hs hb hv p.1 p.2).trans
            (mul_le_mul_of_nonneg_left (rpow_neg_le_one_add hs hst _)
              (mul_nonneg (mul_nonneg hb hs.le) hL)))
      _ = ENNReal.ofReal (b * s * L) * (1 + ENNReal.ofReal (‖p.1 - p.2‖ ^ (-t))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hb hs.le) hL),
            ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one]
      _ ≤ _ := by gcongr; exact ofReal_rpow_le_edist (by linarith) _ _
  calc ∫⁻ p, ‖pairForce s b v p‖ₑ ∂(μ.prod μ)
      ≤ ∫⁻ p, ENNReal.ofReal (b * s * L) * (1 + edist p.1 p.2 ^ (-t)) ∂(μ.prod μ) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (b * s * L) * (1 + pairEnergy t μ) := by
        have hm : Measurable fun p : OneParticle d × OneParticle d => edist p.1 p.2 ^ (-t) :=
          (continuous_fst.edist continuous_snd).measurable.pow_const _
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_prod_edist]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hE⟩)

/-- `pfR` as a bounded continuous function. -/
noncomputable def pfRBCF {s b L : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    {v : OneParticle d → OneParticle d} (hvc : Continuous v)
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L) {r : ℝ} (hr : 0 < r) :
    OneParticle d × OneParticle d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (pfR s b v r) (continuous_pfR s b hvc hr)
    (b * s * L * (r / 2) ^ (-s)) fun p => by
      rw [Real.norm_eq_abs]; exact abs_pfR_le hs hb hv hL hr p

lemma continuous_PFr {s b L : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    {v : OneParticle d → OneParticle d} (hvc : Continuous v)
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L) {r : ℝ} (hr : 0 < r) :
    Continuous fun μ : ProbabilityMeasure (OneParticle d) => PFr s b v r μ :=
  continuous_pairIntegral (pfRBCF hs hb hvc hv hL hr)

lemma abs_PFr_le {s b L : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    {v : OneParticle d → OneParticle d} (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    {r : ℝ} (hr : 0 < r) (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ] :
    |PFr s b v r μ| ≤ b * s * L * (r / 2) ^ (-s) := by
  unfold PFr
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := b * s * L * (r / 2) ^ (-s))
    (Eventually.of_forall fun p => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]; exact abs_pfR_le hs hb hv hL hr p

/-- Single-measure diagonal error. -/
lemma ofReal_abs_PF_sub_PFr_le {s b L t : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hst : s ≤ t)
    {v : OneParticle d → OneParticle d} (hvc : Continuous v)
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 < L) {r : ℝ} (hr : 0 < r)
    (hb' : 0 < b) (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ] :
    ENNReal.ofReal |PF s b v μ - PFr s b v r μ| ≤
      ENNReal.ofReal (b * s * L * r ^ (t - s)) * pairEnergy t μ := by
  by_cases hE : pairEnergy t μ = ⊤
  · rw [hE, ENNReal.mul_top (by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      have := Real.rpow_pos_of_pos hr (t - s)
      positivity)]
    exact le_top
  have hEl : pairEnergy t μ < ⊤ := lt_top_iff_ne_top.2 hE
  have hi1 := integrable_pairForce hs hb hst hvc hv hL.le μ hEl
  have hi2 : Integrable (pfR s b v r) (μ.prod μ) :=
    (pfRBCF hs hb hvc hv hL.le hr).integrable _
  unfold PF PFr
  rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs, ofReal_norm_eq_enorm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_prod_edist, ← lintegral_const_mul _
    ((continuous_fst.edist continuous_snd).measurable.pow_const _)]
  refine lintegral_mono fun p => ?_
  rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
  calc ENNReal.ofReal |pairForce s b v p - pfR s b v r p|
      ≤ ENNReal.ofReal (b * s * L * r ^ (t - s) * ‖p.1 - p.2‖ ^ (-t)) :=
        ENNReal.ofReal_le_ofReal (abs_pairForce_sub_pfR_le hs hb hst hv hL.le hr p)
    _ = ENNReal.ofReal (b * s * L * r ^ (t - s)) * ENNReal.ofReal (‖p.1 - p.2‖ ^ (-t)) :=
        ENNReal.ofReal_mul (by have := Real.rpow_pos_of_pos hr (t - s); positivity)
    _ ≤ _ := by gcongr; exact ofReal_rpow_le_edist (by linarith) _ _

end RieszPoincare.EuclidLimFirst
