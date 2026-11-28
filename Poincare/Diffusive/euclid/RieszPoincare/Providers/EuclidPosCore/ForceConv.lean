import RieszPoincare.Providers.EuclidPosCore.ForceL2

/-!
# Convergence of the smoothed forces

With `rseq n = 1/(n+1)`: wherever `Mfun x < ∞` (a.e.),
`forceR (rseq n) x → force x` and `‖forceR r x‖, ‖force x‖ ≤ (Mfun x).toReal + bs∫ρ`
(the oddness `∫_{B₁} kR = 0` turns the near part of `forceR` into
`∫_{B₁} (ρ(x−z) − ρ(x)) kR(z) dz`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore

variable {d : ℕ} {s b : ℝ} {ρ : OneParticle d → ℝ}

/-- The smoothing radii `1/(n+1)`. -/
noncomputable def rseq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma rseq_pos (n : ℕ) : 0 < rseq n := by unfold rseq; positivity

lemma rseq_tendsto : Tendsto rseq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma integrable_smul_kR (hρm : Measurable ρ) (hρi : Integrable ρ) (hs : 0 < s) (hb : 0 < b)
    {r : ℝ} (hr : 0 < r) (x : OneParticle d) :
    Integrable fun z => ρ (x - z) • kR s b r z := by
  refine ((hρi.comp_sub_left x).norm.const_mul (b * s * r ^ (-s - 1))).mono'
    ((hρm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.smul
      (continuous_kR hr).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_kR_le_bdd hs hb hr z) (norm_nonneg _)

lemma forceR_split (hρm : Measurable ρ) (hρi : Integrable ρ) (hs : 0 < s) (hb : 0 < b)
    {r : ℝ} (hr : 0 < r) (x : OneParticle d) :
    forceR s b r ρ x = (∫ z in ball (0 : OneParticle d) 1, (ρ (x - z) - ρ x) • kR s b r z) +
      ∫ z in (ball (0 : OneParticle d) 1)ᶜ, ρ (x - z) • kR s b r z := by
  have hi := integrable_smul_kR hρm hρi hs hb hr x
  rw [forceR, ← integral_add_compl measurableSet_ball hi]
  congr 1
  have hk : IntegrableOn (kR s b r) (ball (0 : OneParticle d) 1) :=
    ((continuous_kR hr).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have e : ∀ z, ρ (x - z) • kR s b r z = (ρ (x - z) - ρ x) • kR s b r z + ρ x • kR s b r z := by
    intro z; rw [← add_smul]; ring_nf
  have hi1 : IntegrableOn (fun z => (ρ (x - z) - ρ x) • kR s b r z) (ball (0 : OneParticle d) 1) := by
    have := hi.integrableOn.sub (hk.smul (ρ x))
    refine this.congr_fun (fun z _ => ?_) measurableSet_ball
    simp only [Pi.sub_apply, Pi.smul_apply, sub_smul]
  have hi2 : IntegrableOn (fun z => ρ x • kR s b r z) (ball (0 : OneParticle d) 1) := hk.smul (ρ x)
  simp_rw [e]
  rw [integral_add hi1 hi2, integral_smul, integral_ball_kR, smul_zero, add_zero]

/-- `∫_{B₁} bs|z|^{−s−1}|ρ(x−z)−ρ(x)| dz` as a Bochner integral. -/
lemma integrable_near_majorant (hs : 0 < s) (hb : 0 < b) (hρm : Measurable ρ) {x : OneParticle d}
    (hMx : Mfun s b ρ x < ⊤) :
    IntegrableOn (fun z => b * s * ‖z‖ ^ (-s - 1) * |ρ (x - z) - ρ x|)
      (ball (0 : OneParticle d) 1) := by
  refine integrable_of_abs_le ?_ (ae_of_all _ fun z => le_refl _) ?_
  · exact ((measurable_const.mul (measurable_norm.pow_const _)).mul
      ((hρm.comp (measurable_const.sub measurable_id)).sub measurable_const).abs).aestronglyMeasurable
  · refine lt_of_le_of_lt (le_of_eq ?_) hMx
    unfold Mfun
    refine lintegral_congr fun z => ?_
    rw [abs_of_nonneg (by positivity)]

lemma norm_near_le (hs : 0 < s) (hb : 0 < b) (hρm : Measurable ρ) {x : OneParticle d}
    (hMx : Mfun s b ρ x < ⊤) {r : ℝ} :
    ‖∫ z in ball (0 : OneParticle d) 1, (ρ (x - z) - ρ x) • kR s b r z‖ ≤ (Mfun s b ρ x).toReal := by
  have hI := integrable_near_majorant hs hb hρm hMx
  calc ‖∫ z in ball (0 : OneParticle d) 1, (ρ (x - z) - ρ x) • kR s b r z‖
      ≤ ∫ z in ball (0 : OneParticle d) 1, b * s * ‖z‖ ^ (-s - 1) * |ρ (x - z) - ρ x| :=
        norm_integral_le_of_norm_le hI (ae_of_all _ fun z => by
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (norm_kR_le hs hb z) (abs_nonneg _))
    _ = (Mfun s b ρ x).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => by positivity)
          hI.aestronglyMeasurable]
        rfl

lemma norm_far_le (hs : 0 < s) (hb : 0 < b) (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ)
    (x : OneParticle d) {r : ℝ} :
    ‖∫ z in (ball (0 : OneParticle d) 1)ᶜ, ρ (x - z) • kR s b r z‖ ≤ b * s * ∫ y, ρ y := by
  have hi : Integrable (fun z => b * s * ρ (x - z)) := (hρi.comp_sub_left x).const_mul _
  calc ‖∫ z in (ball (0 : OneParticle d) 1)ᶜ, ρ (x - z) • kR s b r z‖
      ≤ ∫ z in (ball (0 : OneParticle d) 1)ᶜ, b * s * ρ (x - z) := by
        refine norm_integral_le_of_norm_le hi.integrableOn ?_
        refine (ae_restrict_iff' measurableSet_ball.compl).2 (ae_of_all _ fun z hz => ?_)
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 _), mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_kR_le_one hs hb hz) (hρ0 _)
    _ ≤ ∫ z, b * s * ρ (x - z) :=
        setIntegral_le_integral hi (ae_of_all _ fun z => by
          have := hρ0 (x - z); positivity)
    _ = b * s * ∫ y, ρ y := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun y => ρ y) volume x]

lemma norm_forceR_le (hs : 0 < s) (hb : 0 < b) (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρi : Integrable ρ) {x : OneParticle d} (hMx : Mfun s b ρ x < ⊤) {r : ℝ} (hr : 0 < r) :
    ‖forceR s b r ρ x‖ ≤ (Mfun s b ρ x).toReal + b * s * ∫ y, ρ y := by
  rw [forceR_split hρm hρi hs hb hr]
  exact (norm_add_le _ _).trans (add_le_add (norm_near_le hs hb hρm hMx)
    (norm_far_le hs hb hρ0 hρi x))

lemma norm_force_le (hs : 0 < s) (hb : 0 < b) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρi : Integrable ρ) {x : OneParticle d} (hMx : Mfun s b ρ x < ⊤) :
    ‖force s b ρ x‖ ≤ (Mfun s b ρ x).toReal + b * s * ∫ y, ρ y := by
  have h1 : ‖nearF s b ρ x‖ ≤ (Mfun s b ρ x).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hMx.ne).1 (ofReal_norm_nearF_le hs hb x)
  exact (norm_add_le _ _).trans (add_le_add h1 (norm_farF_le hs hb hρ0 hρi x))

lemma tendsto_forceR (hd : 1 ≤ d) (hs : 0 < s) (hb : 0 < b) (hρm : Measurable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ) {x : OneParticle d} (hMx : Mfun s b ρ x < ⊤) :
    Tendsto (fun n => forceR s b (rseq n) ρ x) atTop (𝓝 (force s b ρ x)) := by
  have e : ∀ n, forceR s b (rseq n) ρ x =
      (∫ z in ball (0 : OneParticle d) 1, (ρ (x - z) - ρ x) • kR s b (rseq n) z) +
        ∫ z in (ball (0 : OneParticle d) 1)ᶜ, ρ (x - z) • kR s b (rseq n) z :=
    fun n => forceR_split hρm hρi hs hb (rseq_pos n) x
  refine Tendsto.congr (fun n => (e n).symm) ?_
  unfold force nearF farF
  have hρxm : Measurable fun z : OneParticle d => ρ (x - z) :=
    hρm.comp (measurable_const.sub measurable_id)
  refine Tendsto.add ?_ ?_
  · refine tendsto_integral_of_dominated_convergence
      (fun z => b * s * ‖z‖ ^ (-s - 1) * |ρ (x - z) - ρ x|)
      (fun n => ((hρxm.sub measurable_const).aestronglyMeasurable.smul
        (continuous_kR (rseq_pos n)).aestronglyMeasurable).restrict)
      (integrable_near_majorant hs hb hρm hMx) (fun n => ae_of_all _ fun z => ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_kR_le hs hb z) (abs_nonneg _)
    · filter_upwards [ae_restrict_of_ae (ae_ne_zero hd)] with z hz
      exact tendsto_const_nhds.smul (tendsto_kR hz rseq_tendsto)
  · have hi : Integrable (fun z => b * s * ρ (x - z)) := (hρi.comp_sub_left x).const_mul _
    refine tendsto_integral_of_dominated_convergence (fun z => b * s * ρ (x - z))
      (fun n => (hρxm.aestronglyMeasurable.smul
        (continuous_kR (rseq_pos n)).aestronglyMeasurable).restrict)
      hi.integrableOn (fun n => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_ball.compl).2 (ae_of_all _ fun z hz => ?_)
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 _), mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_kR_le_one hs hb hz) (hρ0 _)
    · filter_upwards [ae_restrict_of_ae (ae_ne_zero hd)] with z hz
      exact tendsto_const_nhds.smul (tendsto_kR hz rseq_tendsto)

lemma ae_Mfun_lt_top (hd : 1 ≤ d) (hs : 0 < s) (hb : 0 < b) (hsd : s < d)
    (hds : (d : ℝ) - 2 < s) (hρm : Measurable ρ) {C : ℝ}
    (hTr : ∀ z : OneParticle d, ∫⁻ x, ENNReal.ofReal ((ρ (x - z) - ρ x) ^ 2) ≤
      ENNReal.ofReal (C * ‖z‖ ^ (2 - ((d : ℝ) - s)))) :
    ∀ᵐ x ∂(volume : Measure (OneParticle d)), Mfun s b ρ x < ⊤ := by
  have h := lintegral_Mfun_sq_lt_top hd hs hb hsd hds hρm hTr
  filter_upwards [ae_lt_top ((measurable_Mfun hρm).pow_const 2) h.ne] with x hx
  by_contra hne
  rw [not_lt, top_le_iff] at hne
  rw [hne] at hx
  simp at hx

lemma measurable_forceR (hρm : Measurable ρ) {r : ℝ} (hr : 0 < r) :
    StronglyMeasurable (forceR (d := d) s b r ρ) := by
  have hm : StronglyMeasurable (fun p : OneParticle d × OneParticle d =>
      ρ (p.1 - p.2) • kR s b r p.2) :=
    ((hρm.comp (measurable_fst.sub measurable_snd)).smul
      ((continuous_kR hr).measurable.comp measurable_snd)).stronglyMeasurable
  exact hm.integral_prod_right'

lemma aestronglyMeasurable_force (hd : 1 ≤ d) (hs : 0 < s) (hb : 0 < b) (hsd : s < d)
    (hds : (d : ℝ) - 2 < s) (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ)
    {C : ℝ} (hTr : ∀ z : OneParticle d, ∫⁻ x, ENNReal.ofReal ((ρ (x - z) - ρ x) ^ 2) ≤
      ENNReal.ofReal (C * ‖z‖ ^ (2 - ((d : ℝ) - s)))) :
    AEStronglyMeasurable (force s b ρ) volume := by
  refine aestronglyMeasurable_of_tendsto_ae (f := fun n => forceR s b (rseq n) ρ) atTop
    (fun n => (measurable_forceR (s := s) (b := b) hρm (rseq_pos n)).aestronglyMeasurable) ?_
  filter_upwards [ae_Mfun_lt_top hd hs hb hsd hds hρm hTr] with x hx
  exact tendsto_forceR hd hs hb hρm hρ0 hρi hx

lemma lintegral_force_sq_lt_top (hd : 1 ≤ d) (hs : 0 < s) (hb : 0 < b) (hsd : s < d)
    (hds : (d : ℝ) - 2 < s) (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ)
    {C : ℝ} (hTr : ∀ z : OneParticle d, ∫⁻ x, ENNReal.ofReal ((ρ (x - z) - ρ x) ^ 2) ≤
      ENNReal.ofReal (C * ‖z‖ ^ (2 - ((d : ℝ) - s)))) (R : ℝ) :
    ∫⁻ x in ball (0 : OneParticle d) R, ENNReal.ofReal (‖force s b ρ x‖ ^ 2) < ⊤ := by
  set c := b * s * ∫ y, ρ y with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ ∫ y, ρ y := integral_nonneg hρ0
    positivity
  have hM := lintegral_Mfun_sq_lt_top hd hs hb hsd hds hρm hTr
  have hbd : ∀ᵐ x ∂(volume : Measure (OneParticle d)),
      ENNReal.ofReal (‖force s b ρ x‖ ^ 2) ≤ 2 * Mfun s b ρ x ^ 2 + ENNReal.ofReal (2 * c ^ 2) := by
    filter_upwards [ae_Mfun_lt_top hd hs hb hsd hds hρm hTr] with x hx
    have h1 := norm_force_le hs hb hρ0 hρi hx
    set m := (Mfun s b ρ x).toReal
    have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
    have h2 : ‖force s b ρ x‖ ^ 2 ≤ 2 * m ^ 2 + 2 * c ^ 2 := by
      have := norm_nonneg (force s b ρ x)
      nlinarith [sq_nonneg (m - c)]
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    refine (ENNReal.ofReal_add_le).trans (add_le_add ?_ le_rfl)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hm0,
      ENNReal.ofReal_toReal hx.ne]
  calc ∫⁻ x in ball (0 : OneParticle d) R, ENNReal.ofReal (‖force s b ρ x‖ ^ 2)
      ≤ ∫⁻ x in ball (0 : OneParticle d) R, (2 * Mfun s b ρ x ^ 2 + ENNReal.ofReal (2 * c ^ 2)) :=
        lintegral_mono_ae (ae_restrict_of_ae hbd)
    _ ≤ (∫⁻ x, 2 * Mfun s b ρ x ^ 2) +
          ENNReal.ofReal (2 * c ^ 2) * volume (ball (0 : OneParticle d) R) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        exact add_le_add (setLIntegral_le_lintegral _ _) le_rfl
    _ < ⊤ := by
        rw [lintegral_const_mul' _ _ (by norm_num)]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) hM,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top⟩

end RieszPoincare.EuclidPosCore
