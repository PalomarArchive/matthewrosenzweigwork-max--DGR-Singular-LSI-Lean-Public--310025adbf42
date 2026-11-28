import RieszPoincare.Providers.EuclidPosCore.ForceDesym
import RieszPoincare.Providers.EuclidPosCore.LogDensity

/-!
# `g*ρ ∈ L¹_loc` and its weak gradient is the force

* `locallyIntegrable_rieszConv`: `∫_{B_R} g*ρ ≤ (∫_{B₁} g + b|B_R|) ∫ρ` (source L2708–L2713);
* `weak_rieszConv`: `∫ ∂_w ψ (g*ρ) = −∫ ψ ⟪F, w⟫` — for the smoothed kernel `gR` this is
  integration by parts and Fubini (`∇(gR*ρ) = forceR`); let `r = 1/(n+1) → 0` by dominated
  convergence (`gR ≤ g`, `‖forceR‖ ≤ Mfun + bs`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore

variable {d : ℕ} {s b : ℝ} {ρ : OneParticle d → ℝ}

/-- The lower Riesz potential `∫ g(x−y) ρ(y) dy ∈ [0,∞]`. -/
noncomputable def Ufun (s b : ℝ) (ρ : OneParticle d → ℝ) (x : OneParticle d) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (rieszG s b (x - y) * ρ y)

lemma measurable_Ufun (hρm : Measurable ρ) : Measurable (Ufun (d := d) s b ρ) :=
  Measurable.lintegral_prod_right' (f := fun p : OneParticle d × OneParticle d =>
    ENNReal.ofReal (rieszG s b (p.1 - p.2) * ρ p.2))
    (ENNReal.measurable_ofReal.comp (((measurable_rieszG s b).comp
      (measurable_fst.sub measurable_snd)).mul (hρm.comp measurable_snd)))

lemma ofReal_rieszG_le (hs : 0 < s) (hb : 0 < b) (z : OneParticle d) :
    ENNReal.ofReal (rieszG s b z) ≤
      (ball (0 : OneParticle d) 1).indicator (fun z => ENNReal.ofReal (b * ‖z‖ ^ (-s))) z +
        ENNReal.ofReal b := by
  by_cases hz : z ∈ ball (0 : OneParticle d) 1
  · rw [indicator_of_mem hz]
    exact le_self_add
  · rw [indicator_of_notMem hz, zero_add]
    rw [mem_ball_zero_iff, not_lt] at hz
    refine ENNReal.ofReal_le_ofReal ?_
    unfold rieszG
    have : ‖z‖ ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz (by linarith)
    nlinarith

lemma setLIntegral_Ufun_lt_top (hd : 1 ≤ d) (hs : 0 < s) (hb : 0 < b) (hsd : s < d)
    (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ) (R : ℝ) :
    ∫⁻ x in ball (0 : OneParticle d) R, Ufun s b ρ x < ⊤ := by
  set B := ball (0 : OneParticle d) R
  set K := ∫⁻ z in ball (0 : OneParticle d) 1, ENNReal.ofReal (b * ‖z‖ ^ (-s))
  have hK : K < ⊤ := by
    have := RieszPoincare.Providers.AgreeEuclid.lintegral_indicator_ball_rpow_lt_top hd hsd
    rw [lintegral_indicator measurableSet_ball] at this
    simp only [K]
    simp_rw [ENNReal.ofReal_mul hb.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top this
  have hmeas : Measurable fun p : OneParticle d × OneParticle d =>
      ENNReal.ofReal (rieszG s b (p.1 - p.2) * ρ p.2) :=
    ENNReal.measurable_ofReal.comp (((measurable_rieszG s b).comp
      (measurable_fst.sub measurable_snd)).mul (hρm.comp measurable_snd))
  have hinner : ∀ y, ∫⁻ x in B, ENNReal.ofReal (rieszG s b (x - y) * ρ y) ≤
      ENNReal.ofReal (ρ y) * (K + ENNReal.ofReal b * volume B) := by
    intro y
    simp_rw [ENNReal.ofReal_mul' (hρ0 y)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
    refine mul_le_mul' le_rfl ?_
    calc ∫⁻ x in B, ENNReal.ofReal (rieszG s b (x - y))
        ≤ ∫⁻ x in B, ((ball (0 : OneParticle d) 1).indicator
            (fun z => ENNReal.ofReal (b * ‖z‖ ^ (-s))) (x - y) + ENNReal.ofReal b) :=
          lintegral_mono fun x => ofReal_rieszG_le hs hb _
      _ ≤ (∫⁻ x, (ball (0 : OneParticle d) 1).indicator
            (fun z => ENNReal.ofReal (b * ‖z‖ ^ (-s))) (x - y)) + ENNReal.ofReal b * volume B := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm]
          exact add_le_add (setLIntegral_le_lintegral _ _) le_rfl
      _ = K + ENNReal.ofReal b * volume B := by
          rw [lintegral_sub_right_eq_self (fun z => (ball (0 : OneParticle d) 1).indicator
            (fun z => ENNReal.ofReal (b * ‖z‖ ^ (-s))) z) y, lintegral_indicator measurableSet_ball]
  calc ∫⁻ x in B, Ufun s b ρ x
      = ∫⁻ y, ∫⁻ x in B, ENNReal.ofReal (rieszG s b (x - y) * ρ y) := by
        unfold Ufun
        exact lintegral_lintegral_swap (hmeas.aemeasurable.mono_ac
          (Measure.AbsolutelyContinuous.prod Measure.restrict_le_self.absolutelyContinuous
            Measure.AbsolutelyContinuous.rfl))
    _ ≤ ∫⁻ y, ENNReal.ofReal (ρ y) * (K + ENNReal.ofReal b * volume B) := lintegral_mono hinner
    _ = (∫⁻ y, ENNReal.ofReal (ρ y)) * (K + ENNReal.ofReal b * volume B) :=
        lintegral_mul_const _ hρm.ennreal_ofReal
    _ < ⊤ := ENNReal.mul_lt_top hρi.lintegral_lt_top (ENNReal.add_lt_top.2 ⟨hK,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top⟩)

lemma ofReal_abs_rieszConv_le (hb : 0 < b) (hρ0 : ∀ x, 0 ≤ ρ x) (x : OneParticle d) :
    ENNReal.ofReal |rieszConv s b ρ x| ≤ Ufun s b ρ x := by
  rw [← Real.norm_eq_abs, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
  rw [← ofReal_norm, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (rieszG_nonneg hb.le _) (hρ0 y))]

lemma locallyIntegrable_rieszConv (hd : 1 ≤ d) (hs : 0 < s) (hb : 0 < b) (hsd : s < d)
    (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ) :
    LocallyIntegrable (rieszConv s b ρ) volume := by
  refine locallyIntegrable_of_ball fun R => ⟨(measurable_rieszConv hρm).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
    (setLIntegral_Ufun_lt_top hd hs hb hsd hρm hρ0 hρi R)
  rw [Real.enorm_eq_ofReal_abs]
  exact ofReal_abs_rieszConv_le hb hρ0 x

lemma ae_Ufun_lt_top (hd : 1 ≤ d) (hs : 0 < s) (hb : 0 < b) (hsd : s < d)
    (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ) :
    ∀ᵐ x ∂(volume : Measure (OneParticle d)), Ufun s b ρ x < ⊤ := by
  have h : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (OneParticle d)),
      x ∈ ball (0 : OneParticle d) n → Ufun s b ρ x < ⊤ := by
    intro n
    rw [← ae_restrict_iff' measurableSet_ball]
    exact ae_lt_top (measurable_Ufun hρm) (setLIntegral_Ufun_lt_top hd hs hb hsd hρm hρ0 hρi n).ne
  filter_upwards [ae_all_iff.2 h] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by rw [mem_ball_zero_iff]; exact hn)

lemma integrable_rieszG_mul (hb : 0 < b) (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    {x : OneParticle d} (hx : Ufun s b ρ x < ⊤) :
    Integrable fun y => rieszG s b (x - y) * ρ y := by
  refine integrable_of_abs_le (((measurable_rieszG s b).comp
    (measurable_const.sub measurable_id)).mul hρm).aestronglyMeasurable
    (ae_of_all _ fun y => le_of_eq (abs_of_nonneg
      (mul_nonneg (rieszG_nonneg hb.le _) (hρ0 y)))) hx

lemma ae_ne_pt (hd : 1 ≤ d) (x : OneParticle d) :
    ∀ᵐ y ∂(volume : Measure (OneParticle d)), y ≠ x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [ae_iff]
  have : {a : OneParticle d | ¬a ≠ x} = {x} := by ext a; simp
  rw [this]
  exact measure_singleton x

/-- The smoothed potential `gR * ρ`. -/
noncomputable def uR (s b r : ℝ) (ρ : OneParticle d → ℝ) (x : OneParticle d) : ℝ :=
  ∫ y, gR s b r (x - y) * ρ y

lemma hasFDerivAt_gR_sub {r : ℝ} (hr : 0 < r) (x y : OneParticle d) :
    HasFDerivAt (fun x => gR s b r (x - y)) (innerSL ℝ (kR s b r (x - y))) x := by
  have h := (hasFDerivAt_gR (s := s) (b := b) hr (x - y)).comp x ((hasFDerivAt_id x).sub_const y)
  rw [ContinuousLinearMap.comp_id] at h
  exact h

/-- Weak gradient of the smoothed potential. -/
lemma weak_uR (hs : 0 < s) (hb : 0 < b) (hρm : Measurable ρ) (hρi : Integrable ρ) {r : ℝ}
    (hr : 0 < r) (ψ : OneParticle d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ)
    (w : OneParticle d) :
    ∫ x, fderiv ℝ ψ x w * uR s b r ρ x = -∫ x, ψ x * ⟪forceR s b r ρ x, w⟫ := by
  have hdψc : Continuous fun x => fderiv ℝ ψ x w :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψs : HasCompactSupport fun x => fderiv ℝ ψ x w :=
    (hψs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : OneParticle d →L[ℝ] ℝ => L w) (by simp)
  have hdψi : Integrable fun x => fderiv ℝ ψ x w := hdψc.integrable_of_hasCompactSupport hdψs
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψs
  set Kg := b * r ^ (-s)
  set Kk := b * s * r ^ (-s - 1)
  have hgc := continuous_gR (d := d) (s := s) (b := b) hr
  have hkc := continuous_kR (d := d) (s := s) (b := b) hr
  -- first Fubini
  have hI1 : Integrable (fun p : OneParticle d × OneParticle d =>
      fderiv ℝ ψ p.1 w * (gR s b r (p.1 - p.2) * ρ p.2)) (volume.prod volume) := by
    refine ((hdψi.norm.mul_prod hρi.norm).const_mul Kg).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (hdψc.comp continuous_fst).aestronglyMeasurable.mul
        ((hgc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
          (hρm.comp measurable_snd).aestronglyMeasurable)
    · simp only [norm_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (gR_nonneg hb.le _)]
      have := gR_le_bdd hs hb hr (p.1 - p.2)
      have h1 := abs_nonneg (fderiv ℝ ψ p.1 w)
      have h2 := abs_nonneg (ρ p.2)
      calc |fderiv ℝ ψ p.1 w| * (gR s b r (p.1 - p.2) * |ρ p.2|)
          ≤ |fderiv ℝ ψ p.1 w| * (Kg * |ρ p.2|) := by gcongr
        _ = Kg * (|fderiv ℝ ψ p.1 w| * |ρ p.2|) := by ring
  have e1 : ∫ x, fderiv ℝ ψ x w * uR s b r ρ x =
      ∫ y, ρ y * ∫ x, fderiv ℝ ψ x w * gR s b r (x - y) := by
    have : ∀ x, fderiv ℝ ψ x w * uR s b r ρ x =
        ∫ y, fderiv ℝ ψ x w * (gR s b r (x - y) * ρ y) := fun x => by
      rw [uR, integral_const_mul]
    simp_rw [this]
    rw [integral_integral_swap hI1]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [← integral_const_mul]
    congr 1; ext x; ring
  -- integration by parts in `x`
  have hibp : ∀ y, ∫ x, fderiv ℝ ψ x w * gR s b r (x - y) =
      -∫ x, ψ x * ⟪kR s b r (x - y), w⟫ := by
    intro y
    have hgyc : Continuous fun x => gR s b r (x - y) := hgc.comp (continuous_id.sub continuous_const)
    have hd : ∀ x, fderiv ℝ (fun x => gR s b r (x - y)) x w = ⟪kR s b r (x - y), w⟫ := by
      intro x; rw [(hasFDerivAt_gR_sub hr x y).fderiv, innerSL_apply_apply]
    have hkyc : Continuous fun x => ⟪kR s b r (x - y), w⟫ :=
      (hkc.comp (continuous_id.sub continuous_const)).inner continuous_const
    have hi2 : Integrable fun x => ψ x * fderiv ℝ (fun x => gR s b r (x - y)) x w := by
      simp only [hd]
      exact (hψ.continuous.mul hkyc).integrable_of_hasCompactSupport hψs.mul_right
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ψ)
      (g := fun x => gR s b r (x - y)) (v := w)
      ((hdψc.mul hgyc).integrable_of_hasCompactSupport hdψs.mul_right) hi2
      ((hψ.continuous.mul hgyc).integrable_of_hasCompactSupport hψs.mul_right)
      (fun x _ => (hψ.differentiable (by simp)).differentiableAt)
      (fun x _ => (hasFDerivAt_gR_sub hr x y).differentiableAt)
    have e : ∀ x, ψ x * fderiv ℝ (fun x => gR s b r (x - y)) x w =
        ψ x * ⟪kR s b r (x - y), w⟫ := fun x => by rw [hd]
    simp_rw [e] at h
    rw [h, neg_neg]
  rw [e1]
  simp_rw [hibp]
  -- second Fubini
  have hI2 : Integrable (fun p : OneParticle d × OneParticle d =>
      ρ p.2 * (ψ p.1 * ⟪kR s b r (p.1 - p.2), w⟫)) (volume.prod volume) := by
    refine ((hψi.norm.mul_prod hρi.norm).const_mul (Kk * ‖w‖)).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (hρm.comp measurable_snd).aestronglyMeasurable.mul
        ((hψ.continuous.comp continuous_fst).aestronglyMeasurable.mul
          ((hkc.comp (continuous_fst.sub continuous_snd)).inner continuous_const).aestronglyMeasurable)
    · simp only [norm_mul, Real.norm_eq_abs]
      have h3 : |⟪kR s b r (p.1 - p.2), w⟫| ≤ Kk * ‖w‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_kR_le_bdd hs hb hr _) (norm_nonneg _))
      have h1 := abs_nonneg (ψ p.1)
      have h2 := abs_nonneg (ρ p.2)
      calc |ρ p.2| * (|ψ p.1| * |⟪kR s b r (p.1 - p.2), w⟫|)
          ≤ |ρ p.2| * (|ψ p.1| * (Kk * ‖w‖)) := by gcongr
        _ = Kk * ‖w‖ * (|ψ p.1| * |ρ p.2|) := by ring
  have e2 : ∫ y, ρ y * -∫ x, ψ x * ⟪kR s b r (x - y), w⟫ =
      -∫ x, ∫ y, ρ y * (ψ x * ⟪kR s b r (x - y), w⟫) := by
    have hI2' : Integrable (Function.uncurry fun x y =>
        ρ y * (ψ x * ⟪kR s b r (x - y), w⟫)) (volume.prod volume) := hI2
    rw [integral_integral_swap hI2', ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [mul_neg, ← integral_const_mul]
  rw [e2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  have hi : Integrable fun y => ρ y • kR s b r (x - y) := by
    refine (hρi.norm.const_mul Kk).mono' (hρm.aestronglyMeasurable.smul
      (hkc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_kR_le_bdd hs hb hr _) (norm_nonneg _)
  have hF : ∫ y, ρ y • kR s b r (x - y) = forceR s b r ρ x := by
    rw [forceR, ← integral_sub_left_eq_self (fun z => ρ (x - z) • kR s b r z) volume x]
    simp only [sub_sub_cancel]
  calc ∫ y, ρ y * (ψ x * ⟪kR s b r (x - y), w⟫)
      = ψ x * ∫ y, ⟪w, ρ y • kR s b r (x - y)⟫ := by
        rw [← integral_const_mul]
        congr 1; ext y
        rw [real_inner_smul_right, real_inner_comm]; ring
    _ = ψ x * ⟪forceR s b r ρ x, w⟫ := by
        rw [integral_inner hi, hF, real_inner_comm]

lemma locallyIntegrable_Ufun_toReal (hd : 1 ≤ d) (hs : 0 < s) (hb : 0 < b) (hsd : s < d)
    (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ) :
    LocallyIntegrable (fun x => (Ufun s b ρ x).toReal) volume := by
  refine locallyIntegrable_of_ball fun R =>
    ⟨(measurable_Ufun hρm).ennreal_toReal.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
    (setLIntegral_Ufun_lt_top hd hs hb hsd hρm hρ0 hρi R)
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

lemma locallyIntegrable_Mfun_toReal (hρm : Measurable ρ) (hM : ∫⁻ x, Mfun s b ρ x ^ 2 < ⊤) :
    LocallyIntegrable (fun x => (Mfun s b ρ x).toReal) volume := by
  have h1 : LocallyIntegrable (fun x => (Mfun s b ρ x).toReal ^ 2 + 1) volume :=
    (integrable_Mfun_sq hρm hM).locallyIntegrable.add (locallyIntegrable_const 1)
  refine h1.mono (measurable_Mfun hρm).ennreal_toReal.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ((Mfun s b ρ x).toReal - 1)]

/-- **Weak gradient of `g*ρ`.** -/
theorem weak_rieszConv (hd : 1 ≤ d) (hs : 0 < s) (hb : 0 < b) (hsd : s < d)
    (hds : (d : ℝ) - 2 < s) (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ)
    {C : ℝ} (hTr : ∀ z : OneParticle d, ∫⁻ x, ENNReal.ofReal ((ρ (x - z) - ρ x) ^ 2) ≤
      ENNReal.ofReal (C * ‖z‖ ^ (2 - ((d : ℝ) - s))))
    (ψ : OneParticle d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ)
    (w : OneParticle d) :
    ∫ x, fderiv ℝ ψ x w * rieszConv s b ρ x = -∫ x, ψ x * ⟪force s b ρ x, w⟫ := by
  have hdψc : Continuous fun x => fderiv ℝ ψ x w :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψs : HasCompactSupport fun x => fderiv ℝ ψ x w :=
    (hψs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : OneParticle d →L[ℝ] ℝ => L w) (by simp)
  have hU := ae_Ufun_lt_top hd hs hb hsd hρm hρ0 hρi
  have hgRi : ∀ n x, Integrable fun y => gR s b (rseq n) (x - y) * ρ y := by
    intro n x
    refine (hρi.const_mul (b * rseq n ^ (-s))).mono'
      (((continuous_gR (rseq_pos n)).comp (continuous_const.sub continuous_id)
        ).aestronglyMeasurable.mul hρm.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gR_nonneg hb.le _), abs_of_nonneg (hρ0 y)]
    exact mul_le_mul_of_nonneg_right (gR_le_bdd hs hb (rseq_pos n) _) (hρ0 y)
  have huR_lim : ∀ x, Ufun s b ρ x < ⊤ →
      Tendsto (fun n => uR s b (rseq n) ρ x) atTop (𝓝 (rieszConv s b ρ x)) := by
    intro x hx
    refine tendsto_integral_of_dominated_convergence (fun y => rieszG s b (x - y) * ρ y)
      (fun n => (hgRi n x).aestronglyMeasurable) (integrable_rieszG_mul hb hρm hρ0 hx)
      (fun n => ?_) ?_
    · filter_upwards [ae_ne_pt hd x] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gR_nonneg hb.le _) (hρ0 y))]
      exact mul_le_mul_of_nonneg_right (gR_le hs hb _ (sub_ne_zero.2 hy.symm)) (hρ0 y)
    · filter_upwards [ae_ne_pt hd x] with y hy
      exact (tendsto_gR (sub_ne_zero.2 hy.symm) rseq_tendsto).mul_const _
  have huR_bd : ∀ n x, Ufun s b ρ x < ⊤ → |uR s b (rseq n) ρ x| ≤ (Ufun s b ρ x).toReal := by
    intro n x hx
    rw [uR, abs_of_nonneg (integral_nonneg fun y => mul_nonneg (gR_nonneg hb.le _) (hρ0 y))]
    have hi := integrable_rieszG_mul hb hρm hρ0 hx
    calc ∫ y, gR s b (rseq n) (x - y) * ρ y ≤ ∫ y, rieszG s b (x - y) * ρ y := by
          refine integral_mono_ae (hgRi n x) hi ?_
          filter_upwards [ae_ne_pt hd x] with y hy
          exact mul_le_mul_of_nonneg_right (gR_le hs hb _ (sub_ne_zero.2 hy.symm)) (hρ0 y)
      _ = (Ufun s b ρ x).toReal := by
          rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y =>
            mul_nonneg (rieszG_nonneg hb.le _) (hρ0 y)) hi.aestronglyMeasurable]
          rfl
  have huRm : ∀ n, StronglyMeasurable (uR (d := d) s b (rseq n) ρ) := by
    intro n
    have hm : StronglyMeasurable (fun p : OneParticle d × OneParticle d =>
        gR s b (rseq n) (p.1 - p.2) * ρ p.2) :=
      (((continuous_gR (rseq_pos n)).measurable.comp (measurable_fst.sub measurable_snd)).mul
        (hρm.comp measurable_snd)).stronglyMeasurable
    exact hm.integral_prod_right'
  have hL : Tendsto (fun n => ∫ x, fderiv ℝ ψ x w * uR s b (rseq n) ρ x) atTop
      (𝓝 (∫ x, fderiv ℝ ψ x w * rieszConv s b ρ x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖fderiv ℝ ψ x w‖ * (Ufun s b ρ x).toReal)
      (fun n => hdψc.aestronglyMeasurable.mul (huRm n).aestronglyMeasurable)
      ((locallyIntegrable_Ufun_toReal hd hs hb hsd hρm hρ0 hρi).integrable_smul_left_of_hasCompactSupport
        hdψc.norm hdψs.norm) (fun n => ?_) ?_
    · filter_upwards [hU] with x hx
      rw [norm_mul, Real.norm_eq_abs (uR s b (rseq n) ρ x)]
      exact mul_le_mul_of_nonneg_left (huR_bd n x hx) (norm_nonneg _)
    · filter_upwards [hU] with x hx
      exact tendsto_const_nhds.mul (huR_lim x hx)
  -- right side
  set c := b * s * ∫ y, ρ y with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ ∫ y, ρ y := integral_nonneg hρ0
    positivity
  have hM := lintegral_Mfun_sq_lt_top hd hs hb hsd hds hρm hTr
  have hbl : LocallyIntegrable (fun x => ‖w‖ * ((Mfun s b ρ x).toReal + c)) volume :=
    ((locallyIntegrable_Mfun_toReal hρm hM).add (locallyIntegrable_const c)).smul ‖w‖
  have hR : Tendsto (fun n => ∫ x, ψ x * ⟪forceR s b (rseq n) ρ x, w⟫) atTop
      (𝓝 (∫ x, ψ x * ⟪force s b ρ x, w⟫)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖ψ x‖ * (‖w‖ * ((Mfun s b ρ x).toReal + c)))
      (fun n => hψ.continuous.aestronglyMeasurable.mul
        ((measurable_forceR hρm (rseq_pos n)).aestronglyMeasurable.inner
          aestronglyMeasurable_const))
      (hbl.integrable_smul_left_of_hasCompactSupport hψ.continuous.norm hψs.norm)
      (fun n => ?_) ?_
    · filter_upwards [ae_Mfun_lt_top hd hs hb hsd hds hρm hTr] with x hx
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_forceR_le hs hb hρm hρ0 hρi hx (rseq_pos n))
        (norm_nonneg _)
    · filter_upwards [ae_Mfun_lt_top hd hs hb hsd hds hρm hTr] with x hx
      exact tendsto_const_nhds.mul ((tendsto_forceR hd hs hb hρm hρ0 hρi hx).inner
        tendsto_const_nhds)
  have heq : ∀ n, ∫ x, fderiv ℝ ψ x w * uR s b (rseq n) ρ x =
      -∫ x, ψ x * ⟪forceR s b (rseq n) ρ x, w⟫ := fun n =>
    weak_uR hs hb hρm hρi (rseq_pos n) ψ hψ hψs w
  exact tendsto_nhds_unique hL (hR.neg.congr fun n => (heq n).symm)

end RieszPoincare.EuclidPosCore
