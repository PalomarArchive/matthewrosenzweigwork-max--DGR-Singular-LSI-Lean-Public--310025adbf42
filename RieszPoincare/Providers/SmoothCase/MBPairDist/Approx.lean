module

public import RieszPoincare.Providers.SmoothCase.MBPairDist.OneBody

@[expose] public section

set_option autoImplicit false

/-!
# `L²` approximate identity on `𝕋^d` (one-body limit, source L797–L798)

`∫ (η_ε * G)·h dm → ∫ G·h dm` as `ε → 0` for `G, h ∈ L²(𝕋^d; ℝ^d)` (`tendsto_convG`): the
uniform bound `|∫ (η_ε * F)·h| ≤ (δ⁻¹‖F‖₂² + δ‖h‖₂²)/2` (`abs_integral_convG_le`, from
`|a b| ≤ a²/(2δ) + δ b²/2` and `∫ η_ε = 1`), density of bounded continuous functions in `L²`, and
uniform convergence `η_ε * φ → φ` for continuous `φ` (`convG_sub_le`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff RealInnerProductSpace ENNReal

namespace RieszPoincare.Providers.SmoothCase.MBPairDist

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase.MacroBnd
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

theorem norm_torusProj_le (y : E d) : ‖torusProj d y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  simp only [torusProj]
  exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))).trans
    (PiLp.norm_apply_le y j)

theorem dist_le_norm_shortLift (x t : UnitAddTorus (Fin d)) :
    dist t x ≤ ‖shortLift d (x - t)‖ := by
  rw [dist_comm, dist_eq_norm]
  have := norm_torusProj_le (shortLift d (x - t))
  rwa [torusProj_shortLift] at this

/-- The torus mollifier kernel `η_ε(x - t)`. -/
noncomputable def etaK (d : ℕ) (ε : ℝ) (x t : UnitAddTorus (Fin d)) : ℝ :=
  moll d ε (shortLift d (x - t))

theorem measurable_moll_shortLift (ε : ℝ) :
    Measurable fun w : UnitAddTorus (Fin d) => moll d ε (shortLift d w) :=
  (moll_contDiff ε).continuous.measurable.comp measurable_shortLift

theorem integral_moll_shortLift {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ w : UnitAddTorus (Fin d), moll d ε (shortLift d w) = 1 := by
  rw [integral_shortLift ((moll_contDiff ε).continuous.stronglyMeasurable)
    (moll_smallSupp hε hε1).vanish38, moll_integral hε]

theorem integrable_moll_shortLift {ε : ℝ} (hε : 0 < ε) :
    Integrable fun w : UnitAddTorus (Fin d) => moll d ε (shortLift d w) := by
  obtain ⟨M, -, hM⟩ := moll_bdd (d := d) hε
  exact Integrable.of_bound (measurable_moll_shortLift ε).aestronglyMeasurable M
    (Eventually.of_forall fun w => hM _)

theorem integral_etaK_left {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : UnitAddTorus (Fin d)) :
    ∫ t, etaK d ε x t = 1 := by
  unfold etaK
  rw [integral_sub_left_eq_self (fun w => moll d ε (shortLift d w)) volume x,
    integral_moll_shortLift hε hε1]

theorem integral_etaK_right {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (t : UnitAddTorus (Fin d)) :
    ∫ x, etaK d ε x t = 1 := by
  unfold etaK
  rw [integral_sub_right_eq_self (fun w => moll d ε (shortLift d w)) t,
    integral_moll_shortLift hε hε1]

theorem stronglyMeasurable_convG (ε : ℝ) {F : UnitAddTorus (Fin d) → E d}
    (hF : StronglyMeasurable F) : StronglyMeasurable (convG d ε F) := by
  refine StronglyMeasurable.integral_prod_right (f := fun x t =>
    moll d ε (shortLift d (x - t)) • F t) ?_
  exact (((measurable_moll_shortLift ε).comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.smul
    (hF.comp_measurable measurable_snd))

theorem amgm {p q δ : ℝ} (hδ : 0 < δ) : p * q ≤ p ^ 2 / (2 * δ) + δ * q ^ 2 / 2 := by
  have h : 0 ≤ (p - δ * q) ^ 2 / (2 * δ) := by positivity
  have e : (p - δ * q) ^ 2 / (2 * δ) = p ^ 2 / (2 * δ) + δ * q ^ 2 / 2 - p * q := by
    field_simp; ring
  linarith

/-- The uniform `L²` pairing bound, with integrability. -/
theorem abs_integral_convG_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {F h : UnitAddTorus (Fin d) → E d} (hFm : StronglyMeasurable F) (hF2 : MemLp F 2)
    (hhm : StronglyMeasurable h) (hh2 : MemLp h 2) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x => ⟪convG d ε F x, h x⟫) ∧
      |∫ x, ⟪convG d ε F x, h x⟫| ≤
        ((∫ t, ‖F t‖ ^ 2) / δ + δ * ∫ x, ‖h x‖ ^ 2) / 2 := by
  have hF1 : Integrable F := hF2.integrable one_le_two
  have hFsq : Integrable fun t => ‖F t‖ ^ 2 := hF2.integrable_norm_pow two_ne_zero
  have hhsq : Integrable fun x => ‖h x‖ ^ 2 := hh2.integrable_norm_pow two_ne_zero
  obtain ⟨M, hM0, hM⟩ := moll_bdd (d := d) hε
  have hη0 : ∀ x t, 0 ≤ etaK d ε x t := fun x t => moll_nonneg hε _
  have hηm : Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => etaK d ε p.1 p.2 :=
    (measurable_moll_shortLift ε).comp (measurable_fst.sub measurable_snd)
  -- `Φ(x) = ∫ η(x,t) |F t|²`
  set Φ : UnitAddTorus (Fin d) → ℝ := fun x => ∫ t, etaK d ε x t * ‖F t‖ ^ 2
  have hjoint : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      etaK d ε p.1 p.2 * ‖F p.2‖ ^ 2) (volume.prod volume) := by
    have h1 := hFsq.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
      (integrable_moll_shortLift (d := d) hε)
    refine h1.congr (Eventually.of_forall fun p => ?_)
    simp only [ContinuousLinearMap.mul_apply', etaK]
    ring
  have hΦi : Integrable Φ := hjoint.integral_prod_left
  have hΦint : ∫ x, Φ x = ∫ t, ‖F t‖ ^ 2 := by
    simp only [Φ]
    rw [integral_integral_swap hjoint]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [integral_mul_const, integral_etaK_right hε hε1, one_mul]
  set R : UnitAddTorus (Fin d) → ℝ := fun x => Φ x / (2 * δ) + δ * ‖h x‖ ^ 2 / 2
  have hRi : Integrable R := (hΦi.div_const _).add ((hhsq.const_mul δ).div_const 2)
  have hpt : ∀ x, ‖⟪convG d ε F x, h x⟫‖ ≤ R x := by
    intro x
    have hiF : Integrable fun t => etaK d ε x t * ‖F t‖ :=
      hF1.norm.bdd_mul (c := M) ((hηm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (Eventually.of_forall fun t => hM _)
    have hiF2 : Integrable fun t => etaK d ε x t * ‖F t‖ ^ 2 :=
      hFsq.bdd_mul (c := M) ((hηm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (Eventually.of_forall fun t => hM _)
    have hiη : Integrable fun t => etaK d ε x t :=
      (integrable_moll_shortLift (d := d) hε).comp_sub_left x
    have h1 : ‖convG d ε F x‖ ≤ ∫ t, etaK d ε x t * ‖F t‖ := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [norm_smul, etaK, Real.norm_of_nonneg (moll_nonneg hε _)]
    rw [Real.norm_eq_abs]
    calc |⟪convG d ε F x, h x⟫| ≤ ‖convG d ε F x‖ * ‖h x‖ := abs_real_inner_le_norm _ _
      _ ≤ (∫ t, etaK d ε x t * ‖F t‖) * ‖h x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ∫ t, etaK d ε x t * (‖F t‖ * ‖h x‖) := by
          rw [← integral_mul_const]; congr 1; funext t; ring
      _ ≤ ∫ t, etaK d ε x t * (‖F t‖ ^ 2 / (2 * δ) + δ * ‖h x‖ ^ 2 / 2) := by
          refine integral_mono (by
            refine (hiF.mul_const ‖h x‖).congr (Eventually.of_forall fun t => ?_)
            simp only; ring) ?_ fun t => mul_le_mul_of_nonneg_left (amgm hδ) (hη0 x t)
          refine ((hiF2.div_const (2 * δ)).add (hiη.mul_const (δ * ‖h x‖ ^ 2 / 2))).congr
            (Eventually.of_forall fun t => ?_)
          simp only [Pi.add_apply]; ring
      _ = R x := by
          have e : (fun t => etaK d ε x t * (‖F t‖ ^ 2 / (2 * δ) + δ * ‖h x‖ ^ 2 / 2)) =
              fun t => etaK d ε x t * ‖F t‖ ^ 2 / (2 * δ) + etaK d ε x t * (δ * ‖h x‖ ^ 2 / 2) := by
            funext t; ring
          rw [e, integral_add (hiF2.div_const _) (hiη.mul_const _), integral_div,
            integral_mul_const, integral_etaK_left hε hε1]
          simp only [R, Φ]; ring
  have hmeas : AEStronglyMeasurable (fun x => ⟪convG d ε F x, h x⟫) volume :=
    ((stronglyMeasurable_convG ε hFm).inner hhm).aestronglyMeasurable
  have hint : Integrable (fun x => ⟪convG d ε F x, h x⟫) :=
    hRi.mono' hmeas (Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hRi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  simp only [R]
  rw [integral_add (hΦi.div_const _) ((hhsq.const_mul δ).div_const 2), integral_div,
    integral_div, integral_const_mul, hΦint]
  field_simp

theorem convG_sub {ε : ℝ} (hε : 0 < ε) {F F' : UnitAddTorus (Fin d) → E d} (hF : Integrable F)
    (hF' : Integrable F') (x : UnitAddTorus (Fin d)) :
    convG d ε (F - F') x = convG d ε F x - convG d ε F' x := by
  unfold convG
  rw [← integral_sub (integrable_convG_integrand hε hF x) (integrable_convG_integrand hε hF' x)]
  simp only [Pi.sub_apply, smul_sub]

/-- Uniform convergence `η_ε * φ → φ` for continuous `φ`. -/
theorem convG_sub_le {φ : UnitAddTorus (Fin d) → E d} (hφ : Continuous φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ ε, 0 < ε → ε ≤ 1 → ε ≤ r → ∀ x, ‖convG d ε φ x - φ x‖ ≤ δ := by
  obtain ⟨r, hr, hrφ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hφ) δ hδ
  refine ⟨r / 2, by positivity, fun ε hε hε1 hεr x => ?_⟩
  obtain ⟨M, -, hM⟩ := moll_bdd (d := d) hε
  have hφb : ∃ B, ∀ t, ‖φ t‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
    exact ⟨B, fun t => hB t (mem_univ _)⟩
  obtain ⟨B, hB⟩ := hφb
  have hφi : Integrable φ := Integrable.of_bound hφ.aestronglyMeasurable B
    (Eventually.of_forall hB)
  have hiη : Integrable fun t => moll d ε (shortLift d (x - t)) :=
    (integrable_moll_shortLift (d := d) hε).comp_sub_left x
  have hrep : convG d ε φ x - φ x = ∫ t, moll d ε (shortLift d (x - t)) • (φ t - φ x) := by
    have h1 : φ x = ∫ t, moll d ε (shortLift d (x - t)) • φ x := by
      rw [integral_smul_const, show ∫ t, moll d ε (shortLift d (x - t)) = 1 from
        integral_etaK_left hε hε1 x, one_smul]
    conv_lhs => rw [h1]
    unfold convG
    rw [← integral_sub (integrable_convG_integrand hε hφi x) (hiη.smul_const _)]
    simp only [smul_sub]
  rw [hrep]
  refine (norm_integral_le_of_norm_le (hiη.mul_const δ) (Eventually.of_forall fun t => ?_)).trans
    (le_of_eq (by rw [integral_mul_const, show ∫ t, moll d ε (shortLift d (x - t)) = 1 from
        integral_etaK_left hε hε1 x, one_mul]))
  rw [norm_smul, Real.norm_of_nonneg (moll_nonneg hε _)]
  by_cases ht : ε ≤ ‖shortLift d (x - t)‖
  · simp [etaK, moll_eq_zero' hε ht]
  · push Not at ht
    refine mul_le_mul_of_nonneg_left ?_ (moll_nonneg hε _)
    have hd : dist t x < r := lt_of_le_of_lt (dist_le_norm_shortLift x t) (by linarith)
    have := hrφ hd
    rw [dist_eq_norm] at this
    exact this.le

/-- **One-body limit**: `∫ (η_ε * G)·h → ∫ G·h`. -/
theorem tendsto_convG {G h : UnitAddTorus (Fin d) → E d} (hGm : StronglyMeasurable G)
    (hG2 : MemLp G 2) (hhm : StronglyMeasurable h) (hh2 : MemLp h 2) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪convG d (ε n) G x, h x⟫) atTop (𝓝 (∫ x, ⟪G x, h x⟫)) := by
  have hG1 : Integrable G := hG2.integrable one_le_two
  have hh1 : Integrable h := hh2.integrable one_le_two
  have hhsq : Integrable fun x => ‖h x‖ ^ 2 := hh2.integrable_norm_pow two_ne_zero
  set A := ∫ x, ‖h x‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun x => by positivity
  set A1 := ∫ x, ‖h x‖
  have hA1 : 0 ≤ A1 := integral_nonneg fun x => by positivity
  rw [Metric.tendsto_atTop]
  intro η hη
  set δ := η / (4 * (A + 1))
  have hδ : 0 < δ := by positivity
  -- approximate `G` by a bounded continuous `φ`
  have hG2' : MemLp G (ENNReal.ofReal 2) := by simpa using hG2
  obtain ⟨φ, hφ, hφ2⟩ := hG2'.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0 : ℝ) < 2) (pow_pos hδ 2)
  set f : UnitAddTorus (Fin d) → E d := ⇑φ with hf
  have hfc : Continuous f := φ.continuous
  have hφ2' : MemLp f 2 := by simpa using hφ2
  have hφ1 : Integrable f := hφ2'.integrable one_le_two
  have hφsq : ∫ x, ‖G x - f x‖ ^ 2 ≤ δ ^ 2 := by
    refine le_trans (le_of_eq ?_) hφ
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← Real.rpow_natCast]; norm_num
  have hD2 : MemLp (G - f) 2 := hG2.sub hφ2'
  have hDsq : ∫ t, ‖(G - f) t‖ ^ 2 ≤ δ ^ 2 := by simpa using hφsq
  -- uniform convergence for `φ`
  set δ₂ := η / (4 * (A1 + 1))
  have hδ₂ : 0 < δ₂ := by positivity
  obtain ⟨r, hr, hrφ⟩ := convG_sub_le (d := d) hfc hδ₂
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hε0.eventually (gt_mem_nhds hr))
  refine ⟨N, fun n hn => ?_⟩
  have hεn := hε n
  have hεr : ε n ≤ r := (hN n hn).le
  obtain ⟨hT1i, hT1⟩ := abs_integral_convG_le hεn (hε1 n)
    (hGm.sub hfc.stronglyMeasurable) hD2 hhm hh2 hδ
  have hT2i : Integrable fun x => ⟪convG d (ε n) f x - f x, h x⟫ := by
    refine Integrable.mono' (hh1.norm.const_mul δ₂) ?_ (Eventually.of_forall fun x => ?_)
    · exact (((stronglyMeasurable_convG (ε n) hfc.stronglyMeasurable).sub
        hfc.stronglyMeasurable).inner hhm).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hrφ (ε n) hεn (hε1 n) hεr x) (norm_nonneg _))
  have hT2 : |∫ x, ⟪convG d (ε n) f x - f x, h x⟫| ≤ δ₂ * A1 := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hh1.norm.const_mul δ₂) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hrφ (ε n) hεn (hε1 n) hεr x) (norm_nonneg _))
  -- third term
  have hsqD : Integrable fun x => ‖(G - f) x‖ ^ 2 := hD2.integrable_norm_pow two_ne_zero
  have hT3b : ∀ x, ‖⟪(f - G) x, h x⟫‖ ≤ ‖(G - f) x‖ ^ 2 / (2 * δ) + δ * ‖h x‖ ^ 2 / 2 := by
    intro x
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [show (f - G) x = -(G - f) x by simp, norm_neg]
    exact amgm hδ
  have hT3R : Integrable fun x => ‖(G - f) x‖ ^ 2 / (2 * δ) + δ * ‖h x‖ ^ 2 / 2 :=
    (hsqD.div_const _).add ((hhsq.const_mul δ).div_const 2)
  have hT3i : Integrable fun x => ⟪(f - G) x, h x⟫ :=
    hT3R.mono' (((hfc.stronglyMeasurable.sub hGm).inner hhm).aestronglyMeasurable)
      (Eventually.of_forall hT3b)
  have hT3 : |∫ x, ⟪(f - G) x, h x⟫| ≤ (δ ^ 2 / δ + δ * A) / 2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hT3R (Eventually.of_forall hT3b)).trans ?_
    rw [integral_add (hsqD.div_const _) ((hhsq.const_mul δ).div_const 2), integral_div,
      integral_div, integral_const_mul]
    have : (∫ x, ‖(G - f) x‖ ^ 2) / (2 * δ) ≤ δ ^ 2 / (2 * δ) :=
      div_le_div_of_nonneg_right hDsq (by positivity)
    have e : (δ ^ 2 / δ + δ * A) / 2 = δ ^ 2 / (2 * δ) + δ * A / 2 := by field_simp
    rw [e]; linarith
  -- decomposition
  have hGi : Integrable fun x => ⟪G x, h x⟫ := by
    refine Integrable.mono' (((hG2.integrable_norm_pow two_ne_zero).div_const (2 * 1)).add
      ((hhsq.const_mul 1).div_const 2)) ((hGm.inner hhm).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (amgm one_pos)
  have hCi := (abs_integral_convG_le hεn (hε1 n) hGm hG2 hhm hh2 one_pos).1
  have hdec : (∫ x, ⟪convG d (ε n) G x, h x⟫) - ∫ x, ⟪G x, h x⟫ =
      (∫ x, ⟪convG d (ε n) (G - f) x, h x⟫) + (∫ x, ⟪convG d (ε n) f x - f x, h x⟫) +
        ∫ x, ⟪(f - G) x, h x⟫ := by
    have h12 : Integrable (fun x => ⟪convG d (ε n) (G - f) x, h x⟫ +
        ⟪convG d (ε n) f x - f x, h x⟫) := hT1i.add hT2i
    rw [← integral_sub hCi hGi, ← integral_add hT1i hT2i, ← integral_add h12 hT3i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    rw [convG_sub hεn hG1 hφ1 x]
    simp only [Pi.sub_apply, inner_sub_left]
    ring
  rw [Real.dist_eq, hdec]
  have hT1' : |∫ x, ⟪convG d (ε n) (G - f) x, h x⟫| ≤ (δ ^ 2 / δ + δ * A) / 2 :=
    hT1.trans (by
      have : (∫ t, ‖(G - f) t‖ ^ 2) / δ ≤ δ ^ 2 / δ := div_le_div_of_nonneg_right hDsq hδ.le
      linarith)
  have hkey : (δ ^ 2 / δ + δ * A) / 2 = η / 8 := by
    simp only [δ]; field_simp; ring
  have hkey2 : δ₂ * A1 ≤ η / 4 := by
    simp only [δ₂]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc |(∫ x, ⟪convG d (ε n) (G - f) x, h x⟫) + (∫ x, ⟪convG d (ε n) f x - f x, h x⟫) +
        ∫ x, ⟪(f - G) x, h x⟫|
      ≤ |∫ x, ⟪convG d (ε n) (G - f) x, h x⟫| + |∫ x, ⟪convG d (ε n) f x - f x, h x⟫| +
        |∫ x, ⟪(f - G) x, h x⟫| := abs_add_three _ _ _
    _ ≤ η / 8 + η / 4 + η / 8 := by linarith
    _ < η := by linarith

end RieszPoincare.Providers.SmoothCase.MBPairDist
