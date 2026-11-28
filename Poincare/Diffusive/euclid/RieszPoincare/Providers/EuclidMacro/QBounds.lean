import RieszPoincare.Providers.EuclidMacro.UpperBound
import RieszPoincare.Providers.AgreeEuclid.Potential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Uniform bounds for the limiting reference density `q = Z_V^{-1}e^{-V}`

Source: L1994–L2002 (`q ≤ Ce^{-c|x|²}`, `inf_{|x|≤R} q ≥ c_R`, uniformly over the class) and
the near/far splitting of `g*q` (L2877, L2880–L2881; `pr:euclidean-bulk#row-bound`).

For a continuous `V` with `λ|y|²/2 − K|y| ≤ V(y) ≤ G|y| + Λ|y|²/2` (the closed bounds that pass
to the locally uniform limit of the wells, see `Reduction.lean`):

* `e^{-V}` is integrable and `Z_V ≥ Z_lo > 0`;
* `q ≤ q_max`;
* `g*q` is a genuine integral at every point and `g*q ≤ S`,

with `Z_lo, q_max, S` depending only on `d, s, b, λ, Λ, K, G`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace RieszPoincare.EuclidMacro

variable {d : ℕ}

lemma integrable_exp_neg_mul_sq_norm {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : OneParticle d => Real.exp (-c * ‖y‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := OneParticle d) (b := (c : ℂ))
    (by simpa using hc) 0 0).norm
  refine h.congr (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

section LimitWell

variable {V : OneParticle d → ℝ} {lam Lam K G : ℝ}

/-- `Z_lo = e^{-(G+Λ/2)} |B₁|`. -/
noncomputable def zLow (d : ℕ) (Lam G : ℝ) : ℝ :=
  Real.exp (-(G + Lam / 2)) * (volume (ball (0 : OneParticle d) 1)).toReal

lemma zLow_pos (hd : 1 ≤ d) (Lam G : ℝ) : 0 < zLow d Lam G := by
  unfold zLow
  refine mul_pos (Real.exp_pos _) (ENNReal.toReal_pos ?_ measure_ball_lt_top.ne)
  have : Nontrivial (OneParticle d) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  exact (measure_ball_pos volume (0 : OneParticle d) one_pos).ne'

lemma exp_neg_le_gauss (hlam : 0 < lam) (hlow : ∀ y, lam / 2 * ‖y‖ ^ 2 - K * ‖y‖ ≤ V y)
    (y : OneParticle d) :
    Real.exp (-V y) ≤ Real.exp (K ^ 2 / lam) * Real.exp (-(lam / 4) * ‖y‖ ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := hlow y
  have : K * ‖y‖ ≤ lam / 4 * ‖y‖ ^ 2 + K ^ 2 / lam := by
    have e : lam / 4 * ‖y‖ ^ 2 + K ^ 2 / lam - K * ‖y‖ = (lam / 2 * ‖y‖ - K) ^ 2 / lam := by
      field_simp; ring
    have : 0 ≤ (lam / 2 * ‖y‖ - K) ^ 2 / lam := by positivity
    linarith
  linarith

lemma integrable_exp_neg (hVc : Continuous V) (hlam : 0 < lam)
    (hlow : ∀ y, lam / 2 * ‖y‖ ^ 2 - K * ‖y‖ ≤ V y) :
    Integrable (fun y => Real.exp (-V y)) := by
  refine ((integrable_exp_neg_mul_sq_norm (d := d) (by positivity : 0 < lam / 4)).const_mul
    (Real.exp (K ^ 2 / lam))).mono' (hVc.neg.rexp).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_neg_le_gauss hlam hlow y

lemma zLow_le (hVc : Continuous V) (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hG : 0 ≤ G) (hlow : ∀ y, lam / 2 * ‖y‖ ^ 2 - K * ‖y‖ ≤ V y)
    (hup : ∀ y, V y ≤ G * ‖y‖ + Lam / 2 * ‖y‖ ^ 2) :
    zLow d Lam G ≤ ∫ y, Real.exp (-V y) := by
  have hi := integrable_exp_neg hVc hlam hlow
  calc zLow d Lam G = ∫ _ in ball (0 : OneParticle d) 1, Real.exp (-(G + Lam / 2)) := by
        rw [setIntegral_const, smul_eq_mul, zLow, mul_comm, measureReal_def]
    _ ≤ ∫ y in ball (0 : OneParticle d) 1, Real.exp (-V y) := by
        refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hi.integrableOn
          measurableSet_ball fun y hy => ?_
        rw [Real.exp_le_exp, neg_le_neg_iff]
        have hy1 : ‖y‖ < 1 := by simpa using hy
        have h1 : G * ‖y‖ ≤ G := by nlinarith [norm_nonneg y]
        have h2 : Lam / 2 * ‖y‖ ^ 2 ≤ Lam / 2 := by
          have : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
          nlinarith
        linarith [hup y]
    _ ≤ ∫ y, Real.exp (-V y) :=
        setIntegral_le_integral hi (Eventually.of_forall fun y => (Real.exp_pos _).le)

/-- `q_max = e^{K²/(2λ)} / Z_lo`. -/
noncomputable def qMax (d : ℕ) (lam Lam K G : ℝ) : ℝ := Real.exp (K ^ 2 / (2 * lam)) / zLow d Lam G

lemma refDensity_le (hd : 1 ≤ d) (hVc : Continuous V) (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hG : 0 ≤ G) (hlow : ∀ y, lam / 2 * ‖y‖ ^ 2 - K * ‖y‖ ≤ V y)
    (hup : ∀ y, V y ≤ G * ‖y‖ + Lam / 2 * ‖y‖ ^ 2) (x : OneParticle d) :
    refDensity V x ≤ qMax d lam Lam K G := by
  have hZ := zLow_le hVc hlam hLam hG hlow hup
  have hZ0 := zLow_pos hd Lam G
  have hA : Real.exp (-V x) ≤ Real.exp (K ^ 2 / (2 * lam)) := by
    rw [Real.exp_le_exp]
    have h := hlow x
    have e : lam / 2 * ‖x‖ ^ 2 - K * ‖x‖ + K ^ 2 / (2 * lam)
        = (lam * ‖x‖ - K) ^ 2 / (2 * lam) := by field_simp; ring
    have : 0 ≤ (lam * ‖x‖ - K) ^ 2 / (2 * lam) := by positivity
    linarith
  unfold refDensity qMax
  rw [inv_mul_eq_div]
  calc Real.exp (-V x) / ∫ y, Real.exp (-V y) ≤ Real.exp (-V x) / zLow d Lam G :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hZ0 hZ
    _ ≤ _ := div_le_div_of_nonneg_right hA hZ0.le

lemma refDensity_nonneg (V : OneParticle d → ℝ) (x : OneParticle d) : 0 ≤ refDensity V x := by
  unfold refDensity
  refine mul_nonneg (inv_nonneg.2 (integral_nonneg fun y => (Real.exp_pos _).le))
    (Real.exp_pos _).le

lemma integrable_refDensity (hVc : Continuous V) (hlam : 0 < lam)
    (hlow : ∀ y, lam / 2 * ‖y‖ ^ 2 - K * ‖y‖ ≤ V y) : Integrable (refDensity V) :=
  (integrable_exp_neg hVc hlam hlow).const_mul _

lemma integral_refDensity (hd : 1 ≤ d) (hVc : Continuous V) (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hG : 0 ≤ G) (hlow : ∀ y, lam / 2 * ‖y‖ ^ 2 - K * ‖y‖ ≤ V y)
    (hup : ∀ y, V y ≤ G * ‖y‖ + Lam / 2 * ‖y‖ ^ 2) : ∫ x, refDensity V x = 1 := by
  have hZ := lt_of_lt_of_le (zLow_pos hd Lam G) (zLow_le hVc hlam hLam hG hlow hup)
  unfold refDensity
  rw [integral_const_mul, inv_mul_cancel₀ hZ.ne']

lemma measurable_refDensity (hVc : Continuous V) : Measurable (refDensity V) := by
  unfold refDensity
  exact measurable_const.mul (hVc.neg.rexp).measurable

/-- The near/far constant `b (M I_s + 1)`, `I_s = ∫_{B₁}|z|^{-s}`. -/
noncomputable def rieszBound (d : ℕ) (s b M : ℝ) : ℝ :=
  b * (M *
    (∫⁻ z, (ball (0 : OneParticle d) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-s))) z).toReal
    + 1)

/-- Near/far splitting for a bounded probability density `p ≤ M`: `g*p` is a genuine integral
and `g*p ≤ b(M I_s + 1)`. -/
lemma rieszConv_le_of_bdd (hd : 1 ≤ d) {s b M : ℝ} (hs : 0 ≤ s) (hsd : s < d) (hb : 0 ≤ b)
    {p : OneParticle d → ℝ} (hpm : Measurable p) (hp0 : ∀ y, 0 ≤ p y) (hpM : ∀ y, p y ≤ M)
    (hpi : Integrable p) (hp1 : ∫ y, p y = 1) (x : OneParticle d) :
    Integrable (fun y => rieszG s b (x - y) * p y) ∧ rieszConv s b p x ≤ rieszBound d s b M := by
  have hM0 : 0 ≤ M := (hp0 0).trans (hpM 0)
  set ind : OneParticle d → ℝ≥0∞ :=
    (ball (0 : OneParticle d) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-s))) with hind
  have hIfin := RieszPoincare.Providers.AgreeEuclid.lintegral_indicator_ball_rpow_lt_top hd hsd
  have key : ∀ y, ENNReal.ofReal (rieszG s b (x - y) * p y) ≤
      ENNReal.ofReal (b * M) * ind (y - x) + ENNReal.ofReal b * ENNReal.ofReal (p y) := by
    intro y
    have hr : 0 ≤ ‖x - y‖ ^ (-s) := Real.rpow_nonneg (norm_nonneg _) _
    unfold rieszG
    by_cases hy : ‖y - x‖ < 1
    · have hmem : y - x ∈ ball (0 : OneParticle d) 1 := by simpa using hy
      rw [hind, Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity)]
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      rw [norm_sub_rev y x]
      calc b * ‖x - y‖ ^ (-s) * p y ≤ b * ‖x - y‖ ^ (-s) * M := by gcongr; exact hpM y
        _ = b * M * ‖x - y‖ ^ (-s) := by ring
    · have hnot : y - x ∉ ball (0 : OneParticle d) 1 := by simpa using hy
      rw [hind, Set.indicator_of_notMem hnot, mul_zero, zero_add, ← ENNReal.ofReal_mul hb]
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 ≤ ‖x - y‖ := by rw [norm_sub_rev]; linarith
      have h2 : ‖x - y‖ ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
      calc b * ‖x - y‖ ^ (-s) * p y ≤ b * 1 * p y := by gcongr; exact hp0 y
        _ = b * p y := by ring
  have hindm : Measurable ind :=
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)).indicator
      measurableSet_ball
  have hplint : ∫⁻ y, ENNReal.ofReal (p y) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hpi (Eventually.of_forall hp0), hp1,
      ENNReal.ofReal_one]
  have hbound : ∫⁻ y, ENNReal.ofReal (rieszG s b (x - y) * p y)
      ≤ ENNReal.ofReal (rieszBound d s b M) := by
    have hgx : Measurable fun y => ind (y - x) := hindm.comp (measurable_id.sub_const x)
    refine (lintegral_mono key).trans ?_
    rw [lintegral_add_left (hgx.const_mul _), lintegral_const_mul _ hgx,
      lintegral_sub_right_eq_self ind x, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      hplint, mul_one]
    unfold rieszBound
    rw [← ENNReal.ofReal_toReal hIfin.ne, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) hb]
    apply ENNReal.ofReal_le_ofReal
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact le_of_eq (by ring)
  have hmeas : AEStronglyMeasurable (fun y => rieszG s b (x - y) * p y) volume :=
    (((measurable_rieszG s b).comp (measurable_const.sub measurable_id)).mul
      hpm).aestronglyMeasurable
  have hnn : ∀ y, 0 ≤ rieszG s b (x - y) * p y := fun y =>
    mul_nonneg (rieszG_nonneg hb _) (hp0 y)
  have hint : Integrable (fun y => rieszG s b (x - y) * p y) := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
    exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hS0 : 0 ≤ rieszBound d s b M := by unfold rieszBound; positivity
  have := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)
  rw [← this] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff hS0).1 hbound

/-- `S = b (q_max I_s + 1)`. -/
noncomputable def convBound (d : ℕ) (s b lam Lam K G : ℝ) : ℝ :=
  rieszBound d s b (qMax d lam Lam K G)

/-- Near/far splitting for `q`: `g*q` is a genuine integral and `g*q ≤ S`. -/
lemma rieszConv_refDensity_le (hd : 1 ≤ d) {s b : ℝ} (hs : 0 ≤ s) (hsd : s < d) (hb : 0 ≤ b)
    (hVc : Continuous V) (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hG : 0 ≤ G) (hlow : ∀ y, lam / 2 * ‖y‖ ^ 2 - K * ‖y‖ ≤ V y)
    (hup : ∀ y, V y ≤ G * ‖y‖ + Lam / 2 * ‖y‖ ^ 2) (x : OneParticle d) :
    Integrable (fun y => rieszG s b (x - y) * refDensity V y) ∧
      rieszConv s b (refDensity V) x ≤ convBound d s b lam Lam K G :=
  rieszConv_le_of_bdd hd hs hsd hb (measurable_refDensity hVc) (refDensity_nonneg V)
    (refDensity_le hd hVc hlam hLam hG hlow hup) (integrable_refDensity hVc hlam hlow)
    (integral_refDensity hd hVc hlam hLam hG hlow hup) x

end LimitWell

end RieszPoincare.EuclidMacro
