import RieszPoincare.Providers.LD2A.Steps

set_option autoImplicit false

/-!
# LD-2a, E1, E2, E5a, E5b: the Gaussian mollifier `γ_ε`

* `gaussLaw : GaussLawStep` — `γ_ε` is a probability measure with `|γ̂_ε(ζ)|² = e^{-ε|ζ|²}`
  (Mathlib's `GaussianFourier.integral_cexp_neg_mul_sq_norm_add`, used at `ζ` and at `0`);
* `gaussTail : GaussTailStep` — `γ_ε{|u| ≥ r} ≤ 2^{d/2} e^{-r²/(4ε)} ≤ 2^{d/2}·4ε/r²`;
* `gaussPairUnif : GaussPairUnifStep` — bounded density, split at the unit ball;
* `gaussPairScaleFree : GaussPairScaleFreeStep` — split at `|w| < |z|/2`: near field via
  `γ_ε(z − w) ≤ c₁|z|^{-d}` (`y^{d/2}e^{-y} ≤ 1 + d!`) and the scaling
  `∫_{B(0,r)}|w|^{-a} = r^{d−a}∫_{B(0,1)}|w|^{-a}`; far field `|w|^{-a} ≤ 2^a|z|^{-a}`; applied
  twice (in `V`, then in `U`, by symmetry of `γ_ε`), giving the constant `C²`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RieszPoincare.Providers.LD2A

variable {d : ℕ}

/-- `b = (2ε)⁻¹`, `Z_b = ∫ e^{-b|v|²} dv`. -/
lemma integral_gaussK {b : ℝ} (hb : 0 < b) :
    ∫ v : OneParticle d, Real.exp (-b * ‖v‖ ^ 2) = (Real.pi / b) ^ ((d : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]

lemma integral_gaussK_pos {b : ℝ} (hb : 0 < b) :
    0 < ∫ v : OneParticle d, Real.exp (-b * ‖v‖ ^ 2) := by
  rw [integral_gaussK hb]; exact Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _

lemma integrable_gaussK {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : OneParticle d => Real.exp (-b * ‖v‖ ^ 2)) :=
  RieszPoincare.EuclidKernelPSD.integrable_gauss hb

lemma gaussPdf_nonneg (ε : ℝ) (u : OneParticle d) : 0 ≤ gaussPdf ε u := by
  unfold gaussPdf
  refine div_nonneg (Real.exp_pos _).le (integral_nonneg fun v => (Real.exp_pos _).le)

lemma continuous_gaussPdf (ε : ℝ) : Continuous (gaussPdf (d := d) ε) := by
  unfold gaussPdf; fun_prop

lemma measurable_gaussPdf (ε : ℝ) : Measurable (gaussPdf (d := d) ε) :=
  (continuous_gaussPdf ε).measurable

lemma integrable_gaussPdf {ε : ℝ} (hε : 0 < ε) : Integrable (gaussPdf (d := d) ε) := by
  unfold gaussPdf
  exact (integrable_gaussK (d := d) (inv_pos.2 (by linarith : 0 < 2 * ε))).div_const _

lemma integral_gaussPdf {ε : ℝ} (hε : 0 < ε) : ∫ u, gaussPdf (d := d) ε u = 1 := by
  unfold gaussPdf
  rw [integral_div]
  exact div_self (integral_gaussK_pos (d := d) (inv_pos.2 (by linarith : 0 < 2 * ε))).ne'

lemma lintegral_gaussPdf {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ u, ENNReal.ofReal (gaussPdf (d := d) ε u) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussPdf hε)
    (Eventually.of_forall (gaussPdf_nonneg ε)), integral_gaussPdf hε, ENNReal.ofReal_one]

/-- Translates of the density also have total mass one. -/
lemma lintegral_gaussPdf_sub {ε : ℝ} (hε : 0 < ε) (z : OneParticle d) :
    ∫⁻ w, ENNReal.ofReal (gaussPdf (d := d) ε (z - w)) = 1 := by
  rw [lintegral_sub_left_eq_self (fun u => ENNReal.ofReal (gaussPdf (d := d) ε u)) z]
  exact lintegral_gaussPdf hε

lemma isProbabilityMeasure_gaussMeas {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (gaussMeas (d := d) ε) := by
  constructor
  rw [gaussMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_gaussPdf hε

lemma lintegral_gaussMeas (ε : ℝ) (f : OneParticle d → ℝ≥0∞) :
    ∫⁻ u, f u ∂(gaussMeas (d := d) ε) = ∫⁻ u, ENNReal.ofReal (gaussPdf ε u) * f u := by
  rw [gaussMeas, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (measurable_gaussPdf ε).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

/-- `γ̂_ε(ζ) = e^{-(ε/2)|ζ|²}`. -/
lemma charFun_gaussMeas {ε : ℝ} (hε : 0 < ε) (ζ : OneParticle d) :
    charFun (gaussMeas (d := d) ε) ζ = Complex.exp (((-(ε / 2) * ‖ζ‖ ^ 2 : ℝ)) : ℂ) := by
  set b : ℝ := (2 * ε)⁻¹ with hbdef
  have hb : 0 < b := inv_pos.2 (by linarith)
  have hbc : 0 < (b : ℂ).re := by simpa using hb
  set Z : ℝ := ∫ v : OneParticle d, Real.exp (-b * ‖v‖ ^ 2) with hZ
  have hZ0 : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (integral_gaussK_pos hb).ne'
  rw [charFun_apply]
  have hw : gaussMeas (d := d) ε =
      volume.withDensity fun u => (((gaussPdf ε u).toNNReal : NNReal) : ℝ≥0∞) := rfl
  rw [hw, integral_withDensity_eq_integral_smul (measurable_gaussPdf ε).real_toNNReal]
  have hpt : ∀ u : OneParticle d, (gaussPdf ε u).toNNReal • Complex.exp (⟪u, ζ⟫ * Complex.I) =
      (Z : ℂ)⁻¹ * Complex.exp (-(b : ℂ) * (‖u‖ : ℂ) ^ 2 + Complex.I * (⟪ζ, u⟫ : ℂ)) := by
    intro u
    rw [NNReal.smul_def, Real.coe_toNNReal _ (gaussPdf_nonneg ε u), Complex.real_smul]
    unfold gaussPdf
    rw [← hbdef, ← hZ, real_inner_comm]
    push_cast [Complex.ofReal_exp]
    rw [div_eq_mul_inv, mul_comm _ (Z : ℂ)⁻¹, mul_assoc, ← Complex.exp_add]
    ring_nf
  simp_rw [hpt]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add hbc Complex.I ζ]
  have h0 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hbc Complex.I (0 : OneParticle d)
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Complex.exp_zero,
    mul_one] at h0
  have hZc : ∫ v : OneParticle d, Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) = (Z : ℂ) := by
    rw [hZ, ← integral_complex_ofReal]
    congr 1; funext v; push_cast [Complex.ofReal_exp]; ring_nf
  rw [← h0, hZc, ← mul_assoc, inv_mul_cancel₀ hZ0, one_mul]
  congr 1
  rw [hbdef]
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

lemma norm_charFun_gaussMeas_sq {ε : ℝ} (hε : 0 < ε) (ζ : OneParticle d) :
    ‖charFun (gaussMeas (d := d) ε) ζ‖ ^ 2 = Real.exp (-ε * ‖ζ‖ ^ 2) := by
  rw [charFun_gaussMeas hε, Complex.norm_exp_ofReal, sq, ← Real.exp_add]
  congr 1; ring

/-- **E1.** -/
theorem gaussLaw : GaussLawStep := fun _ _ hε =>
  ⟨isProbabilityMeasure_gaussMeas hε, norm_charFun_gaussMeas_sq hε⟩

/-! ### E5b: Gaussian tail -/

lemma gaussMeas_tail {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) :
    gaussMeas (d := d) ε {u | r ≤ ‖u‖} ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp (-(r ^ 2 / (4 * ε)))) := by
  set b : ℝ := (2 * ε)⁻¹ with hbdef
  have hb : 0 < b := inv_pos.2 (by linarith)
  have hb2 : 0 < b / 2 := half_pos hb
  set Z : ℝ := ∫ v : OneParticle d, Real.exp (-b * ‖v‖ ^ 2) with hZ
  have hZpos : 0 < Z := integral_gaussK_pos hb
  have hT : MeasurableSet {u : OneParticle d | r ≤ ‖u‖} :=
    measurableSet_le measurable_const measurable_norm
  set c : ℝ := Real.exp (-(b / 2) * r ^ 2) with hc
  set g : OneParticle d → ℝ := fun u => c * (Real.exp (-(b / 2) * ‖u‖ ^ 2) / Z) with hg
  have hgi : Integrable g := ((integrable_gaussK (d := d) hb2).div_const Z).const_mul c
  have hg0 : ∀ u, 0 ≤ g u := fun u => by
    simp only [hg]; exact mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le hZpos.le)
  rw [gaussMeas, withDensity_apply _ hT]
  calc ∫⁻ u in {u : OneParticle d | r ≤ ‖u‖}, ENNReal.ofReal (gaussPdf ε u)
      ≤ ∫⁻ u in {u : OneParticle d | r ≤ ‖u‖}, ENNReal.ofReal (g u) := by
        refine setLIntegral_mono (by simp only [hg]; fun_prop) fun u hu => ?_
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [Set.mem_ofPred_eq] at hu
        unfold gaussPdf
        rw [← hbdef, ← hZ]
        show Real.exp (-b * ‖u‖ ^ 2) / Z ≤ c * (Real.exp (-(b / 2) * ‖u‖ ^ 2) / Z)
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hZpos.le
        rw [hc, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have : r ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ hr hu 2
        nlinarith
    _ ≤ ∫⁻ u, ENNReal.ofReal (g u) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ u, g u) :=
        (ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)).symm
    _ = _ := by
        congr 1
        rw [hg, integral_const_mul, integral_div, integral_gaussK hb2, hZ, integral_gaussK hb]
        have e1 : Real.pi / (b / 2) = 2 * (Real.pi / b) := by field_simp
        rw [e1, Real.mul_rpow (by norm_num) (div_pos Real.pi_pos hb).le,
          mul_div_assoc, div_self (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne', mul_one,
          mul_comm, hc]
        congr 2
        rw [hbdef]; field_simp; ring

/-- **E5b.** -/
theorem gaussTail : GaussTailStep := by
  intro d r θ hr hθ
  set K : ℝ := 2 ^ ((d : ℝ) / 2) with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨θ * r ^ 2 / (4 * K), by positivity, fun ε hε hεle => ?_⟩
  refine (gaussMeas_tail hε hr.le).trans (ENNReal.ofReal_le_ofReal ?_)
  set y : ℝ := r ^ 2 / (4 * ε) with hy
  have hy0 : 0 < y := by positivity
  have hexp : Real.exp (-y) ≤ y⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hy0 (by linarith [Real.add_one_le_exp y])
  have hyinv : y⁻¹ = 4 * ε / r ^ 2 := by rw [hy, inv_div]
  calc K * Real.exp (-y) ≤ K * (4 * ε / r ^ 2) := by
        rw [← hyinv]; exact mul_le_mul_of_nonneg_left hexp hK0.le
    _ ≤ K * (4 * (θ * r ^ 2 / (4 * K)) / r ^ 2) := by gcongr
    _ = θ := by field_simp

/-! ### E2 / E5a: negative moments of `γ_ε`-translates -/

section Moments

open RieszPoincare.EuclidFourier

lemma enorm_rpow_eq_ofReal {a : ℝ} {w : OneParticle d} (hw : w ≠ 0) :
    ‖w‖ₑ ^ (-a) = ENNReal.ofReal (‖w‖ ^ (-a)) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hw)]

lemma lintegral_ball_enorm_rpow_lt_top {a : ℝ} (hd : 1 ≤ d) (had : a < d) (r : ℝ) :
    ∫⁻ w in Metric.ball (0 : OneParticle d) r, ‖w‖ₑ ^ (-a) < ⊤ := by
  have h := lintegral_ball_rpow_lt_top (d := d) (s := (d : ℝ) - a) (by linarith) hd r
  have e : ((d : ℝ) - a) - d = -a := by ring
  rw [e] at h
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) h
  filter_upwards [ae_restrict_of_ae (ae_ne_point hd 0)] with w hw
  exact enorm_rpow_eq_ofReal hw

/-- Scaling: `∫_{B(0,r)} |w|^{-a} = r^{d−a} ∫_{B(0,1)} |w|^{-a}`. -/
lemma lintegral_ball_enorm_rpow_scale (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ w in Metric.ball (0 : OneParticle d) r, ‖w‖ₑ ^ (-a) =
      ENNReal.ofReal (r ^ ((d : ℝ) - a)) *
        ∫⁻ w in Metric.ball (0 : OneParticle d) 1, ‖w‖ₑ ^ (-a) := by
  set F : OneParticle d → ℝ≥0∞ := (Metric.ball 0 r).indicator fun w => ‖w‖ₑ ^ (-a) with hFdef
  have hF : Measurable F := (measurable_enorm.pow_const _).indicator measurableSet_ball
  have hmap := Measure.map_addHaar_smul (volume : Measure (OneParticle d)) hr.ne'
  rw [finrank_euclideanSpace_fin] at hmap
  have h1 : ∫⁻ u, F (r • u) = ENNReal.ofReal |(r ^ d)⁻¹| * ∫⁻ w, F w := by
    rw [← lintegral_map hF (measurable_const_smul r), hmap, lintegral_smul_measure, smul_eq_mul]
  have h2 : ∀ u : OneParticle d, F (r • u) = ENNReal.ofReal (r ^ (-a)) *
      (Metric.ball (0 : OneParticle d) 1).indicator (fun w => ‖w‖ₑ ^ (-a)) u := by
    intro u
    have hiff : r • u ∈ Metric.ball (0 : OneParticle d) r ↔
        u ∈ Metric.ball (0 : OneParticle d) 1 := by
      simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
      constructor
      · intro h; nlinarith [norm_nonneg u]
      · intro h; nlinarith [norm_nonneg u]
    by_cases hu : u ∈ Metric.ball (0 : OneParticle d) 1
    · rw [hFdef, Set.indicator_of_mem (hiff.2 hu), Set.indicator_of_mem hu, enorm_smul,
        Real.enorm_eq_ofReal hr.le, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
          enorm_ne_top, ENNReal.ofReal_rpow_of_pos hr]
    · rw [hFdef, Set.indicator_of_notMem (fun h => hu (hiff.1 h)), Set.indicator_of_notMem hu,
        mul_zero]
  simp_rw [h2] at h1
  rw [lintegral_const_mul _ ((measurable_enorm.pow_const _).indicator measurableSet_ball),
    lintegral_indicator measurableSet_ball] at h1
  rw [← lintegral_indicator measurableSet_ball]
  have hrd : 0 < r ^ d := pow_pos hr d
  have hone : ENNReal.ofReal (r ^ d) * ENNReal.ofReal |(r ^ d)⁻¹| = 1 := by
    rw [abs_of_pos (inv_pos.2 hrd), ← ENNReal.ofReal_mul hrd.le, mul_inv_cancel₀ hrd.ne',
      ENNReal.ofReal_one]
  calc ∫⁻ w, F w = ENNReal.ofReal (r ^ d) * (ENNReal.ofReal |(r ^ d)⁻¹| * ∫⁻ w, F w) := by
        rw [← mul_assoc, hone, one_mul]
    _ = ENNReal.ofReal (r ^ d) * (ENNReal.ofReal (r ^ (-a)) *
          ∫⁻ w in Metric.ball (0 : OneParticle d) 1, ‖w‖ₑ ^ (-a)) := by rw [h1]
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hrd.le, ← Real.rpow_natCast,
          ← Real.rpow_add hr, ← sub_eq_add_neg]

lemma gaussPdf_le_inv {ε : ℝ} (hε : 0 < ε) (u : OneParticle d) :
    gaussPdf ε u ≤ (∫ v : OneParticle d, Real.exp (-(2 * ε)⁻¹ * ‖v‖ ^ 2))⁻¹ := by
  have hZ := integral_gaussK_pos (d := d) (inv_pos.2 (by linarith : 0 < 2 * ε))
  unfold gaussPdf
  rw [div_eq_mul_inv]
  refine mul_le_of_le_one_left (inv_pos.2 hZ).le (Real.exp_le_one_iff.2 ?_)
  have : 0 ≤ (2 * ε)⁻¹ := (inv_pos.2 (by linarith)).le
  nlinarith [sq_nonneg ‖u‖]

lemma gaussPdf_neg (ε : ℝ) (u : OneParticle d) : gaussPdf ε (-u) = gaussPdf ε u := by
  simp [gaussPdf]

/-- `E f(z − V) = ∫ f(w) γ_ε(z − w) dw`. -/
lemma lintegral_gaussMeas_sub (ε : ℝ) (f : OneParticle d → ℝ≥0∞) (z : OneParticle d) :
    ∫⁻ v, f (z - v) ∂(gaussMeas (d := d) ε) =
      ∫⁻ w, f w * ENNReal.ofReal (gaussPdf ε (z - w)) := by
  rw [lintegral_gaussMeas, ← lintegral_sub_left_eq_self
    (fun w => f w * ENNReal.ofReal (gaussPdf ε (z - w))) z]
  congr 1; funext v; rw [sub_sub_cancel, mul_comm]

/-- `E f(z + U) = E f(z − U)` (symmetry of `γ_ε`). -/
lemma lintegral_gaussMeas_add (ε : ℝ) (f : OneParticle d → ℝ≥0∞) (z : OneParticle d) :
    ∫⁻ u, f (z + u) ∂(gaussMeas (d := d) ε) = ∫⁻ v, f (z - v) ∂(gaussMeas (d := d) ε) := by
  rw [lintegral_gaussMeas, lintegral_gaussMeas, ← lintegral_neg_eq_self]
  congr 1; funext v; rw [gaussPdf_neg, sub_eq_add_neg]

/-- `y^{d/2} e^{-y} ≤ 1 + d!`. -/
lemma rpow_half_mul_exp_neg_le (d : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ ((d : ℝ) / 2) * Real.exp (-y) ≤ 1 + (d.factorial : ℝ) := by
  have hq0 : 0 ≤ (d : ℝ) / 2 := by positivity
  have hf : (0 : ℝ) ≤ d.factorial := by positivity
  by_cases h1 : y ≤ 1
  · have : y ^ ((d : ℝ) / 2) ≤ 1 := Real.rpow_le_one hy h1 hq0
    have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [Real.rpow_nonneg hy ((d : ℝ) / 2), Real.exp_pos (-y)]
  · push Not at h1
    have hqd : (d : ℝ) / 2 ≤ d := by have : (0 : ℝ) ≤ d := by positivity
                                     linarith
    have h2 : y ^ ((d : ℝ) / 2) ≤ y ^ d := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h1.le hqd
    have h3 : y ^ d ≤ d.factorial * Real.exp y := by
      have := Real.pow_div_factorial_le_exp y hy d
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have h4 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    calc y ^ ((d : ℝ) / 2) * Real.exp (-y) ≤ (d.factorial * Real.exp y) * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right (h2.trans h3) (Real.exp_pos _).le
      _ = d.factorial := by rw [mul_assoc, h4, mul_one]
      _ ≤ _ := by linarith

/-- Near-field density bound: `γ_ε(z − w) ≤ c₁ |z|^{-d}` when `|w| < |z|/2`, `c₁` independent of
`ε`. -/
lemma gaussPdf_near_le {ε : ℝ} (hε : 0 < ε) {z w : OneParticle d} (hz : z ≠ 0)
    (hw : ‖w‖ < ‖z‖ / 2) :
    gaussPdf ε (z - w) ≤ (4 / Real.pi) ^ ((d : ℝ) / 2) * (1 + (d.factorial : ℝ)) *
      ‖z‖ ^ (-(d : ℝ)) := by
  set b : ℝ := (2 * ε)⁻¹ with hbdef
  have hb : 0 < b := inv_pos.2 (by linarith)
  set n := ‖z‖ with hn
  have hn0 : 0 < n := norm_pos_iff.2 hz
  set q : ℝ := (d : ℝ) / 2 with hq
  set y : ℝ := b * n ^ 2 / 4 with hy
  have hy0 : 0 ≤ y := by positivity
  have hzw : n / 2 ≤ ‖z - w‖ := by
    have := norm_sub_norm_le z w; linarith
  have hexp : Real.exp (-b * ‖z - w‖ ^ 2) ≤ Real.exp (-y) := by
    refine Real.exp_le_exp.2 ?_
    have : (n / 2) ^ 2 ≤ ‖z - w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hzw 2
    rw [hy]; nlinarith
  have hZ : ∫ v : OneParticle d, Real.exp (-(2 * ε)⁻¹ * ‖v‖ ^ 2) = (Real.pi / b) ^ q :=
    integral_gaussK hb
  have hpb : 0 < Real.pi / b := div_pos Real.pi_pos hb
  unfold gaussPdf
  rw [hZ, div_eq_mul_inv]
  have hinv : ((Real.pi / b) ^ q)⁻¹ = (4 / Real.pi) ^ q * y ^ q * (n ^ (d : ℝ))⁻¹ := by
    have e1 : (Real.pi / b)⁻¹ = 4 / Real.pi * y * (n ^ 2)⁻¹ := by
      rw [hy]; field_simp
    have e2 : (n ^ 2) ^ q = n ^ (d : ℝ) := by
      rw [← Real.rpow_natCast n 2, ← Real.rpow_mul hn0.le]; congr 1; rw [hq]; push_cast; ring
    rw [← Real.inv_rpow hpb.le, e1, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hy0, Real.inv_rpow (by positivity), e2]
  rw [hinv, ← hbdef]
  have hk := rpow_half_mul_exp_neg_le d hy0
  rw [Real.rpow_neg hn0.le]
  have hnd : 0 < (n ^ (d : ℝ))⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos hn0 _)
  have h4 : 0 < (4 / Real.pi) ^ q := Real.rpow_pos_of_pos (by positivity) _
  calc Real.exp (-b * ‖z - w‖ ^ 2) * ((4 / Real.pi) ^ q * y ^ q * (n ^ (d : ℝ))⁻¹)
      ≤ Real.exp (-y) * ((4 / Real.pi) ^ q * y ^ q * (n ^ (d : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (4 / Real.pi) ^ q * (y ^ q * Real.exp (-y)) * (n ^ (d : ℝ))⁻¹ := by ring
    _ ≤ (4 / Real.pi) ^ q * (1 + (d.factorial : ℝ)) * (n ^ (d : ℝ))⁻¹ := by gcongr

/-- **Uniform bound** (fixed `ε`): `∫ |w|^{-a} γ_ε(z − w) dw ≤ M` for all `z`. -/
lemma lintegral_rpow_gauss_unif {a ε : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (had : a < d)
    (hε : 0 < ε) : ∃ M : ℝ, ∀ z : OneParticle d,
      ∫⁻ w, ‖w‖ₑ ^ (-a) * ENNReal.ofReal (gaussPdf ε (z - w)) ≤ ENNReal.ofReal M := by
  set m : ℝ := (∫ v : OneParticle d, Real.exp (-(2 * ε)⁻¹ * ‖v‖ ^ 2))⁻¹ with hm
  set I₁ := ∫⁻ w in Metric.ball (0 : OneParticle d) 1, ‖w‖ₑ ^ (-a) with hI
  have hI₁ : I₁ ≠ ⊤ := (lintegral_ball_enorm_rpow_lt_top hd had 1).ne
  have hm0 : 0 ≤ m := (inv_pos.2 (integral_gaussK_pos (d := d)
    (inv_pos.2 (by linarith : 0 < 2 * ε)))).le
  refine ⟨I₁.toReal * m + 1, fun z => ?_⟩
  have hpt : ∀ w : OneParticle d, ‖w‖ₑ ^ (-a) * ENNReal.ofReal (gaussPdf ε (z - w)) ≤
      (Metric.ball (0 : OneParticle d) 1).indicator (fun w => ‖w‖ₑ ^ (-a)) w *
        ENNReal.ofReal m + ENNReal.ofReal (gaussPdf ε (z - w)) := by
    intro w
    by_cases hw : w ∈ Metric.ball (0 : OneParticle d) 1
    · rw [Set.indicator_of_mem hw]
      exact le_add_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal (gaussPdf_le_inv hε _)) _)
    · rw [Set.indicator_of_notMem hw, zero_mul, zero_add]
      have h1 : 1 ≤ ‖w‖ₑ := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by simpa [mem_ball_zero_iff] using hw)
      calc ‖w‖ₑ ^ (-a) * ENNReal.ofReal (gaussPdf ε (z - w))
          ≤ 1 * ENNReal.ofReal (gaussPdf ε (z - w)) :=
            mul_le_mul_left (ENNReal.rpow_le_one_of_one_le_of_neg h1 (by linarith)) _
        _ = _ := one_mul _
  calc ∫⁻ w, ‖w‖ₑ ^ (-a) * ENNReal.ofReal (gaussPdf ε (z - w))
      ≤ ∫⁻ w, ((Metric.ball (0 : OneParticle d) 1).indicator (fun w => ‖w‖ₑ ^ (-a)) w *
          ENNReal.ofReal m + ENNReal.ofReal (gaussPdf ε (z - w))) := lintegral_mono hpt
    _ = I₁ * ENNReal.ofReal m + 1 := by
        rw [lintegral_add_left (((measurable_enorm.pow_const _).indicator
          measurableSet_ball).mul_const _), lintegral_mul_const _ ((measurable_enorm.pow_const _).indicator
          measurableSet_ball), lintegral_indicator measurableSet_ball, lintegral_gaussPdf_sub hε]
    _ = _ := by
        rw [← ENNReal.ofReal_toReal hI₁, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

/-- **Scale-free bound**: `∫ |w|^{-a} γ_ε(z − w) dw ≤ C |z|^{-a}`, `C` independent of `ε`, `z`. -/
lemma lintegral_rpow_gauss_scale {a : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (had : a < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ z : OneParticle d,
      ∫⁻ w, ‖w‖ₑ ^ (-a) * ENNReal.ofReal (gaussPdf ε (z - w)) ≤
        ENNReal.ofReal C * ‖z‖ₑ ^ (-a) := by
  set I₁ := ∫⁻ w in Metric.ball (0 : OneParticle d) 1, ‖w‖ₑ ^ (-a) with hI
  have hI₁ : I₁ ≠ ⊤ := (lintegral_ball_enorm_rpow_lt_top hd had 1).ne
  set I := I₁.toReal with hIdef
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  set c₁ : ℝ := (4 / Real.pi) ^ ((d : ℝ) / 2) * (1 + (d.factorial : ℝ)) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have h2da : 0 < (2 : ℝ) ^ ((d : ℝ) - a) := Real.rpow_pos_of_pos (by norm_num) _
  have h2a : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨c₁ * I / 2 ^ ((d : ℝ) - a) + 2 ^ a, by positivity, fun ε hε z => ?_⟩
  by_cases hz : z = 0
  · subst hz
    rw [enorm_zero, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top
      (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  set n := ‖z‖ with hn
  have hn0 : 0 < n := norm_pos_iff.2 hz
  set r := n / 2 with hr
  have hr0 : 0 < r := by positivity
  have hpt : ∀ w : OneParticle d, ‖w‖ₑ ^ (-a) * ENNReal.ofReal (gaussPdf ε (z - w)) ≤
      (Metric.ball (0 : OneParticle d) r).indicator (fun w => ‖w‖ₑ ^ (-a)) w *
        ENNReal.ofReal (c₁ * n ^ (-(d : ℝ))) +
      ENNReal.ofReal (r ^ (-a)) * ENNReal.ofReal (gaussPdf ε (z - w)) := by
    intro w
    by_cases hw : w ∈ Metric.ball (0 : OneParticle d) r
    · rw [Set.indicator_of_mem hw]
      refine le_add_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
      rw [mem_ball_zero_iff] at hw
      exact gaussPdf_near_le hε hz hw
    · rw [Set.indicator_of_notMem hw, zero_mul, zero_add]
      rw [mem_ball_zero_iff, not_lt] at hw
      have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
      refine mul_le_mul_left ?_ _
      rw [enorm_rpow_eq_ofReal hw0]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr0 hw (by linarith))
  have hmeas : Measurable ((Metric.ball (0 : OneParticle d) r).indicator
      (fun w => ‖w‖ₑ ^ (-a))) := (measurable_enorm.pow_const _).indicator measurableSet_ball
  calc ∫⁻ w, ‖w‖ₑ ^ (-a) * ENNReal.ofReal (gaussPdf ε (z - w))
      ≤ ∫⁻ w, ((Metric.ball (0 : OneParticle d) r).indicator (fun w => ‖w‖ₑ ^ (-a)) w *
          ENNReal.ofReal (c₁ * n ^ (-(d : ℝ))) +
          ENNReal.ofReal (r ^ (-a)) * ENNReal.ofReal (gaussPdf ε (z - w))) := lintegral_mono hpt
    _ = ENNReal.ofReal (r ^ ((d : ℝ) - a)) * I₁ * ENNReal.ofReal (c₁ * n ^ (-(d : ℝ))) +
          ENNReal.ofReal (r ^ (-a)) * 1 := by
        rw [lintegral_add_left (hmeas.mul_const _), lintegral_mul_const _ hmeas,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_indicator measurableSet_ball, lintegral_gaussPdf_sub hε,
          lintegral_ball_enorm_rpow_scale a hr0]
    _ = ENNReal.ofReal (r ^ ((d : ℝ) - a) * I * (c₁ * n ^ (-(d : ℝ))) + r ^ (-a)) := by
        rw [← ENNReal.ofReal_toReal hI₁, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), mul_one,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = ENNReal.ofReal (c₁ * I / 2 ^ ((d : ℝ) - a) + 2 ^ a) * ‖z‖ₑ ^ (-a) := by
        rw [enorm_rpow_eq_ofReal hz, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hPQ : n ^ ((d : ℝ) - a) * n ^ (-(d : ℝ)) = n ^ (-a) := by
          rw [← Real.rpow_add hn0]; congr 1; ring
        have e1 : r ^ ((d : ℝ) - a) = n ^ ((d : ℝ) - a) / 2 ^ ((d : ℝ) - a) := by
          rw [hr, Real.div_rpow hn0.le (by norm_num)]
        have e2 : r ^ (-a) = n ^ (-a) * 2 ^ a := by
          rw [hr, Real.div_rpow hn0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
            div_inv_eq_mul]
        rw [e1, e2, ← hn]
        field_simp
        linear_combination (c₁ * I) * hPQ

/-- Pair moments reduce to the single-variable integrals. -/
lemma lintegral_pair_le {a ε : ℝ} (hε : 0 < ε) (z : OneParticle d) (B : OneParticle d → ℝ≥0∞)
    (hB : ∀ y : OneParticle d,
      ∫⁻ w, ‖w‖ₑ ^ (-a) * ENNReal.ofReal (gaussPdf ε (y - w)) ≤ B y) :
    ∫⁻ p, ‖z + p.1 - p.2‖ₑ ^ (-a) ∂((gaussMeas (d := d) ε).prod (gaussMeas ε)) ≤
      ∫⁻ u, B (z + u) ∂(gaussMeas (d := d) ε) := by
  have := isProbabilityMeasure_gaussMeas (d := d) hε
  rw [lintegral_prod _ (by fun_prop)]
  refine lintegral_mono fun u => ?_
  have := lintegral_gaussMeas_sub ε (fun w => ‖w‖ₑ ^ (-a)) (z + u)
  rw [this]
  exact hB (z + u)

/-- **E2.** -/
theorem gaussPairUnif : GaussPairUnifStep := by
  intro d a hd ha had ε hε
  have := isProbabilityMeasure_gaussMeas (d := d) hε
  obtain ⟨M, hM⟩ := lintegral_rpow_gauss_unif hd ha had hε
  refine ⟨M, fun z => (lintegral_pair_le hε z _ hM).trans (le_of_eq ?_)⟩
  rw [lintegral_const, measure_univ, mul_one]

/-- **E5a.** -/
theorem gaussPairScaleFree : GaussPairScaleFreeStep := by
  intro d a hd ha had
  obtain ⟨C, hC, hS⟩ := lintegral_rpow_gauss_scale hd ha had
  refine ⟨C * C, by positivity, fun ε hε z => ?_⟩
  refine (lintegral_pair_le hε z (fun y => ENNReal.ofReal C * ‖y‖ₑ ^ (-a)) (hS ε hε)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gaussMeas_add ε (fun y => ‖y‖ₑ ^ (-a)) z,
    lintegral_gaussMeas_sub ε (fun y => ‖y‖ₑ ^ (-a)) z, ENNReal.ofReal_mul hC.le, mul_assoc]
  exact mul_le_mul_right (hS ε hε z) _

end Moments

end RieszPoincare.Providers.LD2A
