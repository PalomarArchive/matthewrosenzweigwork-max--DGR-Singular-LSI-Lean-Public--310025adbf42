import RieszPoincare.Providers.EuclidFourier.Pair
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Absolute continuity from a square-integrable characteristic function
(shared Fourier layer, part 4)

`absolutelyContinuous_of_charFun` : if `μ` is a finite measure on `ℝ^d` with
`∫ |μ̂(ℓ)|² dℓ < ∞`, then `μ ≪ Lebesgue`.

Route (Gaussian mollification, `ρ_t = e^{-2t|·|²} * μ`):
* `∫ ρ_t² = C_{4t} ∬ e^{-t|y−y'|²} dμ dμ ≤ (π/(4t))^{d/2} (4πt)^{-d/2} ∫ |μ̂|²` by the Gaussian
  factorisation and `gauss_energy`;
* for open `U`, Fatou along `t = n+1` and the Gaussian tail bound give
  `μ(U) ≤ liminf M_t⁻¹ ∫_U ρ_t`, `M_t = ∫ e^{-2t|w|²}`, and Cauchy–Schwarz gives
  `μ(U) ≤ (2π)^{-d/2} |U|^{1/2} ‖μ̂‖₂`;
* outer regularity of Lebesgue measure.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RieszPoincare.EuclidFourier

variable {d : ℕ}

lemma integral_gauss_eq {b : ℝ} (hb : 0 < b) :
    ∫ w : OneParticle d, Real.exp (-b * ‖w‖ ^ 2) = (π / b) ^ ((d : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]

/-- `(∫⁻ f)² = ∫⁻∫⁻ f(y) f(y')`, product form. -/
lemma sq_lintegral_eq_prod {ν : Measure (OneParticle d)} [SFinite ν] {f : OneParticle d → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ y, f y ∂ν) ^ 2 = ∫⁻ q, f q.1 * f q.2 ∂(ν.prod ν) := by
  rw [lintegral_prod_mul hf.aemeasurable hf.aemeasurable, sq]

/-- **`L²` bound for the Gaussian mollification.** -/
lemma lintegral_conv_sq_le (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal (Real.exp (-(2 * t) * ‖x - y‖ ^ 2)) ∂μ) ^ 2 ≤
      ENNReal.ofReal ((π / (4 * t)) ^ ((d : ℝ) / 2) * (4 * π * t) ^ (-((d : ℝ) / 2))) *
        ∫⁻ ℓ, ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2) := by
  set C : ℝ := (π / (4 * t)) ^ ((d : ℝ) / 2) with hC
  set K : ℝ := (4 * π * t) ^ (-((d : ℝ) / 2)) with hK
  have hC0 : 0 ≤ C := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hmeasF : ∀ x : OneParticle d, Measurable fun y : OneParticle d =>
      ENNReal.ofReal (Real.exp (-(2 * t) * ‖x - y‖ ^ 2)) := fun x =>
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have h1 : ∀ x : OneParticle d,
      (∫⁻ y, ENNReal.ofReal (Real.exp (-(2 * t) * ‖x - y‖ ^ 2)) ∂μ) ^ 2 =
      ∫⁻ q, ENNReal.ofReal (Real.exp (-(2 * t) * ‖q.1 - x‖ ^ 2) *
        Real.exp (-(2 * t) * ‖x - q.2‖ ^ 2)) ∂(μ.prod μ) := by
    intro x
    rw [sq_lintegral_eq_prod (hmeasF x)]
    refine lintegral_congr fun q => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, norm_sub_rev x q.1]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by
    exact (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable
      fun r : OneParticle d × (OneParticle d × OneParticle d) =>
        Real.exp (-(2 * t) * ‖r.2.1 - r.1‖ ^ 2) *
          Real.exp (-(2 * t) * ‖r.1 - r.2.2‖ ^ 2))).aemeasurable)]
  have h2 : ∀ q : OneParticle d × OneParticle d,
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(2 * t) * ‖q.1 - x‖ ^ 2) *
        Real.exp (-(2 * t) * ‖x - q.2‖ ^ 2)) =
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-t * ‖q.1 - q.2‖ ^ 2)) := by
    intro q
    rw [← ofReal_integral_eq_lintegral_ofReal
      (RieszPoincare.EuclidKernelPSD.integrable_gauss_factor ht q.1 q.2)
      (Eventually.of_forall fun x => by simp only [Pi.zero_apply]; positivity),
      RieszPoincare.EuclidKernelPSD.integral_gauss_factor, integral_gauss_eq (by positivity),
      ENNReal.ofReal_mul (by positivity)]
  simp_rw [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hint2 : Integrable (fun p : OneParticle d × OneParticle d =>
      Real.exp (-t * ‖p.1 - p.2‖ ^ 2)) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have : 0 ≤ t * ‖p.1 - p.2‖ ^ 2 := by positivity
      linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun p => by
    simp only [Pi.zero_apply]; positivity), gauss_energy μ ht]
  have hcf : Measurable fun ℓ : OneParticle d => ‖charFun μ ℓ‖ ^ 2 :=
    (measurable_charFun.norm).pow_const 2
  have hint3 : Integrable (fun ℓ : OneParticle d => (4 * π * t) ^ (-((d : ℝ) / 2)) *
      Real.exp (-(1 / (4 * t)) * ‖ℓ‖ ^ 2) * ‖charFun μ ℓ‖ ^ 2) := by
    refine (((integrable_gauss' (d := d) (by positivity : (0 : ℝ) < 1 / (4 * t))).const_mul
      ((4 * π * t) ^ (-((d : ℝ) / 2)))).mul_const (μ.real univ ^ 2)).mono'
      ((by fun_prop : Measurable fun ℓ : OneParticle d => (4 * π * t) ^ (-((d : ℝ) / 2)) *
        Real.exp (-(1 / (4 * t)) * ‖ℓ‖ ^ 2)).mul hcf).aestronglyMeasurable
      (Eventually.of_forall fun ℓ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ℓ) 2) (by positivity)
  rw [ofReal_integral_eq_lintegral_ofReal hint3 (Eventually.of_forall fun ℓ => by
    simp only [Pi.zero_apply]; positivity)]
  have hpt : ∀ ℓ : OneParticle d, ENNReal.ofReal ((4 * π * t) ^ (-((d : ℝ) / 2)) *
      Real.exp (-(1 / (4 * t)) * ‖ℓ‖ ^ 2) * ‖charFun μ ℓ‖ ^ 2) ≤
      ENNReal.ofReal K * ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2) := by
    intro ℓ
    rw [← ENNReal.ofReal_mul hK0]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : Real.exp (-(1 / (4 * t)) * ‖ℓ‖ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 1 / (4 * t) * ‖ℓ‖ ^ 2 := by positivity
      linarith
    have hn : 0 ≤ ‖charFun μ ℓ‖ ^ 2 := sq_nonneg _
    calc K * Real.exp (-(1 / (4 * t)) * ‖ℓ‖ ^ 2) * ‖charFun μ ℓ‖ ^ 2
        ≤ K * 1 * ‖charFun μ ℓ‖ ^ 2 := by gcongr
      _ = K * ‖charFun μ ℓ‖ ^ 2 := by ring
  calc ENNReal.ofReal C * ∫⁻ ℓ, ENNReal.ofReal ((4 * π * t) ^ (-((d : ℝ) / 2)) *
        Real.exp (-(1 / (4 * t)) * ‖ℓ‖ ^ 2) * ‖charFun μ ℓ‖ ^ 2)
      ≤ ENNReal.ofReal C * (ENNReal.ofReal K * ∫⁻ ℓ, ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2)) := by
        gcongr
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun ℓ => hpt ℓ
    _ = _ := by rw [ENNReal.ofReal_mul hC0, mul_assoc]

/-- Gaussian mass outside a ball: `∫_{|w|≥r} e^{-2t|w|²} ≤ e^{-t r²} (π/t)^{d/2}`. -/
lemma integral_gauss_compl_le {t r : ℝ} (ht : 0 < t) (hr0 : 0 ≤ r) (y : OneParticle d) :
    ∫ x in (Metric.ball y r)ᶜ, Real.exp (-(2 * t) * ‖x - y‖ ^ 2) ≤
      Real.exp (-t * r ^ 2) * (π / t) ^ ((d : ℝ) / 2) := by
  have hint : Integrable (fun x : OneParticle d => Real.exp (-t * ‖x - y‖ ^ 2)) :=
    (integrable_gauss' (d := d) ht).comp_sub_right y
  calc ∫ x in (Metric.ball y r)ᶜ, Real.exp (-(2 * t) * ‖x - y‖ ^ 2)
      ≤ ∫ x in (Metric.ball y r)ᶜ, Real.exp (-t * r ^ 2) * Real.exp (-t * ‖x - y‖ ^ 2) := by
        refine setIntegral_mono_on ?_ ((hint.const_mul _).integrableOn)
          measurableSet_ball.compl fun x hx => ?_
        · exact ((integrable_gauss' (d := d) (by positivity : (0 : ℝ) < 2 * t)).comp_sub_right
            y).integrableOn
        · have hr : r ≤ ‖x - y‖ := by
            simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx
          rw [← Real.exp_add, Real.exp_le_exp]
          have : r ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hr0 hr 2
          nlinarith
    _ ≤ ∫ x, Real.exp (-t * r ^ 2) * Real.exp (-t * ‖x - y‖ ^ 2) :=
        setIntegral_le_integral (hint.const_mul _) (Eventually.of_forall fun x => by positivity)
    _ = Real.exp (-t * r ^ 2) * (π / t) ^ ((d : ℝ) / 2) := by
        rw [integral_const_mul, integral_sub_right_eq_self
          (fun x : OneParticle d => Real.exp (-t * ‖x‖ ^ 2)) y, integral_gauss_eq ht]

/-- For `y ∈ U` open, the normalised Gaussian mass of `U` around `y` tends to `1`. -/
lemma liminf_mass_ge {U : Set (OneParticle d)} (hU : IsOpen U) {y : OneParticle d} (hy : y ∈ U) :
    1 ≤ liminf (fun n : ℕ => ENNReal.ofReal ((π / (2 * ((n : ℝ) + 1))) ^ ((d : ℝ) / 2))⁻¹ *
      ∫⁻ x in U, ENNReal.ofReal (Real.exp (-(2 * ((n : ℝ) + 1)) * ‖x - y‖ ^ 2))) atTop := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU y hy
  set M : ℕ → ℝ := fun n => (π / (2 * ((n : ℝ) + 1))) ^ ((d : ℝ) / 2) with hM
  have hM0 : ∀ n, 0 < M n := fun n => by simp only [hM]; positivity
  -- lower bound by the ball mass
  have hlow : ∀ n : ℕ, ENNReal.ofReal (1 - Real.exp (-((n : ℝ) + 1) * r ^ 2) *
      (π / ((n : ℝ) + 1)) ^ ((d : ℝ) / 2) / M n) ≤
      ENNReal.ofReal (M n)⁻¹ *
        ∫⁻ x in U, ENNReal.ofReal (Real.exp (-(2 * ((n : ℝ) + 1)) * ‖x - y‖ ^ 2)) := by
    intro n
    set t : ℝ := (n : ℝ) + 1 with ht
    have ht0 : 0 < t := by positivity
    have hint : Integrable (fun x : OneParticle d => Real.exp (-(2 * t) * ‖x - y‖ ^ 2)) :=
      (integrable_gauss' (d := d) (by positivity : (0 : ℝ) < 2 * t)).comp_sub_right y
    have htot : ∫ x, Real.exp (-(2 * t) * ‖x - y‖ ^ 2) = M n := by
      rw [integral_sub_right_eq_self (fun x : OneParticle d => Real.exp (-(2 * t) * ‖x‖ ^ 2)) y,
        integral_gauss_eq (by positivity)]
    have hsplit := integral_add_compl (s := Metric.ball y r) measurableSet_ball hint
    have hcompl := integral_gauss_compl_le (r := r) ht0 hr.le y
    have hballv : M n - Real.exp (-t * r ^ 2) * (π / t) ^ ((d : ℝ) / 2) ≤
        ∫ x in Metric.ball y r, Real.exp (-(2 * t) * ‖x - y‖ ^ 2) := by linarith
    have hU' : ∫⁻ x in Metric.ball y r, ENNReal.ofReal (Real.exp (-(2 * t) * ‖x - y‖ ^ 2)) ≤
        ∫⁻ x in U, ENNReal.ofReal (Real.exp (-(2 * t) * ‖x - y‖ ^ 2)) :=
      lintegral_mono_set hball
    rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Eventually.of_forall fun x => by simp only [Pi.zero_apply]; positivity)] at hU'
    calc ENNReal.ofReal (1 - Real.exp (-t * r ^ 2) * (π / t) ^ ((d : ℝ) / 2) / M n)
        = ENNReal.ofReal ((M n)⁻¹ * (M n - Real.exp (-t * r ^ 2) * (π / t) ^ ((d : ℝ) / 2))) := by
          congr 1; field_simp [(hM0 n).ne']
      _ ≤ ENNReal.ofReal ((M n)⁻¹ *
            ∫ x in Metric.ball y r, Real.exp (-(2 * t) * ‖x - y‖ ^ 2)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hballv (inv_nonneg.2 (hM0 n).le))
      _ = ENNReal.ofReal (M n)⁻¹ * ENNReal.ofReal
            (∫ x in Metric.ball y r, Real.exp (-(2 * t) * ‖x - y‖ ^ 2)) :=
          ENNReal.ofReal_mul (inv_nonneg.2 (hM0 n).le)
      _ ≤ _ := by gcongr
  -- the lower bound tends to 1
  have hratio : ∀ n : ℕ, Real.exp (-((n : ℝ) + 1) * r ^ 2) *
      (π / ((n : ℝ) + 1)) ^ ((d : ℝ) / 2) / M n =
      2 ^ ((d : ℝ) / 2) * Real.exp (-((n : ℝ) + 1) * r ^ 2) := by
    intro n
    have hp : (π / ((n : ℝ) + 1)) = 2 * (π / (2 * ((n : ℝ) + 1))) := by field_simp
    rw [hp, Real.mul_rpow (by norm_num) (by positivity)]
    simp only [hM]
    field_simp
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - Real.exp (-((n : ℝ) + 1) * r ^ 2) *
      (π / ((n : ℝ) + 1)) ^ ((d : ℝ) / 2) / M n)) atTop (𝓝 (ENNReal.ofReal 1)) := by
    refine ENNReal.tendsto_ofReal ?_
    simp_rw [hratio]
    have h1 : Tendsto (fun n : ℕ => -((n : ℝ) + 1) * r ^ 2) atTop atBot := by
      have : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      have h2 : 0 < r ^ 2 := by positivity
      have := this.atTop_mul_const h2
      refine (tendsto_neg_atTop_atBot.comp this).congr fun n => ?_
      simp only [Function.comp_apply]; ring
    have h3 := (Real.tendsto_exp_atBot.comp h1).const_mul (2 ^ ((d : ℝ) / 2))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h3
  rw [ENNReal.ofReal_one] at hlim
  calc (1 : ℝ≥0∞) = liminf (fun n : ℕ => ENNReal.ofReal (1 - Real.exp (-((n : ℝ) + 1) * r ^ 2) *
        (π / ((n : ℝ) + 1)) ^ ((d : ℝ) / 2) / M n)) atTop := hlim.liminf_eq.symm
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall hlow)

lemma const_eq {t : ℝ} (ht : 0 < t) :
    ((π / (2 * t)) ^ ((d : ℝ) / 2))⁻¹ * ((π / (4 * t)) ^ ((d : ℝ) / 2) *
      (4 * π * t) ^ (-((d : ℝ) / 2))) ^ (1 / 2 : ℝ) = (2 * π) ^ (-((d : ℝ) / 2)) := by
  have hp : 0 < π := Real.pi_pos
  have h1 : (4 * π * t) ^ (-((d : ℝ) / 2)) = ((4 * π * t)⁻¹) ^ ((d : ℝ) / 2) := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  have h2 : (2 * π) ^ (-((d : ℝ) / 2)) = ((2 * π)⁻¹) ^ ((d : ℝ) / 2) := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  have h3 : ((π / (2 * t)) ^ ((d : ℝ) / 2))⁻¹ = ((π / (2 * t))⁻¹) ^ ((d : ℝ) / 2) :=
    (Real.inv_rpow (by positivity) _).symm
  rw [h1, h2, h3, ← Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    mul_comm ((d : ℝ) / 2) (1 / 2), Real.rpow_mul (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  have e : π / (4 * t) * (4 * π * t)⁻¹ = (1 / (4 * t)) ^ 2 := by field_simp
  rw [e, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  field_simp
  ring

/-- **Quantitative bound on open sets**: `μ(U) ≤ (2π)^{-d/2} |U|^{1/2} (∫|μ̂|²)^{1/2}`. -/
theorem measure_open_le (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] {U : Set (OneParticle d)}
    (hU : IsOpen U) :
    μ U ≤ ENNReal.ofReal ((2 * π) ^ (-((d : ℝ) / 2))) * volume U ^ (1 / 2 : ℝ) *
      (∫⁻ ℓ, ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  set I := ∫⁻ ℓ, ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2) with hI
  set M : ℕ → ℝ := fun n => (π / (2 * ((n : ℝ) + 1))) ^ ((d : ℝ) / 2) with hM
  set g : ℕ → OneParticle d → ℝ≥0∞ := fun n y => ENNReal.ofReal (M n)⁻¹ *
    ∫⁻ x in U, ENNReal.ofReal (Real.exp (-(2 * ((n : ℝ) + 1)) * ‖x - y‖ ^ 2)) with hg
  have hgm : ∀ n, Measurable (g n) := by
    intro n
    refine Measurable.const_mul ?_ _
    exact (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable
      fun q : OneParticle d × OneParticle d =>
        Real.exp (-(2 * ((n : ℝ) + 1)) * ‖q.2 - q.1‖ ^ 2))).lintegral_prod_right'
  -- Fatou
  have hfatou : μ U ≤ liminf (fun n => ∫⁻ y, g n y ∂μ) atTop := by
    calc μ U = ∫⁻ y, U.indicator 1 y ∂μ := (lintegral_indicator_one hU.measurableSet).symm
      _ ≤ ∫⁻ y, liminf (fun n => g n y) atTop ∂μ := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ U
          · rw [indicator_of_mem hy, Pi.one_apply]; exact liminf_mass_ge hU hy
          · rw [indicator_of_notMem hy]; exact bot_le
      _ ≤ _ := lintegral_liminf_le hgm
  -- per-`n` bound
  have hbound : ∀ n : ℕ, ∫⁻ y, g n y ∂μ ≤ ENNReal.ofReal ((2 * π) ^ (-((d : ℝ) / 2))) *
      volume U ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ) := by
    intro n
    set t : ℝ := (n : ℝ) + 1 with ht
    have ht0 : 0 < t := by positivity
    set ρ : OneParticle d → ℝ≥0∞ := fun x =>
      ∫⁻ y, ENNReal.ofReal (Real.exp (-(2 * t) * ‖x - y‖ ^ 2)) ∂μ with hρ
    have hρm : Measurable ρ :=
      (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable
        fun q : OneParticle d × OneParticle d =>
          Real.exp (-(2 * t) * ‖q.1 - q.2‖ ^ 2))).lintegral_prod_right'
    have hswap : ∫⁻ y, g n y ∂μ = ENNReal.ofReal (M n)⁻¹ * ∫⁻ x in U, ρ x := by
      simp only [hg]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable
        fun q : OneParticle d × OneParticle d =>
          Real.exp (-(2 * t) * ‖q.2 - q.1‖ ^ 2))).aemeasurable
    have hCS : ∫⁻ x in U, ρ x ≤ volume U ^ (1 / 2 : ℝ) * (∫⁻ x, ρ x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← lintegral_indicator hU.measurableSet]
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.two_two)
        (f := U.indicator (1 : OneParticle d → ℝ≥0∞)) (g := ρ) ((measurable_one.indicator hU.measurableSet).aemeasurable)
        hρm.aemeasurable
      have e1 : (fun x => (U.indicator (1 : OneParticle d → ℝ≥0∞) * ρ) x) = U.indicator ρ := by
        funext x; by_cases hx : x ∈ U <;> simp [hx]
      have e2 : ∫⁻ x, (U.indicator (1 : OneParticle d → ℝ≥0∞) x) ^ (2 : ℝ) = volume U := by
        rw [← lintegral_indicator_one hU.measurableSet]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ U <;> simp [hx]
      rw [e1, e2] at h
      exact h
    have hL2 : ∫⁻ x, ρ x ^ (2 : ℝ) ≤
        ENNReal.ofReal ((π / (4 * t)) ^ ((d : ℝ) / 2) * (4 * π * t) ^ (-((d : ℝ) / 2))) * I := by
      have := lintegral_conv_sq_le μ ht0
      simp only [ENNReal.rpow_two]
      exact this
    rw [hswap]
    calc ENNReal.ofReal (M n)⁻¹ * ∫⁻ x in U, ρ x
        ≤ ENNReal.ofReal (M n)⁻¹ * (volume U ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal ((π / (4 * t)) ^ ((d : ℝ) / 2) * (4 * π * t) ^ (-((d : ℝ) / 2))) *
              I) ^ (1 / 2 : ℝ)) := by
          gcongr
          exact hCS.trans (by gcongr)
      _ = ENNReal.ofReal ((M n)⁻¹ * ((π / (4 * t)) ^ ((d : ℝ) / 2) *
            (4 * π * t) ^ (-((d : ℝ) / 2))) ^ (1 / 2 : ℝ)) *
            volume U ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_mul (inv_nonneg.2 (by simp only [hM]; positivity))]
          ring
      _ = _ := by
          congr 3
          exact const_eq ht0
  calc μ U ≤ liminf (fun n => ∫⁻ y, g n y ∂μ) atTop := hfatou
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbound)

/-- **Absolute continuity from `μ̂ ∈ L²`.** -/
theorem absolutelyContinuous_of_charFun (μ : Measure (OneParticle d)) [IsFiniteMeasure μ]
    (h : ∫⁻ ℓ, ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2) < ⊤) : μ ≪ volume := by
  intro A hA
  set K : ℝ≥0∞ := ENNReal.ofReal ((2 * π) ^ (-((d : ℝ) / 2))) *
    (∫⁻ ℓ, ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2)) ^ (1 / 2 : ℝ) with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h.ne)
  have hle : ∀ n : ℕ, μ A ≤ K * ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    have hpos : (0 : ℝ≥0∞) < (((n : ℝ≥0∞) + 1) ^ 2)⁻¹ := by
      rw [ENNReal.inv_pos]; exact ENNReal.pow_ne_top (by simp)
    obtain ⟨U, hAU, hUo, hUv⟩ := Set.exists_isOpen_lt_of_lt A _ (hA ▸ hpos)
    have hb := measure_open_le μ hUo
    have hv : volume U ^ (1 / 2 : ℝ) ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
      calc volume U ^ (1 / 2 : ℝ) ≤ ((((n : ℝ≥0∞) + 1) ^ 2)⁻¹) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hUv.le (by norm_num)
        _ = ((n : ℝ≥0∞) + 1)⁻¹ := by
            rw [ENNReal.inv_rpow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num
    calc μ A ≤ μ U := measure_mono hAU
      _ ≤ _ := hb
      _ = K * volume U ^ (1 / 2 : ℝ) := by rw [hK]; ring
      _ ≤ K * ((n : ℝ≥0∞) + 1)⁻¹ := by gcongr
  have hlim : Tendsto (fun n : ℕ => K * ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (K * 0)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr hKt)
    have := ENNReal.tendsto_inv_nat_nhds_zero
    have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      this.comp (tendsto_add_atTop_nat 1)
    simpa using h2
  rw [mul_zero] at hlim
  exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

end RieszPoincare.EuclidFourier
