import RieszPoincare.Providers.EuclidFourier.Pair
import RieszPoincare.Providers.EuclidFourier.Scalar

/-!
# Riesz energies in Fourier form (shared Fourier layer, part 3)

For a finite measure `μ` on `ℝ^d` and `0 < t < d` (`fourier_energy_le`):

  `∫ c_{d,t} |ℓ|^{t−d} |μ̂(ℓ)|² dℓ ≤ Γ(t/2) ∬ |x−y|^{-t} dμ dμ`   (in `ℝ≥0∞`),

`c_{d,t} = (4π)^{-d/2} Γ((d−t)/2) 4^{(d−t)/2} > 0`.  Route: Gaussian subordination
`Γ(t/2)|z|^{-t} = ∫₀^∞ τ^{t/2−1} e^{−τ|z|²} dτ`, the Gaussian energy identity `gauss_energy`,
Tonelli, and `∫₀^∞ τ^{t/2−1}(4πτ)^{-d/2} e^{−|ℓ|²/(4τ)} dτ = c_{d,t}|ℓ|^{t−d}`.
-/

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace ENNReal

namespace RieszPoincare.EuclidFourier

variable {d : ℕ}

/-- `c_{d,t} = (4π)^{-d/2} Γ((d−t)/2) 4^{(d−t)/2}`. -/
noncomputable def cRiesz (d : ℕ) (t : ℝ) : ℝ :=
  (4 * π) ^ (-((d : ℝ) / 2)) * Real.Gamma (((d : ℝ) - t) / 2) * 4 ^ (((d : ℝ) - t) / 2)

lemma cRiesz_pos {t : ℝ} (htd : t < d) : 0 < cRiesz d t := by
  unfold cRiesz
  have : 0 < Real.Gamma (((d : ℝ) - t) / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- The Fourier-side subordination integral. -/
lemma lintegral_fourier_sub {t : ℝ} (htd : t < d) {ℓ : OneParticle d} (hℓ : ℓ ≠ 0) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (t / 2 - 1) *
      ((4 * π * τ) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2))) =
      ENNReal.ofReal (cRiesz d t * ‖ℓ‖ ^ (t - d)) := by
  have hℓ0 : 0 < ‖ℓ‖ := norm_pos_iff.2 hℓ
  set a : ℝ := ((d : ℝ) - t) / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hc : 0 < ‖ℓ‖ ^ 2 / 4 := by positivity
  have hcongr : ∀ τ ∈ Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (t / 2 - 1) *
      ((4 * π * τ) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2))) =
      ENNReal.ofReal ((4 * π) ^ (-((d : ℝ) / 2))) *
        ENNReal.ofReal (τ ^ (-a - 1) * Real.exp (-((‖ℓ‖ ^ 2 / 4) / τ))) := by
    intro τ hτ
    have hτ0 : 0 < τ := hτ
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) hτ0.le]
    have e1 : τ ^ (t / 2 - 1) * τ ^ (-((d : ℝ) / 2)) = τ ^ (-a - 1) := by
      rw [← Real.rpow_add hτ0]; congr 1; rw [ha]; ring
    have e2 : -(1 / (4 * τ)) * ‖ℓ‖ ^ 2 = -((‖ℓ‖ ^ 2 / 4) / τ) := by field_simp
    rw [e2, ← e1]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_const_mul _ (by fun_prop),
    lintegral_gammaInv ha0 hc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e3 : (‖ℓ‖ ^ 2 / 4) ^ (-a) = 4 ^ a * ‖ℓ‖ ^ (t - d) := by
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_two, ← Real.rpow_mul hℓ0.le,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv, inv_inv]
    rw [show 2 * -a = t - d by rw [ha]; ring]; ring
  rw [e3, cRiesz, ← ha]; ring

/-- `∫₀^∞ τ^{t/2−1} e^{−τ|z|²} dτ ≤ Γ(t/2) |z|^{-t}` in `ℝ≥0∞` (equality off `z = 0`). -/
lemma lintegral_phys_sub_le {t : ℝ} (ht : 0 < t) (x y : OneParticle d) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (t / 2 - 1) * Real.exp (-τ * ‖x - y‖ ^ 2)) ≤
      ENNReal.ofReal (Real.Gamma (t / 2)) * edist x y ^ (-t) := by
  by_cases hxy : x = y
  · subst hxy
    have hG : ENNReal.ofReal (Real.Gamma (t / 2)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.Gamma_pos_of_pos (by linarith))).ne'
    rw [edist_self, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top hG]
    exact le_top
  · have hz : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hcongr : ∀ τ ∈ Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (t / 2 - 1) *
        Real.exp (-τ * ‖x - y‖ ^ 2)) =
        ENNReal.ofReal (τ ^ (t / 2 - 1) * Real.exp (-(‖x - y‖ ^ 2 * τ))) := by
      intro τ _; congr 2; ring_nf
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_gammaIoi (by linarith) (by positivity)]
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_pos hz, ← ENNReal.ofReal_mul
      (Real.Gamma_pos_of_pos (by linarith)).le]
    apply le_of_eq; congr 1
    rw [← Real.rpow_two, ← Real.rpow_mul hz.le]; congr 2; ring

lemma norm_charFun_sq_le (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (ℓ : OneParticle d) :
    ‖charFun μ ℓ‖ ^ 2 ≤ μ.real univ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le ℓ) 2

/-- **Riesz energy, Fourier lower bound.** -/
theorem fourier_energy_le (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t)
    (htd : t < d) :
    ∫⁻ ℓ, ENNReal.ofReal (cRiesz d t * ‖ℓ‖ ^ (t - d) * ‖charFun μ ℓ‖ ^ 2) ≤
      ENNReal.ofReal (Real.Gamma (t / 2)) *
        ∫⁻ p, edist p.1 p.2 ^ (-t) ∂(μ.prod μ) := by
  have hcf : Measurable fun ℓ : OneParticle d => ‖charFun μ ℓ‖ ^ 2 :=
    (measurable_charFun.norm).pow_const 2
  set G : OneParticle d → ℝ → ℝ≥0∞ := fun ℓ τ => ENNReal.ofReal (τ ^ (t / 2 - 1)) *
    ENNReal.ofReal ((4 * π * τ) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2) *
      ‖charFun μ ℓ‖ ^ 2) with hG
  have hGm : Measurable (Function.uncurry G) := by
    have h1 : Measurable fun q : OneParticle d × ℝ => ENNReal.ofReal (q.2 ^ (t / 2 - 1)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have h2 : Measurable fun q : OneParticle d × ℝ => (4 * π * q.2) ^ (-((d : ℝ) / 2)) *
        Real.exp (-(1 / (4 * q.2)) * ‖q.1‖ ^ 2) := by fun_prop
    exact h1.mul (ENNReal.measurable_ofReal.comp (h2.mul (hcf.comp measurable_fst)))
  -- step 1
  have step1 : ∀ ℓ : OneParticle d,
      ENNReal.ofReal (cRiesz d t * ‖ℓ‖ ^ (t - d) * ‖charFun μ ℓ‖ ^ 2) ≤
        ∫⁻ τ in Ioi (0 : ℝ), G ℓ τ := by
    intro ℓ
    by_cases hℓ : ℓ = 0
    · subst hℓ
      rw [norm_zero, Real.zero_rpow (by linarith : t - (d : ℝ) ≠ 0)]
      simp
    · have hcongr : ∀ τ ∈ Ioi (0 : ℝ), G ℓ τ = ENNReal.ofReal (τ ^ (t / 2 - 1) *
          ((4 * π * τ) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2))) *
          ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2) := by
        intro τ hτ
        have hτ0 : (0 : ℝ) < τ := hτ
        simp only [hG]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_mul_const _ (by fun_prop),
        lintegral_fourier_sub htd hℓ, ← ENNReal.ofReal_mul
          (mul_nonneg (cRiesz_pos htd).le (Real.rpow_nonneg (norm_nonneg _) _))]
  -- step 3
  have step3 : ∀ τ ∈ Ioi (0 : ℝ), ∫⁻ ℓ, G ℓ τ =
      ∫⁻ p, ENNReal.ofReal (τ ^ (t / 2 - 1) * Real.exp (-τ * ‖p.1 - p.2‖ ^ 2)) ∂(μ.prod μ) := by
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := hτ
    simp only [hG]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint : Integrable (fun ℓ : OneParticle d => (4 * π * τ) ^ (-((d : ℝ) / 2)) *
        Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2) * ‖charFun μ ℓ‖ ^ 2) := by
      refine (((integrable_gauss' (d := d) (by positivity : (0 : ℝ) < 1 / (4 * τ))).const_mul
        ((4 * π * τ) ^ (-((d : ℝ) / 2)))).mul_const (μ.real univ ^ 2)).mono'
        ((by fun_prop : Measurable fun ℓ : OneParticle d => (4 * π * τ) ^ (-((d : ℝ) / 2)) *
          Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2)).mul hcf).aestronglyMeasurable
        (Eventually.of_forall fun ℓ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_charFun_sq_le μ ℓ) (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ℓ => by
      simp only [Pi.zero_apply]; positivity), ← gauss_energy μ hτ0]
    have hint2 : Integrable (fun p : OneParticle d × OneParticle d =>
        Real.exp (-τ * ‖p.1 - p.2‖ ^ 2)) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have : 0 ≤ τ * ‖p.1 - p.2‖ ^ 2 := by positivity
        linarith)
    rw [ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun p => by
      simp only [Pi.zero_apply]; positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hτ0.le _)]
  calc ∫⁻ ℓ, ENNReal.ofReal (cRiesz d t * ‖ℓ‖ ^ (t - d) * ‖charFun μ ℓ‖ ^ 2)
      ≤ ∫⁻ ℓ, ∫⁻ τ in Ioi (0 : ℝ), G ℓ τ := lintegral_mono step1
    _ = ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ ℓ, G ℓ τ :=
        lintegral_lintegral_swap hGm.aemeasurable
    _ = ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ p, ENNReal.ofReal (τ ^ (t / 2 - 1) *
          Real.exp (-τ * ‖p.1 - p.2‖ ^ 2)) ∂(μ.prod μ) :=
        setLIntegral_congr_fun measurableSet_Ioi step3
    _ = ∫⁻ p, (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (t / 2 - 1) *
          Real.exp (-τ * ‖p.1 - p.2‖ ^ 2))) ∂(μ.prod μ) := by
        refine lintegral_lintegral_swap ?_
        exact (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable
          fun q : ℝ × (OneParticle d × OneParticle d) =>
            q.1 ^ (t / 2 - 1) * Real.exp (-q.1 * ‖q.2.1 - q.2.2‖ ^ 2))).aemeasurable
    _ ≤ ∫⁻ p, (ENNReal.ofReal (Real.Gamma (t / 2)) * edist p.1 p.2 ^ (-t)) ∂(μ.prod μ) :=
        lintegral_mono fun p => lintegral_phys_sub_le ht p.1 p.2
    _ = _ := lintegral_const_mul _ (by fun_prop)

end RieszPoincare.EuclidFourier
