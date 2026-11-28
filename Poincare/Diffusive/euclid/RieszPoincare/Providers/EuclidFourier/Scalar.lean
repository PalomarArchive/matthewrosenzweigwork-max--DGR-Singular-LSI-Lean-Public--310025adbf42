import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Scalar Gamma integrals used for Gaussian subordination

* `integral_gammaIoi`: `∫₀^∞ τ^{a−1} e^{−rτ} dτ = Γ(a) r^{−a}` (`a, r > 0`);
* `integral_gammaInv`: `∫₀^∞ τ^{−a−1} e^{−c/τ} dτ = Γ(a) c^{−a}` (`a, c > 0`),
  by the substitution `τ = 1/x`.
-/

open MeasureTheory Real Set Filter

namespace RieszPoincare.EuclidFourier

lemma integral_gammaIoi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ τ in Ioi (0 : ℝ), τ ^ (a - 1) * Real.exp (-(r * τ)) = Real.Gamma a * r ^ (-a) := by
  rw [integral_rpow_mul_exp_neg_mul_Ioi ha hr, one_div, Real.inv_rpow hr.le,
    Real.rpow_neg hr.le, mul_comm]

lemma integrableOn_gammaIoi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun τ : ℝ => τ ^ (a - 1) * Real.exp (-(r * τ))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_gammaIoi ha hr]
  exact (mul_pos (Real.Gamma_pos_of_pos ha) (Real.rpow_pos_of_pos hr _)).ne'

lemma integral_gammaInv {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ τ in Ioi (0 : ℝ), τ ^ (-a - 1) * Real.exp (-(c / τ)) = Real.Gamma a * c ^ (-a) := by
  rw [← integral_comp_rpow_Ioi (fun τ : ℝ => τ ^ (-a - 1) * Real.exp (-(c / τ)))
    (show (-1 : ℝ) ≠ 0 by norm_num), ← integral_gammaIoi ha hc]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  simp only [smul_eq_mul]
  have h1 : (x ^ (-1 : ℝ)) ^ (-a - 1) = x ^ (a + 1) := by
    rw [← Real.rpow_mul hx0.le]; congr 1; ring
  have h2 : c / x ^ (-1 : ℝ) = c * x := by
    rw [Real.rpow_neg_one, div_inv_eq_mul]
  rw [h1, h2, abs_neg, abs_one, one_mul]
  have h3 : x ^ ((-1 : ℝ) - 1) * x ^ (a + 1) = x ^ (a - 1) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  rw [← mul_assoc, h3]

lemma integrableOn_gammaInv {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun τ : ℝ => τ ^ (-a - 1) * Real.exp (-(c / τ))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_gammaInv ha hc]
  exact (mul_pos (Real.Gamma_pos_of_pos ha) (Real.rpow_pos_of_pos hc _)).ne'

lemma lintegral_gammaIoi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (a - 1) * Real.exp (-(r * τ))) =
      ENNReal.ofReal (Real.Gamma a * r ^ (-a)) := by
  rw [← integral_gammaIoi ha hr, ofReal_integral_eq_lintegral_ofReal (integrableOn_gammaIoi ha hr)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt hτ) _) (Real.exp_pos _).le

lemma lintegral_gammaInv {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (-a - 1) * Real.exp (-(c / τ))) =
      ENNReal.ofReal (Real.Gamma a * c ^ (-a)) := by
  rw [← integral_gammaInv ha hc, ofReal_integral_eq_lintegral_ofReal (integrableOn_gammaInv ha hc)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt hτ) _) (Real.exp_pos _).le

end RieszPoincare.EuclidFourier
