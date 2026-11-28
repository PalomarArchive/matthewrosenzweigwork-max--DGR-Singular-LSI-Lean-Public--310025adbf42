import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import RieszPoincare.Providers.EuclidKernelPSD.Gaussian
import Tablet.OneParticle

/-!
# Gaussian Fourier integrals on `ℝ^d` (shared Fourier layer, part 1)

* `integral_gauss_cos`: `∫ e^{-b|ℓ|²} cos⟨z,ℓ⟩ dℓ = (π/b)^{d/2} e^{-|z|²/(4b)}`;
* `integral_gauss_sq_cos`: the second moment
  `∫ ⟨v,ℓ⟩² e^{-b|ℓ|²} cos⟨z,ℓ⟩ dℓ = (π/b)^{d/2} (|v|²/(2b) − ⟨z,v⟩²/(4b²)) e^{-|z|²/(4b)}`,
  obtained by differentiating the first formula twice along `z + u v` under the integral sign.
-/

open MeasureTheory Real Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.EuclidFourier

variable {d : ℕ}

/-- `x e^{-x} ≤ 1`. -/
lemma mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : 0 < Real.exp (-x) := Real.exp_pos _
  calc x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_right h1 h2.le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- `|ℓ|² e^{-b|ℓ|²} ≤ (2/b) e^{-(b/2)|ℓ|²}`. -/
lemma sq_mul_gauss_le {b : ℝ} (hb : 0 < b) (ℓ : OneParticle d) :
    ‖ℓ‖ ^ 2 * Real.exp (-b * ‖ℓ‖ ^ 2) ≤ 2 / b * Real.exp (-(b / 2) * ‖ℓ‖ ^ 2) := by
  have h := mul_exp_neg_le_one (b / 2 * ‖ℓ‖ ^ 2)
  have e : Real.exp (-b * ‖ℓ‖ ^ 2) =
      Real.exp (-(b / 2 * ‖ℓ‖ ^ 2)) * Real.exp (-(b / 2) * ‖ℓ‖ ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have hp : 0 < Real.exp (-(b / 2) * ‖ℓ‖ ^ 2) := Real.exp_pos _
  have : ‖ℓ‖ ^ 2 * Real.exp (-(b / 2 * ‖ℓ‖ ^ 2)) ≤ 2 / b := by
    rw [le_div_iff₀ hb]; nlinarith
  calc ‖ℓ‖ ^ 2 * (Real.exp (-(b / 2 * ‖ℓ‖ ^ 2)) * Real.exp (-(b / 2) * ‖ℓ‖ ^ 2))
      = (‖ℓ‖ ^ 2 * Real.exp (-(b / 2 * ‖ℓ‖ ^ 2))) * Real.exp (-(b / 2) * ‖ℓ‖ ^ 2) := by ring
    _ ≤ 2 / b * Real.exp (-(b / 2) * ‖ℓ‖ ^ 2) := mul_le_mul_of_nonneg_right this hp.le

lemma integrable_gauss' {b : ℝ} (hb : 0 < b) :
    Integrable (fun ℓ : OneParticle d => Real.exp (-b * ‖ℓ‖ ^ 2)) :=
  RieszPoincare.EuclidKernelPSD.integrable_gauss hb

/-- `|ℓ|² e^{-b|ℓ|²}` is integrable. -/
lemma integrable_sq_mul_gauss {b : ℝ} (hb : 0 < b) :
    Integrable (fun ℓ : OneParticle d => ‖ℓ‖ ^ 2 * Real.exp (-b * ‖ℓ‖ ^ 2)) := by
  refine ((integrable_gauss' (d := d) (half_pos hb)).const_mul (2 / b)).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun ℓ : OneParticle d =>
      ‖ℓ‖ ^ 2 * Real.exp (-b * ‖ℓ‖ ^ 2)).aestronglyMeasurable
  · refine Eventually.of_forall fun ℓ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact sq_mul_gauss_le hb ℓ

/-- `(1 + |ℓ|²) e^{-b|ℓ|²}` is integrable. -/
lemma integrable_one_add_sq_mul_gauss {b : ℝ} (hb : 0 < b) :
    Integrable (fun ℓ : OneParticle d => (1 + ‖ℓ‖ ^ 2) * Real.exp (-b * ‖ℓ‖ ^ 2)) := by
  have := (integrable_gauss' (d := d) hb).add (integrable_sq_mul_gauss (d := d) hb)
  refine this.congr (Eventually.of_forall fun ℓ => ?_)
  simp only [Pi.add_apply]; ring

/-- **Gaussian Fourier transform** (cosine form). -/
theorem integral_gauss_cos {b : ℝ} (hb : 0 < b) (z : OneParticle d) :
    ∫ ℓ : OneParticle d, Real.exp (-b * ‖ℓ‖ ^ 2) * Real.cos ⟪z, ℓ⟫ =
      (π / b) ^ ((d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * b)) := by
  have hbc : 0 < (b : ℂ).re := by simpa using hb
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hbc Complex.I z
  have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hbc Complex.I z
  have hre0 := congrArg Complex.re h
  have hre : ∫ ℓ : OneParticle d,
      RCLike.re (Complex.exp (-(b : ℂ) * (‖ℓ‖ : ℂ) ^ 2 + Complex.I * (⟪z, ℓ⟫ : ℂ))) =
      ((π / (b : ℂ)) ^ ((Module.finrank ℝ (OneParticle d) : ℂ) / 2) *
        Complex.exp (Complex.I ^ 2 * (‖z‖ : ℂ) ^ 2 / (4 * (b : ℂ)))).re := by
    rw [integral_re hint]; exact hre0
  have lhs : ∀ ℓ : OneParticle d,
      RCLike.re (Complex.exp (-(b : ℂ) * (‖ℓ‖ : ℂ) ^ 2 + Complex.I * (⟪z, ℓ⟫ : ℂ))) =
        Real.exp (-b * ‖ℓ‖ ^ 2) * Real.cos ⟪z, ℓ⟫ := by
    intro ℓ
    have e : (-(b : ℂ) * (‖ℓ‖ : ℂ) ^ 2 + Complex.I * (⟪z, ℓ⟫ : ℂ)) =
        ((-b * ‖ℓ‖ ^ 2 : ℝ) : ℂ) + ((⟪z, ℓ⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, RCLike.re_to_complex, Complex.exp_re]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring_nf
  simp_rw [lhs] at hre
  rw [hre]
  have hfin : (Module.finrank ℝ (OneParticle d) : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) := by
    rw [finrank_euclideanSpace_fin]; push_cast; ring
  have hpb : (π : ℂ) / (b : ℂ) = ((π / b : ℝ) : ℂ) := by push_cast; ring
  rw [hfin, hpb, ← Complex.ofReal_cpow (by positivity)]
  have hI : Complex.I ^ 2 * (‖z‖ : ℂ) ^ 2 / (4 * (b : ℂ)) = ((-‖z‖ ^ 2 / (4 * b) : ℝ) : ℂ) := by
    push_cast; rw [Complex.I_sq]; ring
  rw [hI, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma hasDerivAt_cos_lin (a c u₀ : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cos (a + u * c)) (-(c * Real.sin (a + u₀ * c))) u₀ := by
  exact (((hasDerivAt_mul_const c).const_add a).cos (x := u₀)).congr_deriv (by ring)

lemma hasDerivAt_sin_lin (a c u₀ : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sin (a + u * c)) (c * Real.cos (a + u₀ * c)) u₀ := by
  exact (((hasDerivAt_mul_const c).const_add a).sin (x := u₀)).congr_deriv (by ring)

/-- **Second Gaussian moment**: `∫ ⟨v,ℓ⟩² e^{-b|ℓ|²} cos⟨z,ℓ⟩ dℓ`. -/
theorem integral_gauss_sq_cos {b : ℝ} (hb : 0 < b) (z v : OneParticle d) :
    ∫ ℓ : OneParticle d, ⟪v, ℓ⟫ ^ 2 * Real.exp (-b * ‖ℓ‖ ^ 2) * Real.cos ⟪z, ℓ⟫ =
      (π / b) ^ ((d : ℝ) / 2) * (‖v‖ ^ 2 / (2 * b) - ⟪z, v⟫ ^ 2 / (4 * b ^ 2)) *
        Real.exp (-‖z‖ ^ 2 / (4 * b)) := by
  set C := (π / b) ^ ((d : ℝ) / 2) with hC
  set g : OneParticle d → ℝ := fun ℓ => Real.exp (-b * ‖ℓ‖ ^ 2) with hg
  have hgi : Integrable g := integrable_gauss' hb
  have hgi2 : Integrable (fun ℓ : OneParticle d => (1 + ‖ℓ‖ ^ 2) * g ℓ) :=
    integrable_one_add_sq_mul_gauss hb
  have hg0 : ∀ ℓ, 0 ≤ g ℓ := fun ℓ => (Real.exp_pos _).le
  -- the closed form along the line `z + u v`
  set q : ℝ → ℝ := fun u => ‖z‖ ^ 2 + 2 * u * ⟪z, v⟫ + u ^ 2 * ‖v‖ ^ 2 with hq
  have hnorm : ∀ u : ℝ, ‖z + u • v‖ ^ 2 = q u := fun u => by
    rw [hq]; simp only
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have hinner : ∀ (u : ℝ) (ℓ : OneParticle d), ⟪z + u • v, ℓ⟫ = ⟪z, ℓ⟫ + u * ⟪v, ℓ⟫ := by
    intro u ℓ; rw [inner_add_left, inner_smul_left]; simp
  have G0 : ∀ u : ℝ, ∫ ℓ, g ℓ * Real.cos (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫) =
      C * Real.exp (-q u / (4 * b)) := by
    intro u
    have := integral_gauss_cos (d := d) hb (z + u • v)
    simp_rw [hinner, hnorm] at this
    exact this
  -- first derivative
  have D1 : ∀ u₀ : ℝ, HasDerivAt (fun u => ∫ ℓ, g ℓ * Real.cos (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫))
      (∫ ℓ, g ℓ * (-(⟪v, ℓ⟫ * Real.sin (⟪z, ℓ⟫ + u₀ * ⟪v, ℓ⟫)))) u₀ := by
    intro u₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := u₀)
      (F := fun u ℓ => g ℓ * Real.cos (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫))
      (F' := fun u ℓ => g ℓ * (-(⟪v, ℓ⟫ * Real.sin (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫))))
      (bound := fun ℓ => ‖v‖ * ((1 + ‖ℓ‖ ^ 2) * g ℓ)) (Filter.univ_mem) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun u => (by fun_prop : Continuous fun ℓ : OneParticle d =>
        g ℓ * Real.cos (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫)).aestronglyMeasurable
    · refine hgi.mono' (by fun_prop) (Eventually.of_forall fun ℓ => ?_)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hg0 ℓ)]
      exact mul_le_of_le_one_right (hg0 ℓ) (Real.abs_cos_le_one _)
    · exact (by fun_prop : Continuous fun ℓ : OneParticle d =>
        g ℓ * (-(⟪v, ℓ⟫ * Real.sin (⟪z, ℓ⟫ + u₀ * ⟪v, ℓ⟫)))).aestronglyMeasurable
    · refine Eventually.of_forall fun ℓ u _ => ?_
      rw [norm_mul, norm_neg, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hg0 ℓ),
        Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |⟪v, ℓ⟫| ≤ ‖v‖ * ‖ℓ‖ := abs_real_inner_le_norm v ℓ
      have h2 : ‖ℓ‖ ≤ 1 + ‖ℓ‖ ^ 2 := by nlinarith [norm_nonneg ℓ]
      have h3 := Real.abs_sin_le_one (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫)
      have h4 : |⟪v, ℓ⟫| * |Real.sin (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫)| ≤ ‖v‖ * (1 + ‖ℓ‖ ^ 2) := by
        calc |⟪v, ℓ⟫| * |Real.sin (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫)| ≤ |⟪v, ℓ⟫| * 1 :=
              mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
          _ ≤ ‖v‖ * ‖ℓ‖ := by simpa using h1
          _ ≤ ‖v‖ * (1 + ‖ℓ‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (norm_nonneg v)
      calc g ℓ * (|⟪v, ℓ⟫| * |Real.sin (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫)|)
          ≤ g ℓ * (‖v‖ * (1 + ‖ℓ‖ ^ 2)) := mul_le_mul_of_nonneg_left h4 (hg0 ℓ)
        _ = ‖v‖ * ((1 + ‖ℓ‖ ^ 2) * g ℓ) := by ring
    · exact hgi2.const_mul _
    · refine Eventually.of_forall fun ℓ u _ => ?_
      exact (hasDerivAt_cos_lin _ _ u).const_mul (g ℓ)
  -- second derivative
  have D2 : HasDerivAt (fun u => ∫ ℓ, g ℓ * (-(⟪v, ℓ⟫ * Real.sin (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫))))
      (∫ ℓ, g ℓ * (-(⟪v, ℓ⟫ * (⟪v, ℓ⟫ * Real.cos (⟪z, ℓ⟫ + 0 * ⟪v, ℓ⟫))))) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (0 : ℝ))
      (F := fun u ℓ => g ℓ * (-(⟪v, ℓ⟫ * Real.sin (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫))))
      (F' := fun u ℓ => g ℓ * (-(⟪v, ℓ⟫ * (⟪v, ℓ⟫ * Real.cos (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫)))))
      (bound := fun ℓ => ‖v‖ ^ 2 * ((1 + ‖ℓ‖ ^ 2) * g ℓ)) (Filter.univ_mem) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun u => (by fun_prop : Continuous fun ℓ : OneParticle d =>
        g ℓ * (-(⟪v, ℓ⟫ * Real.sin (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫)))).aestronglyMeasurable
    · refine (hgi2.const_mul ‖v‖).mono' (by fun_prop) (Eventually.of_forall fun ℓ => ?_)
      rw [norm_mul, norm_neg, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hg0 ℓ),
        Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |⟪v, ℓ⟫| ≤ ‖v‖ * ‖ℓ‖ := abs_real_inner_le_norm v ℓ
      have h2 : ‖ℓ‖ ≤ 1 + ‖ℓ‖ ^ 2 := by nlinarith [norm_nonneg ℓ]
      have h3 := Real.abs_sin_le_one (⟪z, ℓ⟫ + 0 * ⟪v, ℓ⟫)
      have h4 : |⟪v, ℓ⟫| * |Real.sin (⟪z, ℓ⟫ + 0 * ⟪v, ℓ⟫)| ≤ ‖v‖ * (1 + ‖ℓ‖ ^ 2) := by
        calc |⟪v, ℓ⟫| * |Real.sin (⟪z, ℓ⟫ + 0 * ⟪v, ℓ⟫)| ≤ |⟪v, ℓ⟫| * 1 :=
              mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
          _ ≤ ‖v‖ * ‖ℓ‖ := by simpa using h1
          _ ≤ ‖v‖ * (1 + ‖ℓ‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (norm_nonneg v)
      calc g ℓ * (|⟪v, ℓ⟫| * |Real.sin (⟪z, ℓ⟫ + 0 * ⟪v, ℓ⟫)|)
          ≤ g ℓ * (‖v‖ * (1 + ‖ℓ‖ ^ 2)) := mul_le_mul_of_nonneg_left h4 (hg0 ℓ)
        _ = ‖v‖ * ((1 + ‖ℓ‖ ^ 2) * g ℓ) := by ring
    · exact (by fun_prop : Continuous fun ℓ : OneParticle d =>
        g ℓ * (-(⟪v, ℓ⟫ * (⟪v, ℓ⟫ * Real.cos (⟪z, ℓ⟫ + 0 * ⟪v, ℓ⟫))))).aestronglyMeasurable
    · refine Eventually.of_forall fun ℓ u _ => ?_
      rw [norm_mul, norm_neg, norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hg0 ℓ),
        Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |⟪v, ℓ⟫| ≤ ‖v‖ * ‖ℓ‖ := abs_real_inner_le_norm v ℓ
      have h1' : |⟪v, ℓ⟫| * |⟪v, ℓ⟫| ≤ ‖v‖ ^ 2 * ‖ℓ‖ ^ 2 := by
        have := mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
        nlinarith
      have h3 := Real.abs_cos_le_one (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫)
      have h4 : |⟪v, ℓ⟫| * (|⟪v, ℓ⟫| * |Real.cos (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫)|) ≤
          ‖v‖ ^ 2 * (1 + ‖ℓ‖ ^ 2) := by
        calc |⟪v, ℓ⟫| * (|⟪v, ℓ⟫| * |Real.cos (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫)|)
            ≤ |⟪v, ℓ⟫| * (|⟪v, ℓ⟫| * 1) := by gcongr
          _ ≤ ‖v‖ ^ 2 * ‖ℓ‖ ^ 2 := by simpa using h1'
          _ ≤ ‖v‖ ^ 2 * (1 + ‖ℓ‖ ^ 2) := by nlinarith [sq_nonneg ‖v‖]
      calc g ℓ * (|⟪v, ℓ⟫| * (|⟪v, ℓ⟫| * |Real.cos (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫)|))
          ≤ g ℓ * (‖v‖ ^ 2 * (1 + ‖ℓ‖ ^ 2)) := mul_le_mul_of_nonneg_left h4 (hg0 ℓ)
        _ = ‖v‖ ^ 2 * ((1 + ‖ℓ‖ ^ 2) * g ℓ) := by ring
    · exact hgi2.const_mul _
    · refine Eventually.of_forall fun ℓ u _ => ?_
      exact ((hasDerivAt_sin_lin _ _ u).const_mul ⟪v, ℓ⟫).neg.const_mul (g ℓ)
  -- closed forms of the derivatives
  have hq' : ∀ u₀ : ℝ, HasDerivAt q (2 * ⟪z, v⟫ + 2 * u₀ * ‖v‖ ^ 2) u₀ := by
    intro u₀
    have h1 := ((hasDerivAt_id u₀).const_mul (2 * ⟪z, v⟫)).const_add (‖z‖ ^ 2)
    have h2 := ((hasDerivAt_pow 2 u₀).mul_const (‖v‖ ^ 2))
    have hfun : q = fun u => ‖z‖ ^ 2 + 2 * ⟪z, v⟫ * id u + u ^ 2 * ‖v‖ ^ 2 := by
      funext u; simp only [hq, id]; ring
    rw [hfun]
    exact (h1.add h2).congr_deriv (by simp)
  have R1 : ∀ u₀ : ℝ, HasDerivAt (fun u => C * Real.exp (-q u / (4 * b)))
      (C * (Real.exp (-q u₀ / (4 * b)) * (-(2 * ⟪z, v⟫ + 2 * u₀ * ‖v‖ ^ 2) / (4 * b)))) u₀ := by
    intro u₀
    exact (((hq' u₀).neg.div_const (4 * b)).exp).const_mul C
  have E1 : ∀ u₀ : ℝ, ∫ ℓ, g ℓ * (-(⟪v, ℓ⟫ * Real.sin (⟪z, ℓ⟫ + u₀ * ⟪v, ℓ⟫))) =
      C * (Real.exp (-q u₀ / (4 * b)) * (-(2 * ⟪z, v⟫ + 2 * u₀ * ‖v‖ ^ 2) / (4 * b))) := by
    intro u₀
    have h1 := D1 u₀
    have h2 := R1 u₀
    rw [show (fun u => ∫ ℓ, g ℓ * Real.cos (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫)) =
      fun u => C * Real.exp (-q u / (4 * b)) from funext G0] at h1
    exact h1.unique h2
  have R2 : HasDerivAt (fun u => C * (Real.exp (-q u / (4 * b)) *
      (-(2 * ⟪z, v⟫ + 2 * u * ‖v‖ ^ 2) / (4 * b))))
      (C * (Real.exp (-q 0 / (4 * b)) * (-(2 * ⟪z, v⟫ + 2 * 0 * ‖v‖ ^ 2) / (4 * b)) *
          (-(2 * ⟪z, v⟫ + 2 * 0 * ‖v‖ ^ 2) / (4 * b)) +
        Real.exp (-q 0 / (4 * b)) * (-(2 * ‖v‖ ^ 2) / (4 * b)))) 0 := by
    have he := ((hq' 0).neg.div_const (4 * b)).exp
    have hl : HasDerivAt (fun u : ℝ => -(2 * ⟪z, v⟫ + 2 * u * ‖v‖ ^ 2) / (4 * b))
        (-(2 * ‖v‖ ^ 2) / (4 * b)) 0 := by
      exact (((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (‖v‖ ^ 2)).const_add
        (2 * ⟪z, v⟫)).neg.div_const (4 * b)).congr_deriv (by ring)
    exact ((he.mul hl).const_mul C).congr_deriv (by simp only [Pi.neg_apply])
  have E2 : ∫ ℓ, g ℓ * (-(⟪v, ℓ⟫ * (⟪v, ℓ⟫ * Real.cos (⟪z, ℓ⟫ + 0 * ⟪v, ℓ⟫)))) =
      C * (Real.exp (-q 0 / (4 * b)) * (-(2 * ⟪z, v⟫ + 2 * 0 * ‖v‖ ^ 2) / (4 * b)) *
          (-(2 * ⟪z, v⟫ + 2 * 0 * ‖v‖ ^ 2) / (4 * b)) +
        Real.exp (-q 0 / (4 * b)) * (-(2 * ‖v‖ ^ 2) / (4 * b))) := by
    have h1 := D2
    rw [show (fun u => ∫ ℓ, g ℓ * (-(⟪v, ℓ⟫ * Real.sin (⟪z, ℓ⟫ + u * ⟪v, ℓ⟫)))) =
      fun u => C * (Real.exp (-q u / (4 * b)) * (-(2 * ⟪z, v⟫ + 2 * u * ‖v‖ ^ 2) / (4 * b)))
      from funext E1] at h1
    exact h1.unique R2
  have hq0 : q 0 = ‖z‖ ^ 2 := by simp [hq]
  have hb0 : b ≠ 0 := hb.ne'
  have key : ∫ ℓ, ⟪v, ℓ⟫ ^ 2 * Real.exp (-b * ‖ℓ‖ ^ 2) * Real.cos ⟪z, ℓ⟫ =
      -∫ ℓ, g ℓ * (-(⟪v, ℓ⟫ * (⟪v, ℓ⟫ * Real.cos (⟪z, ℓ⟫ + 0 * ⟪v, ℓ⟫)))) := by
    rw [← integral_neg]; congr 1; funext ℓ; simp [hg]; ring
  rw [key, E2, hq0]
  field_simp
  ring

end RieszPoincare.EuclidFourier
