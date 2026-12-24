module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.FreqSq
public import UniformLSI.Frozen.HeatKernel
public import UniformLSI.Lib.Port.HeatKernel

/-!
# The one-dimensional theta factor of the torus heat kernel

`p_t(x) = ∏ⱼ θ(t, xⱼ)` with `θ(t, y) = ∑ₙ e^{-4π²n²t} e^{2πiny}`, and the Jacobi (Poisson)
transformation `θ(t, y) = (4πt)^{-1/2} ∑ₙ e^{-(y-n)²/(4t)}`. Consequences: `p_t > 0`, and for
`x ≠ 0` the heat kernel `p_t(x)` stays bounded as `t → 0`.
-/

@[expose] public section

open MeasureTheory Complex

namespace UniformLSI.Lib.Kernel

open UniformLSI UniformLSI.Lib.Port

/-- Sums of products over `ℤ^n` of absolutely summable complex families. -/
theorem hasSum_pi_prod_complex {n : ℕ} (g : Fin n → ℤ → ℂ)
    (hg : ∀ j, Summable fun m => ‖g j m‖) :
    HasSum (fun k : Fin n → ℤ => ∏ j, g j (k j)) (∏ j, ∑' m, g j m) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    convert hasSum_fintype (fun _ : Fin 0 → ℤ => (1 : ℂ))
    simp
  | succ n ih =>
    have ih' := ih (fun j => g j.succ) (fun j => hg _)
    have hnorm : Summable fun k : Fin n → ℤ => ‖∏ j, g j.succ (k j)‖ := by
      have := hasSum_pi_prod (n := n) (fun j m => ‖g j.succ m‖) (fun _ _ => norm_nonneg _)
        (fun j => hg _)
      simpa only [norm_prod] using this.summable
    have hprod := summable_mul_of_summable_norm (hg 0) hnorm
    have hmul := (hg 0).of_norm.hasSum.mul ih' hprod
    rw [Fin.prod_univ_succ, ← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).hasSum_iff]
    convert hmul using 1
    funext p
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]

/-- The one-dimensional Gaussian weight `e^{-4π²n²t}`. -/
noncomputable def gW (t : ℝ) (n : ℤ) : ℝ := Real.exp (-(4 * Real.pi ^ 2 * ((n : ℝ) ^ 2) * t))

theorem gW_pos (t : ℝ) (n : ℤ) : 0 < gW t n := Real.exp_pos _

theorem summable_gW {t : ℝ} (ht : 0 < t) : Summable (gW t) := summable_gauss_int ht

/-- The one-dimensional heat kernel `θ(t, y) = ∑ₙ e^{-4π²n²t} e^{2πiny}`. -/
noncomputable def theta1 (t : ℝ) (y : UnitAddCircle) : ℂ :=
  ∑' n : ℤ, (gW t n : ℂ) * fourier n y

theorem summable_norm_theta1_term {t : ℝ} (ht : 0 < t) (y : UnitAddCircle) :
    Summable fun n : ℤ => ‖(gW t n : ℂ) * fourier n y‖ := by
  refine (summable_gW ht).congr fun n => ?_
  rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (gW_pos t n)]

/-- Product formula `p_t(x) = ∏ⱼ θ(t, xⱼ)`. -/
theorem heatKernel_eq_prod_theta1 {d : ℕ} (t : Set.Ioi (0 : ℝ)) (x : Torus d) :
    (heatKernel d t x : ℂ) = ∏ j, theta1 (t : ℝ) (x j) := by
  rw [heatKernel_eq_tsum]
  have h := hasSum_pi_prod_complex (n := d) (fun j m => (gW (t : ℝ) m : ℂ) * fourier m (x j))
    (fun j => summable_norm_theta1_term t.2 (x j))
  refine Eq.trans ?_ h.tsum_eq
  refine tsum_congr fun k => ?_
  rw [Finset.prod_mul_distrib, heatCoeff_eq_prod, Complex.ofReal_prod]
  rfl

/-- Summability of shifted Gaussians `n ↦ e^{-(y-n)²/s}` over `ℤ`. -/
theorem summable_gauss_shift (y : ℝ) {s : ℝ} (hs : 0 < s) :
    Summable fun n : ℤ => Real.exp (-((y - n) ^ 2 / s)) := by
  have hτ : 0 < (I * ((1 / (Real.pi * s) : ℝ) : ℂ)).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_add]
    positivity
  have h := ((summable_jacobiTheta₂_term_iff (I * ((-y / (Real.pi * s) : ℝ) : ℂ)) _).mpr hτ).norm
  refine (h.mul_left (Real.exp (-(y ^ 2 / s)))).congr fun n => ?_
  rw [norm_jacobiTheta₂_term, ← Real.exp_add]
  congr 1
  simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_add]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Jacobi's transformation for `θ`: `θ(t, y) = (4πt)^{-1/2} ∑ₙ e^{-(y-n)²/(4t)}`. -/
theorem theta1_poisson {t : ℝ} (ht : 0 < t) (y : ℝ) :
    theta1 t (y : UnitAddCircle) =
      ((1 / Real.sqrt (4 * Real.pi * t) *
        ∑' n : ℤ, Real.exp (-((y - n) ^ 2 / (4 * t))) : ℝ) : ℂ) := by
  set a : ℂ := ((4 * Real.pi * t : ℝ) : ℂ) with ha_def
  have ha : 0 < a.re := by rw [ha_def, Complex.ofReal_re]; positivity
  have h := Complex.tsum_exp_neg_quadratic ha (I * y)
  have hL : ∀ n : ℤ, cexp (-Real.pi * a * n ^ 2 + 2 * Real.pi * (I * y) * n) =
      (gW t n : ℂ) * fourier n (y : UnitAddCircle) := by
    intro n
    rw [fourier_coe_apply, gW, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [ha_def]
    push_cast
    ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hR : ∀ n : ℤ, cexp (-Real.pi / a * (n + I * (I * y)) ^ 2) =
      (Real.exp (-((y - n) ^ 2 / (4 * t))) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp]
    congr 1
    have hII : (n : ℂ) + I * (I * y) = n - y := by rw [← mul_assoc, Complex.I_mul_I]; ring
    rw [ha_def, hII]
    push_cast
    field_simp
    ring
  have hsq : a ^ (1 / 2 : ℂ) = ((Real.sqrt (4 * Real.pi * t) : ℝ) : ℂ) := by
    rw [ha_def, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [tsum_congr hL, tsum_congr hR, hsq, ← Complex.ofReal_tsum] at h
  rw [theta1, h]
  push_cast
  rfl

end UniformLSI.Lib.Kernel
