module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.FreqSq
public import UniformLSI.Frozen.HeatKernel
public import UniformLSI.Lib.Kernel.Theta

/-!
# Real-space bounds for the torus heat kernel

From the Jacobi transformation of `Lib.Kernel.Theta`: the one-dimensional factor is real and
positive, `θ(t, y) ≤ θ(t, 0) ≤ C / t` for `t ≤ 1`, and it decays like `e^{-y²/(8t)}` off the
diagonal. Hence `p_t > 0` and, for `x ≠ 0`, `p_t(x)` is bounded on `0 < t ≤ 1`.
-/

@[expose] public section

open MeasureTheory Complex

namespace UniformLSI.Lib.Kernel

open UniformLSI UniformLSI.Lib.Port

/-- Every point of the unit circle has a real lift in `[-1/2, 1/2]`. -/
theorem exists_lift (y : UnitAddCircle) : ∃ r : ℝ, (r : UnitAddCircle) = y ∧ |r| ≤ 1 / 2 := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : UnitAddCircle) = y := QuotientAddGroup.mk_surjective y
  refine ⟨r - round r, ?_, abs_sub_round r⟩
  have h0 : ((round r : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨round r, by simp⟩
  rw [AddCircle.coe_sub, h0, sub_zero]

theorem norm_theta1_term (t : ℝ) (n : ℤ) (y : UnitAddCircle) :
    ‖(gW t n : ℂ) * fourier n y‖ = gW t n := by
  rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (gW_pos t n)]

/-- The real value of the one-dimensional factor. -/
noncomputable def theta1R (t : ℝ) (y : UnitAddCircle) : ℝ := (theta1 t y).re

theorem theta1R_eq {t : ℝ} (ht : 0 < t) (r : ℝ) :
    theta1R t r = 1 / Real.sqrt (4 * Real.pi * t) *
      ∑' n : ℤ, Real.exp (-((r - n) ^ 2 / (4 * t))) := by
  rw [theta1R, theta1_poisson ht r, Complex.ofReal_re]

theorem theta1_eq_ofReal {t : ℝ} (ht : 0 < t) (y : UnitAddCircle) :
    theta1 t y = (theta1R t y : ℂ) := by
  obtain ⟨r, rfl, -⟩ := exists_lift y
  rw [theta1R, theta1_poisson ht r, Complex.ofReal_re]

theorem theta1R_pos {t : ℝ} (ht : 0 < t) (y : UnitAddCircle) : 0 < theta1R t y := by
  obtain ⟨r, rfl, -⟩ := exists_lift y
  rw [theta1R_eq ht]
  have hs := summable_gauss_shift r (by positivity : (0 : ℝ) < 4 * t)
  exact mul_pos (by positivity)
    (hs.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _))

theorem theta1R_le {t : ℝ} (ht : 0 < t) (y : UnitAddCircle) :
    theta1R t y ≤ ∑' n : ℤ, gW t n := by
  have h1 : theta1R t y = ‖theta1 t y‖ := by
    rw [theta1_eq_ofReal ht, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (theta1R_pos ht y)]
  rw [h1, theta1]
  refine (norm_tsum_le_tsum_norm (summable_norm_theta1_term ht y)).trans (le_of_eq ?_)
  exact tsum_congr fun n => norm_theta1_term t n y

theorem tsum_gW_eq (t : ℝ) :
    ∑' n : ℤ, gW t n = theta1R t ((0 : ℝ) : UnitAddCircle) := by
  rw [theta1R, AddCircle.coe_zero, theta1]
  simp only [fourier_eval_zero, mul_one]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

/-- `∑ₙ e^{-4π²n²t} ≤ C / t` for `0 < t ≤ 1`. -/
theorem tsum_gW_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∑' n : ℤ, gW t n ≤ (∑' n : ℤ, Real.exp (-(((0 : ℝ) - n) ^ 2 / 4))) / t := by
  rw [tsum_gW_eq, theta1R_eq ht]
  have hs1 := summable_gauss_shift 0 (by positivity : (0 : ℝ) < 4 * t)
  have hs2 := summable_gauss_shift 0 (by norm_num : (0 : ℝ) < 4)
  have hsum : ∑' n : ℤ, Real.exp (-(((0 : ℝ) - n) ^ 2 / (4 * t))) ≤
      ∑' n : ℤ, Real.exp (-(((0 : ℝ) - n) ^ 2 / 4)) := by
    refine hs1.tsum_le_tsum (fun n => ?_) hs2
    rw [Real.exp_le_exp, neg_le_neg_iff]
    gcongr
    linarith
  have hsq : 1 / Real.sqrt (4 * Real.pi * t) ≤ 1 / t := by
    have : t ≤ Real.sqrt (4 * Real.pi * t) := by
      rw [Real.le_sqrt ht.le (by positivity)]
      nlinarith [Real.pi_gt_three]
    exact one_div_le_one_div_of_le ht this
  calc 1 / Real.sqrt (4 * Real.pi * t) * ∑' n : ℤ, Real.exp (-(((0 : ℝ) - n) ^ 2 / (4 * t)))
      ≤ 1 / t * ∑' n : ℤ, Real.exp (-(((0 : ℝ) - n) ^ 2 / 4)) :=
        mul_le_mul hsq hsum (tsum_nonneg fun n => (Real.exp_pos _).le) (by positivity)
    _ = _ := by ring

/-- Off-diagonal decay of the one-dimensional factor. -/
theorem theta1R_le_offdiag {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {r : ℝ} (hr : |r| ≤ 1 / 2) :
    theta1R t r ≤
      1 / t * (Real.exp (-(r ^ 2 / (8 * t))) * ∑' n : ℤ, Real.exp (-((r - n) ^ 2 / 8))) := by
  rw [theta1R_eq ht]
  have hs1 := summable_gauss_shift r (by positivity : (0 : ℝ) < 4 * t)
  have hs2 := summable_gauss_shift r (by norm_num : (0 : ℝ) < 8)
  have hsum : ∑' n : ℤ, Real.exp (-((r - n) ^ 2 / (4 * t))) ≤
      Real.exp (-(r ^ 2 / (8 * t))) * ∑' n : ℤ, Real.exp (-((r - n) ^ 2 / 8)) := by
    rw [← tsum_mul_left]
    refine hs1.tsum_le_tsum (fun n => ?_) (hs2.mul_left _)
    rw [← Real.exp_add, Real.exp_le_exp]
    have key : r ^ 2 ≤ (r - n) ^ 2 := by
      have hr' := abs_le.mp hr
      rcases lt_trichotomy n 0 with hn | hn | hn
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        nlinarith
      · simp [hn]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
    have e1 : r ^ 2 / (8 * t) ≤ (r - n) ^ 2 / (8 * t) := by gcongr
    have e2 : (r - n) ^ 2 / 8 ≤ (r - n) ^ 2 / (8 * t) := by
      gcongr
      linarith
    have e3 : (r - n) ^ 2 / (4 * t) = (r - n) ^ 2 / (8 * t) + (r - n) ^ 2 / (8 * t) := by
      field_simp
      ring
    linarith
  have hsq : 1 / Real.sqrt (4 * Real.pi * t) ≤ 1 / t := by
    have : t ≤ Real.sqrt (4 * Real.pi * t) := by
      rw [Real.le_sqrt ht.le (by positivity)]
      nlinarith [Real.pi_gt_three]
    exact one_div_le_one_div_of_le ht this
  exact mul_le_mul hsq hsum (tsum_nonneg fun n => (Real.exp_pos _).le) (by positivity)

/-- `p_t(x) = ∏ⱼ θ(t, xⱼ)` with real positive factors. -/
theorem heatKernel_eq_prod {d : ℕ} (t : Set.Ioi (0 : ℝ)) (x : Torus d) :
    heatKernel d t x = ∏ j, theta1R (t : ℝ) (x j) := by
  have h := heatKernel_eq_prod_theta1 t x
  simp_rw [theta1_eq_ofReal t.2] at h
  rw [← Complex.ofReal_prod] at h
  exact_mod_cast h

/-- Positivity of the heat kernel. -/
theorem heatKernel_pos {d : ℕ} (t : Set.Ioi (0 : ℝ)) (x : Torus d) : 0 < heatKernel d t x := by
  rw [heatKernel_eq_prod]
  exact Finset.prod_pos fun j _ => theta1R_pos t.2 _

/-- `u^d e^{-δ u}`-type bound: `(1/t)^d e^{-δ/t} ≤ d!/δ^d`. -/
theorem one_div_pow_mul_exp_le {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (d : ℕ) :
    (1 / t) ^ d * Real.exp (-(δ * (1 / t))) ≤ d.factorial / δ ^ d := by
  have h := Real.pow_div_factorial_le_exp (x := δ * (1 / t)) (by positivity) d
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [le_div_iff₀ (by positivity), Real.exp_neg]
  have he := Real.exp_pos (δ * (1 / t))
  calc (1 / t) ^ d * (Real.exp (δ * (1 / t)))⁻¹ * δ ^ d
      = (δ ^ d * (1 / t) ^ d) * (Real.exp (δ * (1 / t)))⁻¹ := by ring
    _ ≤ (Real.exp (δ * (1 / t)) * d.factorial) * (Real.exp (δ * (1 / t)))⁻¹ := by
        gcongr
    _ = d.factorial := by field_simp

/-- Off the origin, the heat kernel is bounded for small times. -/
theorem heatKernel_bdd_of_ne_zero {d : ℕ} {x : Torus d} (hx : x ≠ 0) :
    ∃ M : ℝ, ∀ t : Set.Ioi (0 : ℝ), (t : ℝ) ≤ 1 → heatKernel d t x ≤ M := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨r, hr, hr2⟩ := exists_lift (x i)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hi (by rw [← hr, AddCircle.coe_zero])
  set S0 := ∑' n : ℤ, Real.exp (-(((0 : ℝ) - n) ^ 2 / 4)) with hS0
  set B := ∑' n : ℤ, Real.exp (-((r - n) ^ 2 / 8)) with hB
  set δ := r ^ 2 / 8 with hδ
  have hδp : 0 < δ := by positivity
  have hS0p : 0 ≤ S0 := tsum_nonneg fun n => (Real.exp_pos _).le
  have hBp : 0 ≤ B := tsum_nonneg fun n => (Real.exp_pos _).le
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact i.elim0
  refine ⟨B * S0 ^ (d - 1) * (d.factorial / δ ^ d), fun t ht1 => ?_⟩
  have ht : 0 < (t : ℝ) := t.2
  set u := 1 / (t : ℝ) with hu
  have hup : 0 < u := by positivity
  rw [heatKernel_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hθi : theta1R (t : ℝ) (x i) ≤ u * (Real.exp (-(δ * u)) * B) := by
    have h := theta1R_le_offdiag ht ht1 hr2
    rw [hr] at h
    convert h using 4
    rw [hδ, hu]
    field_simp
  have hP : ∏ j ∈ Finset.univ.erase i, theta1R (t : ℝ) (x j) ≤ (S0 * u) ^ (d - 1) := by
    have : ∏ j ∈ Finset.univ.erase i, theta1R (t : ℝ) (x j) ≤
        ∏ j ∈ Finset.univ.erase i, (S0 * u) := by
      refine Finset.prod_le_prod₀ (fun j _ => (theta1R_pos ht _).le) fun j _ => ?_
      refine (theta1R_le ht _).trans ((tsum_gW_le ht ht1).trans (le_of_eq ?_))
      rw [hu, hS0]
      ring
    rwa [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin] at this
  have hpow : u ^ d = u ^ (d - 1) * u := by rw [← pow_succ, Nat.sub_add_cancel hd1]
  have hbd := one_div_pow_mul_exp_le hδp ht d
  rw [← hu] at hbd
  calc theta1R (t : ℝ) (x i) * ∏ j ∈ Finset.univ.erase i, theta1R (t : ℝ) (x j)
      ≤ u * (Real.exp (-(δ * u)) * B) * (S0 * u) ^ (d - 1) :=
        mul_le_mul hθi hP (Finset.prod_nonneg fun j _ => (theta1R_pos ht _).le) (by positivity)
    _ = B * S0 ^ (d - 1) * (u ^ d * Real.exp (-(δ * u))) := by rw [hpow]; ring
    _ ≤ B * S0 ^ (d - 1) * (d.factorial / δ ^ d) := by gcongr

end UniformLSI.Lib.Kernel
