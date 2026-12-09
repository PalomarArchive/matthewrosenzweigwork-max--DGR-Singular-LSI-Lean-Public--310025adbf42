module

public import Mathlib
public import UniformLSI.Lib.PosSplit.Weight

/-!
# The majorant weight `w̄_R(t) = min(1, R²/t)^p`

Elementary comparison of `w_R` with `w̄_R` (both ways), monotonicity, the doubling and rescaling
inequalities, and the power-function integrals on `(0, V]` and `(c, ∞)` used for the profile.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

noncomputable section

/-- `w̄_R(t) = min(1, R²/t)^p`. -/
def wbar (p : ℕ) (R t : ℝ) : ℝ := (min 1 (R ^ 2 / t)) ^ p

section wbar

variable {p : ℕ} {R t V : ℝ}

theorem min_nonneg_aux (hR : 0 < R) (ht : 0 < t) : 0 ≤ min 1 (R ^ 2 / t) :=
  le_min zero_le_one (by positivity)

theorem wbar_nonneg (hR : 0 < R) (ht : 0 < t) : 0 ≤ wbar p R t :=
  pow_nonneg (min_nonneg_aux hR ht) _

theorem wbar_pos (hR : 0 < R) (ht : 0 < t) : 0 < wbar p R t :=
  pow_pos (lt_min one_pos (by positivity)) _

theorem wbar_le_one (hR : 0 < R) (ht : 0 < t) : wbar p R t ≤ 1 :=
  pow_le_one₀ (min_nonneg_aux hR ht) (min_le_left _ _)

theorem wbar_le_pow (hR : 0 < R) (ht : 0 < t) : wbar p R t ≤ (R ^ 2 / t) ^ p :=
  pow_le_pow_left₀ (min_nonneg_aux hR ht) (min_le_right _ _) p

theorem measurable_wbar : Measurable (wbar p R) := by
  unfold wbar
  fun_prop

theorem wR_le_wbar (hR : 0 < R) (ht : 0 < t) : wR p R t ≤ wbar p R t :=
  pow_le_pow_left₀ (one_sub_exp_nonneg (by positivity))
    (le_min (one_sub_exp_le_one _) (one_sub_exp_le_self _)) p

theorem one_sub_exp_ge (u : ℝ) (hu : 0 ≤ u) :
    (1 - Real.exp (-1)) * min 1 u ≤ 1 - Real.exp (-u) := by
  rcases le_total 1 u with h | h
  · rw [min_eq_left h, mul_one]
    have : Real.exp (-u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    linarith
  · rw [min_eq_right h]
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (by linarith : (0 : ℝ) ≤ 1 - u) hu (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
    have : -u = u * (-1) := by ring
    rw [this]
    nlinarith

theorem wbar_le_wR (hR : 0 < R) (ht : 0 < t) :
    (1 - Real.exp (-1)) ^ p * wbar p R t ≤ wR p R t := by
  unfold wbar wR
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (one_sub_exp_nonneg (by norm_num : (0 : ℝ) ≤ 1))
    (min_nonneg_aux hR ht)) (one_sub_exp_ge _ (by positivity)) p

theorem wbar_anti (hR : 0 < R) (ht : 0 < t) (h : t ≤ V) : wbar p R V ≤ wbar p R t := by
  unfold wbar
  have hV : 0 < V := lt_of_lt_of_le ht h
  refine pow_le_pow_left₀ (min_nonneg_aux hR hV) (min_le_min le_rfl ?_) p
  exact div_le_div_of_nonneg_left (by positivity) ht h

theorem wbar_le_mul (hR : 0 < R) (ht : 0 < t) (h : t ≤ V) :
    wbar p R t ≤ (V / t) ^ p * wbar p R V := by
  unfold wbar
  have hV : 0 < V := lt_of_lt_of_le ht h
  rw [← mul_pow]
  refine pow_le_pow_left₀ (min_nonneg_aux hR ht) ?_ p
  have hu : 1 ≤ V / t := by rw [le_div_iff₀ ht]; linarith
  have e : R ^ 2 / t = V / t * (R ^ 2 / V) := by field_simp
  rw [e]
  rcases le_total 1 (R ^ 2 / V) with h1 | h1
  · rw [min_eq_left h1, mul_one]
    exact (min_le_left _ _).trans hu
  · rw [min_eq_right h1]
    exact min_le_right _ _

theorem wbar_le_two_pow (hR : 0 < R) (hV : 0 < V) {K : ℝ} (hK : 1 ≤ K) :
    wbar p R V ≤ K ^ p * wbar p R (K * V) := by
  unfold wbar
  rw [← mul_pow]
  refine pow_le_pow_left₀ (min_nonneg_aux hR hV) ?_ p
  have hK0 : 0 < K := by linarith
  have e : R ^ 2 / (K * V) = (R ^ 2 / V) / K := by field_simp
  rw [e]
  rcases le_total 1 ((R ^ 2 / V) / K) with h1 | h1
  · rw [min_eq_left h1]
    have : K ≤ R ^ 2 / V := by rwa [le_div_iff₀ hK0, one_mul] at h1
    calc min 1 (R ^ 2 / V) ≤ 1 := min_le_left _ _
      _ ≤ K * 1 := by linarith
  · rw [min_eq_right h1]
    calc min 1 (R ^ 2 / V) ≤ R ^ 2 / V := min_le_right _ _
      _ = K * (R ^ 2 / V / K) := by field_simp

theorem pow_div_le_wbar (hV : 0 < V) {ε : ℝ} (hε0 : 0 ≤ ε) (hεR : ε ≤ R ^ 2)
    (hεV : ε ≤ V) : (ε / V) ^ p ≤ wbar p R V := by
  unfold wbar
  refine pow_le_pow_left₀ (by positivity) (le_min ?_ ?_) p
  · rw [div_le_one hV]; exact hεV
  · exact div_le_div_of_nonneg_right hεR hV.le

theorem wbar_eq_one_of_le (ht : 0 < t) (h : t ≤ R ^ 2) : wbar p R t = 1 := by
  unfold wbar
  rw [min_eq_left, one_pow]
  rw [le_div_iff₀ ht]; linarith

theorem wbar_eq_pow_of_ge (h : R ^ 2 ≤ V) (hV : 0 < V) :
    wbar p R V = (R ^ 2 / V) ^ p := by
  unfold wbar
  rw [min_eq_right]
  rw [div_le_one hV]; exact h

end wbar

/-! ### power-function integrals -/

theorem integrableOn_Ioc_rpow {γ : ℝ} (hγ : -1 < γ) (V : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ γ) (Set.Ioc 0 V) := by
  rcases le_total 0 V with hV | hV
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hV).mp
      (intervalIntegral.intervalIntegrable_rpow' hγ)
  · rw [Set.Ioc_eq_empty (by linarith : ¬ (0 < V))]
    exact integrableOn_empty

theorem integral_Ioc_rpow {γ : ℝ} (hγ : -1 < γ) {V : ℝ} (hV : 0 < V) :
    ∫ t in Set.Ioc 0 V, t ^ γ = V ^ (γ + 1) / (γ + 1) := by
  rw [← intervalIntegral.integral_of_le hV.le, integral_rpow (Or.inl hγ),
    Real.zero_rpow (by linarith)]
  ring

theorem rpow_mul_pow_div {t : ℝ} (ht : 0 < t) (γ R : ℝ) (p : ℕ) :
    t ^ γ * (R ^ 2 / t) ^ p = (R ^ 2) ^ p * t ^ (γ - p) := by
  rw [div_pow, Real.rpow_sub ht, Real.rpow_natCast]
  have : t ^ p ≠ 0 := by positivity
  field_simp

end

end UniformLSI.Lib.PosSplit
