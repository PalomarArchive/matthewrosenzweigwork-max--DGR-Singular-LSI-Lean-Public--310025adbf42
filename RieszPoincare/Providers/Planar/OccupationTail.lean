module

/-
Combinatorial core of `prop:periodic-bulk#occupation-tail` (App. A, L4370–L4390):
`binom(N,k) (D₀ r^d)^k ≤ (e N D₀ r^d / k)^k ≤ (e D₀ r^{d-u} / K)^k` once `k ≥ K N r^u`.
-/
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.Planar

open Nat

theorem choose_mul_pow_le (N k : ℕ) (hk : 0 < k) (y : ℝ) (hy : 0 ≤ y) :
    (N.choose k : ℝ) * y ^ k ≤ (Real.exp 1 * N * y / k) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / k ! := Nat.choose_le_pow_div k N
  -- `k^k / k! ≤ e^k`
  have h2 : (k : ℝ) ^ k / k ! ≤ Real.exp k := Real.pow_div_factorial_le_exp (k : ℝ) hkpos.le k
  have h3 : (1 : ℝ) / k ! ≤ Real.exp 1 ^ k / (k : ℝ) ^ k := by
    rw [← Real.exp_nat_mul, mul_one, div_le_div_iff₀ hfac (by positivity), one_mul]
    rw [div_le_iff₀ hfac] at h2; linarith
  calc (N.choose k : ℝ) * y ^ k ≤ (N : ℝ) ^ k / k ! * y ^ k :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((N : ℝ) * y) ^ k * (1 / k !) := by rw [mul_pow]; ring
    _ ≤ ((N : ℝ) * y) ^ k * (Real.exp 1 ^ k / (k : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (Real.exp 1 * N * y / k) ^ k := by rw [div_pow, mul_pow, mul_pow]; ring

/-- **Occupation tail, one cube** (combinatorial form): if `k ≥ K N r^u` with `K > 0`, `r > 0`,
then `binom(N,k) (D₀ r^d)^k ≤ (e D₀ r^{d-u} / K)^k`. -/
theorem occupation_tail_binomial (N k : ℕ) (hk : 0 < k) (D₀ r d u K : ℝ) (hD : 0 ≤ D₀)
    (hr : 0 < r) (hK : 0 < K) (hkK : K * N * r ^ u ≤ k) :
    (N.choose k : ℝ) * (D₀ * r ^ d) ^ k ≤ (Real.exp 1 * D₀ * r ^ (d - u) / K) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine (choose_mul_pow_le N k hk _ (by positivity)).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  have hru : 0 < r ^ u := Real.rpow_pos_of_pos hr u
  have hsplit : r ^ d = r ^ (d - u) * r ^ u := by rw [← Real.rpow_add hr]; ring_nf
  rw [hsplit, div_le_div_iff₀ hkpos hK]
  have hA : 0 ≤ Real.exp 1 * D₀ * r ^ (d - u) := by positivity
  calc Real.exp 1 * N * (D₀ * (r ^ (d - u) * r ^ u)) * K
      = (Real.exp 1 * D₀ * r ^ (d - u)) * (K * N * r ^ u) := by ring
    _ ≤ (Real.exp 1 * D₀ * r ^ (d - u)) * k := mul_le_mul_of_nonneg_left hkK hA

end RieszPoincare.Providers.Planar
