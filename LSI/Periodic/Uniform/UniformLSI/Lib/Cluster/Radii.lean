module

public import Mathlib
public import UniformLSI.Lib.Cluster.Cover
public import UniformLSI.Lib.Cluster.Defs
public import UniformLSI.Lib.PosSplit.Gauss

/-!
# Radii for `prop:large-cluster-moments`

`r_K^s = 4β/(NT)`, `r_n^s = 4β/((1-a)T) (n/N)^a` (`n > K`). A label with no qualifying ball has a
row of size at most `T/2` (`noQual_rowSum_le`); the radii satisfy the growth hypothesis of
`cover_exists` with `ρ = a/s`.
-/

@[expose] public section

open Finset UniformLSI UniformLSI.Lib.PosSplit

namespace UniformLSI.Lib.Cluster

noncomputable section

/-- `∑_{m ≤ N} m^{-a} ≤ N^{1-a}/(1-a)`. -/
theorem sum_rpow_neg_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (N : ℕ) :
    ∑ n ∈ range N, ((n : ℝ) + 1) ^ (-a) ≤ (N : ℝ) ^ (1 - a) / (1 - a) := by
  induction N with
  | zero => simp [Real.zero_rpow (by linarith : (1 - a) ≠ 0)]
  | succ N ih =>
    rw [sum_range_succ]
    have hp0 : 0 ≤ 1 - a := by linarith
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have key : (1 - a) * ((N : ℝ) + 1) ^ (-a) ≤ ((N : ℝ) + 1) ^ (1 - a) - (N : ℝ) ^ (1 - a) := by
      have hb := rpow_one_add_le_one_add_mul_self (s := -1 / ((N : ℝ) + 1)) 
        (by rw [div_eq_mul_inv]; have : ((N:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
            linarith) hp0 (by linarith)
      have e1 : 1 + -1 / ((N : ℝ) + 1) = (N : ℝ) / ((N : ℝ) + 1) := by field_simp; ring
      rw [e1, Real.div_rpow (Nat.cast_nonneg N) hN1.le] at hb
      have e2 : ((N : ℝ) + 1) ^ (1 - a) = ((N : ℝ) + 1) ^ (-a) * ((N : ℝ) + 1) := by
        rw [show (1 - a) = -a + 1 by ring, Real.rpow_add hN1, Real.rpow_one]
      have hpos : 0 < ((N : ℝ) + 1) ^ (1 - a) := Real.rpow_pos_of_pos hN1 _
      rw [div_le_iff₀ hpos] at hb
      rw [e2] at hb ⊢
      have e3 : (1 + (1 - a) * (-1 / ((N : ℝ) + 1))) * (((N : ℝ) + 1) ^ (-a) * ((N : ℝ) + 1)) =
          ((N : ℝ) + 1) ^ (-a) * ((N : ℝ) + 1 - (1 - a)) := by
        field_simp; ring
      rw [e3] at hb
      nlinarith
    push_cast
    have h2 : ((N : ℝ) + 1) ^ (-a) ≤ (((N : ℝ) + 1) ^ (1 - a) - (N : ℝ) ^ (1 - a)) / (1 - a) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 - a)]; linarith
    rw [sub_div] at h2
    linarith

/-- `r_n^s`. -/
def radS (K N : ℕ) (a β T : ℝ) (n : ℕ) : ℝ :=
  if n = K then 4 * β / (N * T) else 4 * β / ((1 - a) * T) * ((n : ℝ) / N) ^ a

/-- `r_n`. -/
def rad (s : ℝ) (K N : ℕ) (a β T : ℝ) (n : ℕ) : ℝ := radS K N a β T n ^ (1 / s)

section Props

variable {s a β T : ℝ} {K N : ℕ}

theorem radS_pos (ha1 : a < 1) (hβ : 0 < β) (hT : 0 < T) (hN : 0 < N) (hK : 1 ≤ K) {n : ℕ}
    (hn : K ≤ n) : 0 < radS K N a β T n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hK hn)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold radS
  split_ifs
  · positivity
  · have : 0 < 1 - a := by linarith
    positivity

theorem rad_pos (ha1 : a < 1) (hβ : 0 < β) (hT : 0 < T) (hN : 0 < N) (hK : 1 ≤ K)
    {n : ℕ} (hn : K ≤ n) : 0 < rad s K N a β T n :=
  Real.rpow_pos_of_pos (radS_pos ha1 hβ hT hN hK hn) _

theorem rad_rpow_neg (hs : 0 < s) (ha1 : a < 1) (hβ : 0 < β) (hT : 0 < T) (hN : 0 < N)
    (hK : 1 ≤ K) {n : ℕ} (hn : K ≤ n) :
    rad s K N a β T n ^ (-s) = (radS K N a β T n)⁻¹ := by
  unfold rad
  rw [← Real.rpow_mul (radS_pos ha1 hβ hT hN hK hn).le]
  have : 1 / s * -s = -1 := by field_simp
  rw [this, Real.rpow_neg_one]

theorem radS_rat (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β) (hT : 0 < T) (hN : 0 < N)
    (hK : 1 ≤ K) {m n : ℕ} (hn : K ≤ n) (hnm : n ≤ m) :
    ((m : ℝ) / n) ^ a * radS K N a β T n ≤ radS K N a β T m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hK hn)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hK (hn.trans hnm))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1a : 0 < 1 - a := by linarith
  by_cases hnK : n = K
  · by_cases hmK : m = K
    · subst hnK; subst hmK
      simp [div_self hn0.ne', Real.one_rpow]
    · simp only [radS, hnK, hmK, ↓reduceIte]
      subst hnK
      have e1 : ((m : ℝ) / N) ^ a = ((m : ℝ) / n) ^ a * ((n : ℝ) / N) ^ a := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp
      rw [e1]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have h2 : (1 : ℝ) / N ≤ ((n : ℝ) / N) ^ a := by
        calc (1 : ℝ) / N = (1 / (N : ℝ)) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ ≤ (1 / (N : ℝ)) ^ a :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) (by
              rw [div_le_one hN0]; exact hN1) ha1.le
          _ ≤ ((n : ℝ) / N) ^ a := by
            apply Real.rpow_le_rpow (by positivity) _ ha0.le
            exact div_le_div_of_nonneg_right (by exact_mod_cast hK) hN0.le
      have hu : 0 < ((m : ℝ) / n) ^ a := by positivity
      have h3 : (1 - a) / N ≤ ((n : ℝ) / N) ^ a := by
        calc (1 - a) / N ≤ 1 / N := by
              apply div_le_div_of_nonneg_right _ hN0.le; linarith
          _ ≤ _ := h2
      calc ((m : ℝ) / n) ^ a * (4 * β / (N * T))
          = 4 * β / ((1 - a) * T) * (((m : ℝ) / n) ^ a * ((1 - a) / N)) := by
            field_simp
        _ ≤ 4 * β / ((1 - a) * T) * (((m : ℝ) / n) ^ a * ((n : ℝ) / N) ^ a) := by
            gcongr
  · have hmK : m ≠ K := by omega
    simp only [radS, hnK, hmK, ↓reduceIte]
    have : ((m : ℝ) / N) ^ a = ((m : ℝ) / n) ^ a * ((n : ℝ) / N) ^ a := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp
    rw [this]; exact le_of_eq (by ring)

theorem rad_rat (hs : 0 < s) (ha0 : 0 < a) (ha1 : a < 1) (hβ : 0 < β) (hT : 0 < T) (hN : 0 < N)
    (hK : 1 ≤ K) (m n : ℕ) (hn : K ≤ n) (hnm : n ≤ m) :
    ((m : ℝ) / n) ^ (a / s) * rad s K N a β T n ≤ rad s K N a β T m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hK hn)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hK (hn.trans hnm))
  unfold rad
  have e : ((m : ℝ) / n) ^ (a / s) = (((m : ℝ) / n) ^ a) ^ (1 / s) := by
    rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp
  rw [e, ← Real.mul_rpow (by positivity) (radS_pos ha1 hβ hT hN hK hn).le]
  exact Real.rpow_le_rpow (by have := radS_pos ha1 hβ hT hN hK hn; positivity)
    (radS_rat ha0 ha1 hβ hT hN hK hn hnm) (by positivity)

end Props

end

end UniformLSI.Lib.Cluster

end
