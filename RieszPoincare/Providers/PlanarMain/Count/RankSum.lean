module

/-
Graph node `lm:count#rank-sum` (App. B, L5088–L5096): for `0 < s < 1`,
`∑_{k=1}^{N-1} (N/k)^s ≤ C_s N` with `C_s = 1/(1-s)`.
-/
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.Planar

open Finset

/-- Partial sums of `k^{-s}`: `∑_{k=1}^n k^{-s} ≤ n^{1-s}/(1-s)` for `0 ≤ s < 1`. -/
theorem sum_rpow_neg_le (s : ℝ) (hs : 0 ≤ s) (hs1 : s < 1) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℝ) ^ (-s) ≤ (n : ℝ) ^ (1 - s) / (1 - s) := by
  have h1s : 0 < 1 - s := by linarith
  induction n with
  | zero => simp [Real.zero_rpow (ne_of_gt h1s)]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    -- Bernoulli: (1 - 1/(n+1))^(1-s) ≤ 1 - (1-s)/(n+1)
    have hb := rpow_one_add_le_one_add_mul_self (s := -1 / ((n : ℝ) + 1))
      (by rw [neg_div, neg_le_neg_iff, div_le_one hn1]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
      (p := 1 - s) h1s.le (by linarith)
    have hfrac : (1 : ℝ) + -1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by
      field_simp; ring
    rw [hfrac, Real.div_rpow (by positivity) hn1.le] at hb
    have hpos : 0 < ((n : ℝ) + 1) ^ (1 - s) := Real.rpow_pos_of_pos hn1 _
    have hkey : (n : ℝ) ^ (1 - s) ≤ ((n : ℝ) + 1) ^ (1 - s) - (1 - s) * ((n : ℝ) + 1) ^ (-s) := by
      have := (div_le_iff₀ hpos).1 hb
      have he : ((n : ℝ) + 1) ^ (-s) = ((n : ℝ) + 1) ^ (1 - s) / ((n : ℝ) + 1) := by
        rw [Real.rpow_sub hn1, Real.rpow_one, Real.rpow_neg hn1.le]
        field_simp
      rw [he]
      calc (n : ℝ) ^ (1 - s) ≤ (1 + (1 - s) * (-1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) ^ (1 - s) :=
            this
        _ = _ := by field_simp; ring
    push_cast
    have h2 : (n : ℝ) ^ (1 - s) / (1 - s) ≤
        ((n : ℝ) + 1) ^ (1 - s) / (1 - s) - ((n : ℝ) + 1) ^ (-s) := by
      rw [div_le_iff₀ h1s, sub_mul, div_mul_cancel₀ _ h1s.ne']; linarith
    linarith

/-- **`lm:count#rank-sum`** (rank-sum half): for `0 < s < 1` and every `N`,
`∑_{k=1}^{N-1} (N/k)^s ≤ (1-s)⁻¹ N`. -/
theorem lm_count_rank_sum (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (N : ℕ) :
    ∑ k ∈ Icc 1 (N - 1), ((N : ℝ) / k) ^ s ≤ (1 - s)⁻¹ * N := by
  have h1s : 0 < 1 - s := by linarith
  have hsplit : ∀ k ∈ Icc 1 (N - 1), ((N : ℝ) / k) ^ s = (N : ℝ) ^ s * (k : ℝ) ^ (-s) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by
      have := (Finset.mem_Icc.1 hk).1; exact_mod_cast this
    rw [Real.div_rpow (Nat.cast_nonneg _) hk0.le, Real.rpow_neg hk0.le, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
  have hle := sum_rpow_neg_le s hs.le hs1 (N - 1)
  have hNm : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have hmono : ((N - 1 : ℕ) : ℝ) ^ (1 - s) ≤ (N : ℝ) ^ (1 - s) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hNm h1s.le
  have hNs : 0 ≤ (N : ℝ) ^ s := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc (N : ℝ) ^ s * ∑ k ∈ Icc 1 (N - 1), (k : ℝ) ^ (-s)
      ≤ (N : ℝ) ^ s * ((N : ℝ) ^ (1 - s) / (1 - s)) := by
        gcongr
        exact hle.trans (by gcongr)
    _ = (1 - s)⁻¹ * N := by
        rcases Nat.eq_zero_or_pos N with h | h
        · subst h; simp [Real.zero_rpow (ne_of_gt hs)]
        · have hN : (0 : ℝ) < N := by exact_mod_cast h
          rw [mul_div_assoc', ← Real.rpow_add hN]; simp; ring

end RieszPoincare.Providers.Planar
