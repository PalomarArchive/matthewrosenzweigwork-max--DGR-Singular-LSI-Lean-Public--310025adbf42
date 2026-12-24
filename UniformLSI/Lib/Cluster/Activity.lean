module

public import Mathlib
public import UniformLSI.Lib.Cluster.Radii

/-!
# The activity sum for `prop:large-cluster-moments`

With `r_n` as in `Radii`, `v_n = (2 (2 r_n))^d` and `λ > 0`, for `T` large (depending only on
`d, s, a, B, λ`), uniformly in `N ≥ K` and `0 < β ≤ B`:
`∑_{n=K}^N C(N,n) λ^n v_n^{n-1} ≤ C(d,s,K,a,B,λ)`.
-/

@[expose] public section

open Finset

namespace UniformLSI.Lib.Cluster

noncomputable section

section Activity

variable {d K N : ℕ} {s a β B T lam : ℝ}

theorem v_eq (ha1 : a < 1) (hβ : 0 < β) (hT : 0 < T) (hN : 0 < N) (hK : 1 ≤ K) {n : ℕ}
    (hn : K ≤ n) :
    (2 * (2 * rad s K N a β T n)) ^ d = 4 ^ d * (radS K N a β T n) ^ ((d : ℝ) / s) := by
  have hR := radS_pos ha1 hβ hT hN hK hn
  have e1 : (2 * (2 * rad s K N a β T n)) = 4 * rad s K N a β T n := by ring
  rw [e1, mul_pow]
  congr 1
  unfold rad
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
  congr 1
  ring

/-- The term of index `n > K` of the activity sum. -/
theorem term_gt (hs : 0 < s) (ha0 : 0 < a) (ha1 : a < 1)
    (hθ : 1 ≤ (a * d / s - 1) * K) (hβ : 0 < β) (hβB : β ≤ B) (hT : 0 < T)
    (hlam : 0 ≤ lam) (hN : 0 < N) (hK : 1 ≤ K) {n : ℕ} (hKn : K < n) (hnN : n ≤ N) :
    (N.choose n : ℝ) * (lam ^ n * ((2 * (2 * rad s K N a β T n)) ^ d) ^ (n - 1)) ≤
      (Real.exp 1 * lam) ^ n *
        (4 ^ d * (4 * B / ((1 - a) * T)) ^ ((d : ℝ) / s)) ^ (n - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hK hKn.le)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1a : 0 < 1 - a := by linarith
  have hB : 0 < B := lt_of_lt_of_le hβ hβB
  set w : ℝ := (n : ℝ) / N with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := by rw [hw, div_le_one hN0]; exact_mod_cast hnN
  set D : ℝ := (d : ℝ) / s with hD
  have hD0 : 0 ≤ D := by positivity
  set θ : ℝ := a * D with hθdef
  have hθ' : 1 ≤ (θ - 1) * K := by
    have : a * d / s = θ := by rw [hθdef, hD]; ring
    rwa [this] at hθ
  have hθ1 : 1 ≤ θ := by
    by_contra h
    push Not at h
    have : (θ - 1) * K < 0 := mul_neg_of_neg_of_pos (by linarith) (by exact_mod_cast (lt_of_lt_of_le one_pos hK))
    linarith
  have hnK : n ≠ K := hKn.ne'
  have hRn : radS K N a β T n = 4 * β / ((1 - a) * T) * w ^ a := by
    simp only [radS, hnK, ↓reduceIte, hw]
  have hv : (2 * (2 * rad s K N a β T n)) ^ d ≤
      (4 ^ d * (4 * B / ((1 - a) * T)) ^ D) * w ^ θ := by
    rw [v_eq ha1 hβ hT hN hK hKn.le, hRn, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hw0.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)
    apply Real.rpow_le_rpow (by positivity) _ hD0
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hn1 : 1 ≤ n := by omega
  have hrp := rad_pos (s := s) ha1 hβ hT hN hK hKn.le
  have hvn : ((2 * (2 * rad s K N a β T n)) ^ d) ^ (n - 1) ≤
      (4 ^ d * (4 * B / ((1 - a) * T)) ^ D) ^ (n - 1) * w ^ n := by
    calc _ ≤ ((4 ^ d * (4 * B / ((1 - a) * T)) ^ D) * w ^ θ) ^ (n - 1) :=
          pow_le_pow_left₀ (by positivity) hv _
      _ = (4 ^ d * (4 * B / ((1 - a) * T)) ^ D) ^ (n - 1) * (w ^ θ) ^ (n - 1) := mul_pow _ _ _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_natCast, ← Real.rpow_mul hw0.le, ← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_ge hw0 hw1
          rw [Nat.cast_sub hn1]
          have hKn' : (K : ℝ) + 1 ≤ n := by exact_mod_cast hKn
          push_cast
          nlinarith
  have hch : (N.choose n : ℝ) * w ^ n ≤ (Real.exp 1) ^ n := by
    have h1 := Nat.choose_le_pow_div (α := ℝ) n N
    have h2 := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hn0.le n
    have h3 : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
      rw [← Real.exp_nat_mul, mul_one]
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    calc (N.choose n : ℝ) * w ^ n ≤ ((N : ℝ) ^ n / n.factorial) * w ^ n :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (n : ℝ) ^ n / n.factorial := by
          rw [hw, div_pow]; field_simp
      _ ≤ _ := by rw [← h3]; exact h2
  calc (N.choose n : ℝ) * (lam ^ n * ((2 * (2 * rad s K N a β T n)) ^ d) ^ (n - 1))
      ≤ (N.choose n : ℝ) * (lam ^ n * ((4 ^ d * (4 * B / ((1 - a) * T)) ^ D) ^ (n - 1) * w ^ n)) := by
        gcongr
    _ = ((N.choose n : ℝ) * w ^ n) * (lam ^ n * (4 ^ d * (4 * B / ((1 - a) * T)) ^ D) ^ (n - 1)) := by
        ring
    _ ≤ (Real.exp 1) ^ n * (lam ^ n * (4 ^ d * (4 * B / ((1 - a) * T)) ^ D) ^ (n - 1)) :=
        mul_le_mul_of_nonneg_right hch (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The term of index `K` of the activity sum. -/
theorem term_K (ha1 : a < 1) (hKd : 1 ≤ ((d : ℝ) / s - 1) * ((K : ℝ) - 1))
    (hβ : 0 < β) (hβB : β ≤ B) (hT : 1 ≤ T) (hlam : 0 ≤ lam) (hN : 0 < N) (hK : 2 ≤ K) :
    (N.choose K : ℝ) * (lam ^ K * ((2 * (2 * rad s K N a β T K)) ^ d) ^ (K - 1)) ≤
      lam ^ K * (4 ^ d * (4 * B) ^ ((d : ℝ) / s)) ^ (K - 1) := by
  have hT0 : 0 < T := by linarith
  have hK1 : 1 ≤ K := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set D : ℝ := (d : ℝ) / s with hD
  have hDd : 1 ≤ (D - 1) * ((K : ℝ) - 1) := hKd
  have hD1 : 1 ≤ D := by
    by_contra h
    push Not at h
    have hK' : (1 : ℝ) ≤ (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    nlinarith
  have hRK : radS K N a β T K = 4 * β / T / N := by
    simp only [radS, ↓reduceIte]; field_simp
  have hv : (2 * (2 * rad s K N a β T K)) ^ d = 4 ^ d * ((4 * β / T) ^ D / (N : ℝ) ^ D) := by
    rw [v_eq ha1 hβ hT0 hN hK1 le_rfl, hRK, Real.div_rpow (by positivity) hN0.le]
  have hbr : (N : ℝ) ^ K ≤ ((N : ℝ) ^ D) ^ (K - 1) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ D) (K - 1), ← Real.rpow_mul hN0.le,
      ← Real.rpow_natCast (N : ℝ) K]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    rw [Nat.cast_sub hK1]
    push_cast
    nlinarith
  have hch : (N.choose K : ℝ) ≤ (N : ℝ) ^ K := by
    have h1 := Nat.choose_le_pow_div (α := ℝ) K N
    have hfac : (1 : ℝ) ≤ (K.factorial : ℝ) := by exact_mod_cast K.factorial_pos
    exact h1.trans (div_le_self (by positivity) hfac)
  have hNy : (0 : ℝ) < ((N : ℝ) ^ D) ^ (K - 1) := by positivity
  set X : ℝ := (4 ^ d * (4 * β / T) ^ D) ^ (K - 1) with hX
  have hX0 : 0 ≤ X := by positivity
  have hXB : X ≤ (4 ^ d * (4 * B) ^ D) ^ (K - 1) := by
    apply pow_le_pow_left₀ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    calc 4 * β / T ≤ 4 * β := div_le_self (by positivity) hT
      _ ≤ 4 * B := by linarith
  have hVn : ((2 * (2 * rad s K N a β T K)) ^ d) ^ (K - 1) = X / ((N : ℝ) ^ D) ^ (K - 1) := by
    rw [hv, hX, ← div_pow]
    congr 1
    field_simp
  calc (N.choose K : ℝ) * (lam ^ K * ((2 * (2 * rad s K N a β T K)) ^ d) ^ (K - 1))
      ≤ (N : ℝ) ^ K * (lam ^ K * (X / ((N : ℝ) ^ D) ^ (K - 1))) := by
        rw [hVn]; gcongr
    _ = lam ^ K * ((N : ℝ) ^ K / ((N : ℝ) ^ D) ^ (K - 1) * X) := by
        field_simp
    _ ≤ lam ^ K * (1 * X) := by
        gcongr
        rw [div_le_one hNy]; exact hbr
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hXB (by positivity)

theorem gamma_small (hs : 0 < s) (hd : 0 < d) (ha1 : a < 1) (hB : 0 < B) (hlam : 0 < lam)
    (hT : 4 * B / (1 - a) * (2 * Real.exp 1 * lam * 4 ^ d) ^ (s / d) ≤ T) (hT0 : 0 < T) :
    Real.exp 1 * lam * (4 ^ d * (4 * B / ((1 - a) * T)) ^ ((d : ℝ) / s)) ≤ 1 / 2 := by
  have h1a : 0 < 1 - a := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set Q : ℝ := 2 * Real.exp 1 * lam * 4 ^ d with hQ
  have hQ0 : 0 < Q := by positivity
  set c : ℝ := 4 * B / (1 - a) with hc
  have hc0 : 0 < c := by positivity
  have h1 : 4 * B / ((1 - a) * T) ≤ Q ^ (-(s / d)) := by
    have e : 4 * B / ((1 - a) * T) = c / T := by rw [hc]; field_simp
    rw [e, div_le_iff₀ hT0]
    have h2 : c ≤ Q ^ (-(s / d)) * (c * Q ^ (s / d)) := by
      rw [← mul_assoc, mul_comm (Q ^ (-(s / d))) c, mul_assoc, ← Real.rpow_add hQ0]
      simp
    exact h2.trans (mul_le_mul_of_nonneg_left hT (by positivity))
  have h2 : (4 * B / ((1 - a) * T)) ^ ((d : ℝ) / s) ≤ Q⁻¹ := by
    calc _ ≤ (Q ^ (-(s / d))) ^ ((d : ℝ) / s) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = Q⁻¹ := by
          rw [← Real.rpow_mul hQ0.le, ← Real.rpow_neg_one]
          congr 1
          field_simp
  calc Real.exp 1 * lam * (4 ^ d * (4 * B / ((1 - a) * T)) ^ ((d : ℝ) / s))
      ≤ Real.exp 1 * lam * (4 ^ d * Q⁻¹) := by gcongr
    _ = 1 / 2 := by
        rw [hQ]; field_simp

/-- Threshold on `T`. -/
def actT (d : ℕ) (s a B lam : ℝ) : ℝ :=
  max 1 (4 * B / (1 - a) * (2 * Real.exp 1 * lam * 4 ^ d) ^ (s / d))

/-- Bound on the activity sum. -/
def actC (d K : ℕ) (s B lam : ℝ) : ℝ :=
  lam ^ K * (4 ^ d * (4 * B) ^ ((d : ℝ) / s)) ^ (K - 1) + 4 * Real.exp 1 * lam

theorem activity_le (hs : 0 < s) (hd : 0 < d) (ha0 : 0 < a) (ha1 : a < 1)
    (hθ : 1 ≤ (a * d / s - 1) * K) (hKd : 1 ≤ ((d : ℝ) / s - 1) * ((K : ℝ) - 1))
    (hK : 2 ≤ K) (hKN : K ≤ N) (hβ : 0 < β) (hβB : β ≤ B) (hlam : 0 < lam)
    (hT : actT d s a B lam ≤ T) :
    ∑ n ∈ Finset.Icc K N, (N.choose n : ℝ) *
        (lam ^ n * ((2 * (2 * rad s K N a β T n)) ^ d) ^ (n - 1)) ≤ actC d K s B lam := by
  have hB : 0 < B := lt_of_lt_of_le hβ hβB
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hN : 0 < N := by omega
  have hK1 : 1 ≤ K := by omega
  have hgs := gamma_small hs hd ha1 hB hlam ((le_max_right _ _).trans hT) hT0
  set γ0 : ℝ := 4 ^ d * (4 * B / ((1 - a) * T)) ^ ((d : ℝ) / s) with hγ0
  have hγ00 : 0 ≤ γ0 := by positivity
  rw [Finset.Icc_eq_cons_Ioc hKN, Finset.sum_cons]
  have hK' := term_K (s := s) ha1 hKd hβ hβB hT1 hlam.le hN hK
  have hrest : ∑ n ∈ Finset.Ioc K N, (N.choose n : ℝ) *
        (lam ^ n * ((2 * (2 * rad s K N a β T n)) ^ d) ^ (n - 1)) ≤ 4 * Real.exp 1 * lam := by
    have hterm : ∀ n ∈ Finset.Ioc K N, (N.choose n : ℝ) *
        (lam ^ n * ((2 * (2 * rad s K N a β T n)) ^ d) ^ (n - 1)) ≤
        2 * Real.exp 1 * lam * (1 / 2) ^ n := by
      intro n hn
      obtain ⟨hKn, hnN⟩ := Finset.mem_Ioc.1 hn
      refine (term_gt hs ha0 ha1 hθ hβ hβB hT0 hlam.le hN hK1 hKn hnN).trans ?_
      have hn1 : 1 ≤ n := by omega
      have e : (Real.exp 1 * lam) ^ n * γ0 ^ (n - 1) =
          Real.exp 1 * lam * (Real.exp 1 * lam * γ0) ^ (n - 1) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel, mul_pow, pow_succ]
        ring
      rw [e]
      have h2 : (Real.exp 1 * lam * γ0) ^ (n - 1) ≤ (1 / 2) ^ (n - 1) :=
        pow_le_pow_left₀ (by positivity) hgs _
      have e2 : (1 / 2 : ℝ) ^ n = (1 / 2) ^ (n - 1) * (1 / 2) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp [pow_succ]
      rw [e2]
      have h3 : 0 ≤ Real.exp 1 * lam := by positivity
      calc Real.exp 1 * lam * (Real.exp 1 * lam * γ0) ^ (n - 1)
          ≤ Real.exp 1 * lam * (1 / 2) ^ (n - 1) := mul_le_mul_of_nonneg_left h2 h3
        _ = 2 * Real.exp 1 * lam * ((1 / 2) ^ (n - 1) * (1 / 2)) := by ring
    calc _ ≤ ∑ n ∈ Finset.Ioc K N, 2 * Real.exp 1 * lam * (1 / 2) ^ n := Finset.sum_le_sum hterm
      _ = 2 * Real.exp 1 * lam * ∑ n ∈ Finset.Ioc K N, (1 / 2 : ℝ) ^ n := by rw [Finset.mul_sum]
      _ ≤ 2 * Real.exp 1 * lam * ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro n hn
          rw [Finset.mem_range]
          have := (Finset.mem_Ioc.1 hn).2
          omega
      _ ≤ 2 * Real.exp 1 * lam * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
      _ = 4 * Real.exp 1 * lam := by ring
  unfold actC
  linarith

end Activity

end

end UniformLSI.Lib.Cluster

end
