module

public import RieszPoincare.Providers.SmoothCase.MPBandFar.PairBound

@[expose] public section

set_option autoImplicit false

/-!
# Shell sums of pair distances around one label (source L939–L941, L1112–L1145)

For a fixed label `i`, with `ρ_k = ρ_{ik}` the torus distance and `r = 2^{-j}`:
* `count_le` — ball populations `#{k : ρ_k < v} ≤ C L_X N v^u` for `v ≥ c r`
  (from `card_ball_le_Lx`, `eq:middle#cube-population-bounds`);
* `dyadic_sum` — the dyadic shell decomposition `ρ ∈ [2^n a, 2^{n+1} a)`;
* `dec_sum` — `∑_{ρ_k ≥ a} ρ_k^{-p} ≤ C L_X N a^{u-p}` for `p > u` (convergent shells);
* `inc_sum` — `∑_{a ≤ ρ_k ≤ b} ρ_k^{-p} ≤ C L_X N b^{u-p}` for `0 ≤ p < u`.
-/

open Finset Real

namespace RieszPoincare.Providers.SmoothCase.MPBandFar

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d N : ℕ}

lemma norm_sub_le_pairRho (X : Configuration d N) (i k : Fin N) :
    ‖X k - X i‖ ≤ pairRho X i k := by
  rw [norm_sub_rev]
  refine (norm_le_tnorm _).trans ?_
  have := tnorm_proj_le (shortLift d (X i - X k))
  rwa [torusProj_shortLift] at this

lemma pairRho_comm (X : Configuration d N) (i k : Fin N) : pairRho X i k = pairRho X k i := by
  unfold pairRho; rw [← torusDist_eq, ← torusDist_eq, torusDist_comm]

lemma pairRho_le_sqrt (X : Configuration d N) (i k : Fin N) : pairRho X i k ≤ √(d : ℝ) := by
  unfold pairRho; rw [← torusDist_eq]; exact torusDist_le_sqrt _ _

lemma pairRho_nonneg (X : Configuration d N) (i k : Fin N) : 0 ≤ pairRho X i k := norm_nonneg _

/-- Ball populations around a label. -/
lemma count_le {u : ℝ} (hu : 0 ≤ u) (j : ℕ) (X : Configuration d N) (i : Fin N) {c v : ℝ}
    (hc : 0 < c) (hv : c * ((2 : ℝ) ^ j)⁻¹ ≤ v) :
    (((univ.filter fun k => pairRho X i k < v).card : ℕ) : ℝ) ≤
      9 ^ d * 2 ^ u * (1 + c⁻¹) ^ u * Lx d u j X * N * v ^ u := by
  have hr0 : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  set v' : ℝ := v * (1 + c⁻¹) with hv'
  have hrv : ((2 : ℝ) ^ j)⁻¹ ≤ v' := by
    have h1 : ((2 : ℝ) ^ j)⁻¹ ≤ v * c⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hc]; linarith
    have h2 : v * c⁻¹ ≤ v' := by
      rw [hv']; nlinarith
    linarith
  have hvv : v ≤ v' := by rw [hv']; have : 0 ≤ v * c⁻¹ := by positivity
                          nlinarith
  have hsub : (univ.filter fun k => pairRho X i k < v) ⊆
      (univ.filter fun l => ‖X l - X i‖ < v') := fun k hk => by
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact lt_of_le_of_lt (norm_sub_le_pairRho X i k) (hk.trans_le hvv)
  have hb := card_ball_le_Lx (u := u) hu (j := j) X (X i) hrv
  have hc1 : (((univ.filter fun k => pairRho X i k < v).card : ℕ) : ℝ) ≤
      ((univ.filter fun l => ‖X l - X i‖ < v').card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have hpow : v' ^ u = v ^ u * (1 + c⁻¹) ^ u := by
    rw [hv', Real.mul_rpow hv0.le (by positivity)]
  rw [hpow] at hb
  calc _ ≤ _ := hc1
    _ ≤ _ := hb
    _ = _ := by ring

lemma geom_term (n : ℕ) {a u p : ℝ} (ha : 0 < a) :
    (((2 : ℝ) ^ n)⁻¹) ^ p * (2 ^ (n + 1) * a) ^ u = 2 ^ u * a ^ u * ((2 : ℝ) ^ (u - p)) ^ n := by
  have e1 : ((2 : ℝ) ^ n) ^ u = (2 : ℝ) ^ ((n : ℝ) * u) :=
    (Real.rpow_natCast_mul (by norm_num) n u).symm
  have e2 : ((2 : ℝ) ^ n) ^ p = (2 : ℝ) ^ ((n : ℝ) * p) :=
    (Real.rpow_natCast_mul (by norm_num) n p).symm
  have e3 : ((2 : ℝ) ^ (u - p)) ^ n = (2 : ℝ) ^ ((n : ℝ) * u) / (2 : ℝ) ^ ((n : ℝ) * p) := by
    rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_sub (by norm_num)]
    congr 1; ring
  rw [Real.inv_rpow (by positivity), e2, Real.mul_rpow (by positivity) ha.le, pow_succ,
    Real.mul_rpow (by positivity) (by norm_num), e1, e3]
  have : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * p) := by positivity
  field_simp

/-- Dyadic shells `[2^n a, 2^{n+1} a)`, `n < M`. -/
lemma dyadic_sum {u : ℝ} (hu : 0 ≤ u) (j : ℕ) (X : Configuration d N) (i : Fin N) {c a p : ℝ}
    (hc : 0 < c) (ha : c * ((2 : ℝ) ^ j)⁻¹ ≤ a) (hp : 0 ≤ p) (M : ℕ) :
    ∑ k, (if a ≤ pairRho X i k ∧ pairRho X i k < 2 ^ M * a then pairRho X i k ^ (-p) else 0) ≤
      9 ^ d * 2 ^ u * (1 + c⁻¹) ^ u * Lx d u j X * N * 2 ^ u * a ^ (u - p) *
        ∑ n ∈ range M, ((2 : ℝ) ^ (u - p)) ^ n := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  set Cc : ℝ := 9 ^ d * 2 ^ u * (1 + c⁻¹) ^ u * Lx d u j X * N with hCc
  have hL : 0 ≤ Lx d u j X := zero_le_one.trans (one_le_Lx u j X)
  have hpt : ∀ k, (if a ≤ pairRho X i k ∧ pairRho X i k < 2 ^ M * a then
      pairRho X i k ^ (-p) else 0) ≤ a ^ (-p) * ∑ n ∈ range M,
        (if pairRho X i k < 2 ^ (n + 1) * a then (((2 : ℝ) ^ n)⁻¹) ^ p else 0) := by
    intro k
    split_ifs with h
    · have hρ0 : 0 < pairRho X i k := ha0.trans_le h.1
      have hsh := shell_pointwise ha0 h.1 hp h.2
      have e : pairRho X i k ^ (-p) = a ^ (-p) * (a / pairRho X i k) ^ p := by
        rw [Real.div_rpow ha0.le hρ0.le, Real.rpow_neg ha0.le, Real.rpow_neg hρ0.le]
        have : 0 < a ^ p := by positivity
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hsh (by positivity)
    · refine mul_nonneg (by positivity) (sum_nonneg fun n _ => ?_)
      split_ifs <;> positivity
  have hcount : ∀ n : ℕ, ∑ k, (if pairRho X i k < 2 ^ (n + 1) * a then
      (((2 : ℝ) ^ n)⁻¹) ^ p else 0) ≤ (((2 : ℝ) ^ n)⁻¹) ^ p * (Cc * (2 ^ (n + 1) * a) ^ u) := by
    intro n
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hv : c * ((2 : ℝ) ^ j)⁻¹ ≤ 2 ^ (n + 1) * a :=
      ha.trans (le_mul_of_one_le_left ha0.le (one_le_pow₀ (by norm_num)))
    have := count_le hu j X i hc hv
    rw [hCc]; exact this
  calc _ ≤ ∑ k, a ^ (-p) * ∑ n ∈ range M,
        (if pairRho X i k < 2 ^ (n + 1) * a then (((2 : ℝ) ^ n)⁻¹) ^ p else 0) :=
        sum_le_sum fun k _ => hpt k
    _ = a ^ (-p) * ∑ n ∈ range M, ∑ k,
        (if pairRho X i k < 2 ^ (n + 1) * a then (((2 : ℝ) ^ n)⁻¹) ^ p else 0) := by
        rw [← mul_sum, sum_comm]
    _ ≤ a ^ (-p) * ∑ n ∈ range M, (((2 : ℝ) ^ n)⁻¹) ^ p * (Cc * (2 ^ (n + 1) * a) ^ u) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => hcount n) (by positivity)
    _ = a ^ (-p) * ∑ n ∈ range M, Cc * (2 ^ u * a ^ u * ((2 : ℝ) ^ (u - p)) ^ n) := by
        congr 1
        refine sum_congr rfl fun n _ => ?_
        rw [← geom_term n ha0]; ring
    _ = Cc * 2 ^ u * (a ^ (-p) * a ^ u) * ∑ n ∈ range M, ((2 : ℝ) ^ (u - p)) ^ n := by
        rw [← mul_sum, ← mul_sum]; ring
    _ = _ := by
        rw [← Real.rpow_add ha0, show -p + u = u - p by ring]

/-- Convergent shells: `∑_{ρ_k ≥ a} ρ_k^{-p} ≤ C L_X N a^{u-p}` for `p > u`. -/
lemma dec_sum {u : ℝ} (hu : 0 ≤ u) (j : ℕ) (X : Configuration d N) (i : Fin N) {c a p : ℝ}
    (hc : 0 < c) (ha : c * ((2 : ℝ) ^ j)⁻¹ ≤ a) (hpu : u < p) :
    ∑ k, (if a ≤ pairRho X i k then pairRho X i k ^ (-p) else 0) ≤
      9 ^ d * 2 ^ u * (1 + c⁻¹) ^ u * 2 ^ u / (1 - (2 : ℝ) ^ (u - p)) *
        Lx d u j X * N * a ^ (u - p) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hp : 0 ≤ p := by linarith
  set q : ℝ := (2 : ℝ) ^ (u - p) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (√(d : ℝ) / a) (by norm_num : (1 : ℝ) < 2)
  have hMa : √(d : ℝ) < 2 ^ M * a := by rwa [div_lt_iff₀ ha0] at hM
  have hrw : ∀ k, (if a ≤ pairRho X i k then pairRho X i k ^ (-p) else 0) =
      (if a ≤ pairRho X i k ∧ pairRho X i k < 2 ^ M * a then pairRho X i k ^ (-p) else 0) := by
    intro k
    have : pairRho X i k < 2 ^ M * a := (pairRho_le_sqrt X i k).trans_lt hMa
    simp [this]
  simp_rw [hrw]
  refine (dyadic_sum hu j X i hc ha hp M).trans ?_
  have hgs : ∑ n ∈ range M, q ^ n ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq1.ne M]
    have e : (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) := by
      rw [← neg_sub 1 (q ^ M), ← neg_sub 1 q, neg_div_neg_eq]
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le M]) (by linarith)
  have hL : 0 ≤ Lx d u j X := zero_le_one.trans (one_le_Lx u j X)
  have h0 : 0 ≤ 9 ^ d * 2 ^ u * (1 + c⁻¹) ^ u * Lx d u j X * N * 2 ^ u * a ^ (u - p) := by
    positivity
  calc _ ≤ 9 ^ d * 2 ^ u * (1 + c⁻¹) ^ u * Lx d u j X * N * 2 ^ u * a ^ (u - p) *
        (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgs h0
    _ = _ := by ring

/-- Divergent shells cut at `b`: `∑_{a ≤ ρ_k ≤ b} ρ_k^{-p} ≤ C L_X N b^{u-p}` for `p < u`. -/
lemma inc_sum {u : ℝ} (hu : 0 ≤ u) (j : ℕ) (X : Configuration d N) (i : Fin N) {c a p b : ℝ}
    (hc : 0 < c) (ha : c * ((2 : ℝ) ^ j)⁻¹ ≤ a) (hp : 0 ≤ p) (hpu : p < u) (hb : 0 ≤ b) :
    ∑ k, (if a ≤ pairRho X i k ∧ pairRho X i k ≤ b then pairRho X i k ^ (-p) else 0) ≤
      9 ^ d * 2 ^ u * (1 + c⁻¹) ^ u * 2 ^ u *
        ((2 : ℝ) ^ (u - p) / ((2 : ℝ) ^ (u - p) - 1)) * Lx d u j X * N * b ^ (u - p) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  set q : ℝ := (2 : ℝ) ^ (u - p) with hq
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) (by linarith)
  have hL : 0 ≤ Lx d u j X := zero_le_one.trans (one_le_Lx u j X)
  have hRHS : 0 ≤ 9 ^ d * 2 ^ u * (1 + c⁻¹) ^ u * 2 ^ u * (q / (q - 1)) * Lx d u j X * N *
      b ^ (u - p) := by
    have : 0 < q - 1 := by linarith
    positivity
  by_cases hab : b < a
  · refine le_trans (le_of_eq (sum_eq_zero fun k _ => ?_)) hRHS
    rw [if_neg]; intro h; linarith [h.1, h.2]
  rw [not_lt] at hab
  classical
  have hex : ∃ M : ℕ, b < 2 ^ M * a := by
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (b / a) (by norm_num : (1 : ℝ) < 2)
    exact ⟨M, by rwa [div_lt_iff₀ ha0] at hM⟩
  set M := Nat.find hex with hMdef
  have hM : b < 2 ^ M * a := Nat.find_spec hex
  have hM0 : M ≠ 0 := by
    intro h0; rw [h0, pow_zero, one_mul] at hM; linarith
  obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hlow : 2 ^ M' * a ≤ b := by
    have := Nat.find_min hex (show M' < M by omega)
    exact not_lt.1 this
  have hmono : ∀ k, (if a ≤ pairRho X i k ∧ pairRho X i k ≤ b then pairRho X i k ^ (-p) else 0)
      ≤ (if a ≤ pairRho X i k ∧ pairRho X i k < 2 ^ M * a then pairRho X i k ^ (-p) else 0) := by
    intro k
    by_cases h : a ≤ pairRho X i k ∧ pairRho X i k ≤ b
    · rw [if_pos h, if_pos ⟨h.1, h.2.trans_lt hM⟩]
    · rw [if_neg h]; split_ifs
      · exact Real.rpow_nonneg (pairRho_nonneg X i k) _
      · exact le_rfl
  refine (sum_le_sum fun k _ => hmono k).trans ((dyadic_sum hu j X i hc ha hp M).trans ?_)
  have hgs : ∑ n ∈ range M, q ^ n ≤ q ^ M / (q - 1) := by
    rw [geom_sum_eq hq1.ne' M]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hqM : a ^ (u - p) * q ^ M = (2 ^ M * a) ^ (u - p) := by
    rw [hq, ← Real.rpow_mul_natCast (by norm_num), Real.mul_rpow (by positivity) ha0.le,
      ← Real.rpow_natCast_mul (by norm_num)]
    ring_nf
  have h2b : (2 ^ M * a) ^ (u - p) ≤ q * b ^ (u - p) := by
    have e : (2 : ℝ) ^ M * a = 2 * (2 ^ M' * a) := by rw [hM', pow_succ]; ring
    rw [e, Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlow (by linarith))
      (by positivity)
  have hq0 : 0 < q - 1 := by linarith
  have h0 : 0 ≤ 9 ^ d * 2 ^ u * (1 + c⁻¹) ^ u * Lx d u j X * N * 2 ^ u := by positivity
  calc 9 ^ d * 2 ^ u * (1 + c⁻¹) ^ u * Lx d u j X * N * 2 ^ u * a ^ (u - p) *
        ∑ n ∈ range M, q ^ n
      ≤ 9 ^ d * 2 ^ u * (1 + c⁻¹) ^ u * Lx d u j X * N * 2 ^ u * a ^ (u - p) *
          (q ^ M / (q - 1)) := mul_le_mul_of_nonneg_left hgs (by positivity)
    _ = 9 ^ d * 2 ^ u * (1 + c⁻¹) ^ u * Lx d u j X * N * 2 ^ u * (a ^ (u - p) * q ^ M) /
          (q - 1) := by ring
    _ ≤ 9 ^ d * 2 ^ u * (1 + c⁻¹) ^ u * Lx d u j X * N * 2 ^ u * (q * b ^ (u - p)) /
          (q - 1) := by
        rw [hqM]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2b h0) hq0.le
    _ = _ := by field_simp

end RieszPoincare.Providers.SmoothCase.MPBandFar
