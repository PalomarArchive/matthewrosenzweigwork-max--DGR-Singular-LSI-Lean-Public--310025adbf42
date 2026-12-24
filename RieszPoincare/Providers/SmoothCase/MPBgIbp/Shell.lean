module

public import RieszPoincare.Providers.SmoothCase.MPBgIbp.Pair
public import RieszPoincare.Providers.SmoothCase.Middle.Population

@[expose] public section

set_option autoImplicit false

/-!
# Shell populations for the non-close background pair source (source L1189–L1203)

`far_shell`: for `0 ≤ u < p`, `0 < ε ≤ r = 2^{-j}` and every label `i`,
`∑_{k : ρ_{ik} > ε} ρ_{ik}^{-p} ≤ C L_{X_N} N r^u ε^{-p}`
(ball populations `card_ball_le_Lx` below `r`, dyadic shells `2^n r ≤ ρ < 2^{n+1} r` above `r`,
and the geometric series `∑ 2^{n(u-p)}`).
-/

open MeasureTheory Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma norm_sub_le_pairRho {N : ℕ} (X : Configuration d N) (i k : Fin N) :
    ‖X k - X i‖ ≤ pairRho X i k := by
  rw [norm_sub_rev]
  refine (norm_le_tnorm _).trans ?_
  have := tnorm_proj_le (shortLift d (X i - X k))
  rwa [torusProj_shortLift] at this

lemma pairRho_comm {N : ℕ} (X : Configuration d N) (i k : Fin N) :
    pairRho X i k = pairRho X k i := by
  unfold pairRho
  rw [← torusDist_eq, ← torusDist_eq, torusDist_comm]

lemma pairRho_nonneg {N : ℕ} (X : Configuration d N) (i k : Fin N) : 0 ≤ pairRho X i k :=
  norm_nonneg _

lemma pairRho_le_sqrt {N : ℕ} (X : Configuration d N) (i k : Fin N) :
    pairRho X i k ≤ √(d : ℝ) := by
  unfold pairRho
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ a, ‖shortLift d (X i - X k) a‖ ^ 2 ≤ ∑ _a : Fin d, (1 : ℝ) := by
        refine sum_le_sum fun a _ => ?_
        have h := abs_shortLift_le (X i - X k) a
        rw [Real.norm_eq_abs]
        have h0 := abs_nonneg (shortLift d (X i - X k) a)
        nlinarith
    _ = d := by simp

lemma pairRho_pos {N : ℕ} {X : Configuration d N} {i k : Fin N} (h : X i ≠ X k) :
    0 < pairRho X i k :=
  norm_pos_iff.mpr (shortLift_ne_zero (sub_ne_zero.mpr h))

/-- Ball populations in the `ρ` distance. -/
lemma card_pairRho_lt {N : ℕ} {u : ℝ} (hu : 0 ≤ u) {j : ℕ} (X : Configuration d N) (i : Fin N)
    {v : ℝ} (hv : ((2 : ℝ) ^ j)⁻¹ ≤ v) :
    ((univ.filter fun k => pairRho X i k < v).card : ℝ) ≤
      9 ^ d * 2 ^ u * Lx d u j X * N * v ^ u := by
  refine le_trans ?_ (card_ball_le_Lx hu X (X i) hv)
  exact_mod_cast Finset.card_le_card fun k hk => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact lt_of_le_of_lt (norm_sub_le_pairRho X i k) hk

/-- **Shell sum** for the non-close pairs. -/
theorem far_shell {u p : ℝ} (hu : 0 ≤ u) (hup : u < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ) (X : Configuration d N) (i : Fin N) (ε : ℝ), 0 < ε →
      ε ≤ ((2 : ℝ) ^ j)⁻¹ →
      ∑ k, (if ε < pairRho X i k then pairRho X i k ^ (-p) else 0) ≤
        C * Lx d u j X * N * (((2 : ℝ) ^ j)⁻¹) ^ u * ε ^ (-p) := by
  have hp0 : 0 ≤ p := by linarith
  set q : ℝ := (2 : ℝ) ^ (u - p) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (1 + √(d : ℝ)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨9 ^ d * 2 ^ u * (1 + 2 ^ u / (1 - q)), by positivity, ?_⟩
  intro N j X i ε hε hεr
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  set L := Lx d u j X
  have hL1 : 1 ≤ L := one_le_Lx u j X
  set M := j + K
  have hM : ∀ k, pairRho X i k < 2 ^ M * r := by
    intro k
    have h2 : (2 : ℝ) ^ M * r = 2 ^ K := by
      rw [hr, show M = K + j by omega, pow_add]; field_simp
    rw [h2]; linarith [pairRho_le_sqrt X i k]
  set W : ℕ → ℝ := fun n => (((2 : ℝ) ^ n)⁻¹) ^ p
  -- pointwise split
  have hpt : ∀ k, (if ε < pairRho X i k then pairRho X i k ^ (-p) else 0) ≤
      ε ^ (-p) * (if pairRho X i k < r then 1 else 0) +
        r ^ (-p) * ∑ n ∈ range M, (if pairRho X i k < 2 ^ (n + 1) * r then W n else 0) := by
    intro k
    set ρ := pairRho X i k
    have hW : 0 ≤ ∑ n ∈ range M, (if ρ < 2 ^ (n + 1) * r then W n else 0) :=
      sum_nonneg fun n _ => by split_ifs <;> positivity
    have hA : 0 ≤ ε ^ (-p) * (if ρ < r then (1 : ℝ) else 0) := by split_ifs <;> positivity
    have hB : 0 ≤ r ^ (-p) * ∑ n ∈ range M, (if ρ < 2 ^ (n + 1) * r then W n else 0) :=
      mul_nonneg (by positivity) hW
    split_ifs with h1 h2
    · -- `ε < ρ < r`
      have : ρ ^ (-p) ≤ ε ^ (-p) := Real.rpow_le_rpow_of_nonpos hε h1.le (by linarith)
      linarith
    · -- `ρ ≥ r`
      push Not at h2
      have hρ0 : 0 < ρ := hr0.trans_le h2
      have hsh := shell_pointwise hr0 h2 hp0 (hM k)
      have e : ρ ^ (-p) = r ^ (-p) * (r / ρ) ^ p := by
        rw [Real.div_rpow hr0.le hρ0.le, Real.rpow_neg hr0.le, Real.rpow_neg hρ0.le]
        field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hsh (Real.rpow_nonneg hr0.le (-p))
      simp only [mul_zero, add_zero, zero_add] at hA hB ⊢
      linarith
    · have : 0 ≤ ε ^ (-p) := by positivity
      linarith
    · linarith
  -- populations
  have hc0 : ∑ k, (if pairRho X i k < r then (1 : ℝ) else 0) ≤
      9 ^ d * 2 ^ u * L * N * r ^ u := by
    rw [Finset.sum_boole]
    exact card_pairRho_lt hu X i le_rfl
  have hcn : ∀ n : ℕ, ∑ k, (if pairRho X i k < 2 ^ (n + 1) * r then W n else 0) ≤
      W n * (9 ^ d * 2 ^ u * L * N * (2 ^ (n + 1) * r) ^ u) := by
    intro n
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hv : r ≤ 2 ^ (n + 1) * r := le_mul_of_one_le_left hr0.le (one_le_pow₀ (by norm_num))
    exact mul_le_mul_of_nonneg_left (card_pairRho_lt hu X i hv) (by positivity)
  have hgeom : ∀ n : ℕ, W n * (2 ^ (n + 1) * r) ^ u = 2 ^ u * r ^ u * q ^ n := by
    intro n
    have e1 : ((2 : ℝ) ^ n) ^ u = (2 : ℝ) ^ ((n : ℝ) * u) :=
      (Real.rpow_natCast_mul (by norm_num) n u).symm
    have e2 : ((2 : ℝ) ^ n) ^ p = (2 : ℝ) ^ ((n : ℝ) * p) :=
      (Real.rpow_natCast_mul (by norm_num) n p).symm
    have e3 : q ^ n = (2 : ℝ) ^ ((n : ℝ) * u) / (2 : ℝ) ^ ((n : ℝ) * p) := by
      rw [hq, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_sub (by norm_num)]
      congr 1; ring
    simp only [W]
    rw [Real.inv_rpow (by positivity), e2, Real.mul_rpow (by positivity) hr0.le, pow_succ,
      Real.mul_rpow (by positivity) (by norm_num), e1, e3]
    have : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * p) := by positivity
    field_simp
  have hgs : ∑ n ∈ range M, q ^ n ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq1.ne M]
    have e : (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) := by
      rw [← neg_sub 1 (q ^ M), ← neg_sub 1 q, neg_div_neg_eq]
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le M]) h1q.le
  have hshell : ∑ k, ∑ n ∈ range M, (if pairRho X i k < 2 ^ (n + 1) * r then W n else 0) ≤
      9 ^ d * 2 ^ u * L * N * (2 ^ u * r ^ u) * (1 / (1 - q)) := by
    rw [Finset.sum_comm]
    calc ∑ n ∈ range M, ∑ k, (if pairRho X i k < 2 ^ (n + 1) * r then W n else 0)
        ≤ ∑ n ∈ range M, W n * (9 ^ d * 2 ^ u * L * N * (2 ^ (n + 1) * r) ^ u) :=
          sum_le_sum fun n _ => hcn n
      _ = 9 ^ d * 2 ^ u * L * N * (2 ^ u * r ^ u) * ∑ n ∈ range M, q ^ n := by
          rw [mul_sum]
          refine sum_congr rfl fun n _ => ?_
          calc W n * (9 ^ d * 2 ^ u * L * N * (2 ^ (n + 1) * r) ^ u)
              = 9 ^ d * 2 ^ u * L * N * (W n * (2 ^ (n + 1) * r) ^ u) := by ring
            _ = _ := by rw [hgeom n]; ring
      _ ≤ _ := by
          have : (0 : ℝ) ≤ 9 ^ d * 2 ^ u * L * N * (2 ^ u * r ^ u) := by
            have : (0 : ℝ) ≤ L := by linarith
            positivity
          exact mul_le_mul_of_nonneg_left hgs this
  have hrp : r ^ (-p) ≤ ε ^ (-p) := Real.rpow_le_rpow_of_nonpos hε hεr (by linarith)
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hεp : 0 ≤ ε ^ (-p) := by positivity
  calc ∑ k, (if ε < pairRho X i k then pairRho X i k ^ (-p) else 0)
      ≤ ∑ k, (ε ^ (-p) * (if pairRho X i k < r then 1 else 0) +
        r ^ (-p) * ∑ n ∈ range M, (if pairRho X i k < 2 ^ (n + 1) * r then W n else 0)) :=
        sum_le_sum fun k _ => hpt k
    _ = ε ^ (-p) * ∑ k, (if pairRho X i k < r then (1 : ℝ) else 0) +
        r ^ (-p) * ∑ k, ∑ n ∈ range M, (if pairRho X i k < 2 ^ (n + 1) * r then W n else 0) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ ε ^ (-p) * (9 ^ d * 2 ^ u * L * N * r ^ u) +
        ε ^ (-p) * (9 ^ d * 2 ^ u * L * N * (2 ^ u * r ^ u) * (1 / (1 - q))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hc0 hεp) ?_
        refine (mul_le_mul_of_nonneg_right hrp (sum_nonneg fun k _ =>
          sum_nonneg fun n _ => by split_ifs <;> positivity)).trans ?_
        exact mul_le_mul_of_nonneg_left hshell hεp
    _ = 9 ^ d * 2 ^ u * (1 + 2 ^ u / (1 - q)) * L * N * r ^ u * ε ^ (-p) := by
        field_simp

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp
