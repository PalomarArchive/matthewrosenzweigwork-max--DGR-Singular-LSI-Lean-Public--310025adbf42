module

public import RieszPoincare.Providers.SmoothCase.MPBandFar.Shell

@[expose] public section

set_option autoImplicit false

/-!
# From pair terms to endpoint sums (source L1112–L1145)

* `abs_pairAt_le` — `|pairAt_{ik}| ≤ A (e(x_i, ρ_{ik}) + e(x_k, ρ_{ik}))` for `ρ_{ik} > 0`;
* `pairs_le` — `∑_{i<k} G_{ik} ≤ ∑_{i,k} H_{ik}` when `G_{ik} ≤ H_{ik} + H_{ki}`, `H ≥ 0`;
* `regionAbs_le` — the absolute pair sum over a region `I(ρ)` (with `I(ρ) → ρ > 0`) is at most
  `A ∑_i ∑_k 1[I(ρ_{ik})] e(x_i, ρ_{ik})`: every endpoint is charged for its neighbours;
* `sum_wS_mul_le` — `∑_Q w̃_Q L_X² M ≤ 2 M` (`e^{-L̃} L̃² ≤ 2`, `∑_Q p_Q = 1`).
-/

open Finset Real

namespace RieszPoincare.Providers.SmoothCase.MPBandFar

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d N : ℕ}

/-- The pair bound at the configuration level. -/
theorem abs_pairAt_le (hd : 2 ≤ d) {s a t : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hξ0 : 0 < 2 + s - t) (mexp : ℕ) {CV : ℝ} (hCV : 0 ≤ CV) {a₀ : ℝ}
    (ha₀ : 0 < a₀) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (j : ℕ) (κ' : Fin d → ℤ) (V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)),
      VProps d j κ' CV V → ∀ {N : ℕ} (X : Configuration d N) (i k : Fin N), 0 < pairRho X i k →
        |pairAt d j κ' s a t mexp a₀ V X i k| ≤
          A * (endPt j (cellCenter d j κ') s (((1 + (j : ℝ)) ^ mexp) ^ (-(2 + s - t))) (X i)
                (pairRho X i k) +
              endPt j (cellCenter d j κ') s (((1 + (j : ℝ)) ^ mexp) ^ (-(2 + s - t))) (X k)
                (pairRho X i k)) := by
  obtain ⟨A, hA, hP⟩ := abs_pairTerm_le hd hs hsd ha hξ0 mexp hCV ha₀
  refine ⟨A, hA, fun j κ' V hV N X i k hρ => ?_⟩
  have hz0 : shortLift d (X i - X k) ≠ 0 := norm_pos_iff.1 hρ
  have h := hP j κ' V hV (torusRep d (X i)) (shortLift d (X i - X k)) hz0
    (abs_shortLift_le (X i - X k))
  have e1 : torusProj d (torusRep d (X i)) = X i :=
    RieszPoincare.Providers.TorusKernel.torusProj_torusRep d (X i)
  have e2 : torusProj d (torusRep d (X i) - shortLift d (X i - X k)) = X k := by
    rw [torusProj_sub, e1, torusProj_shortLift, sub_sub_cancel]
  rw [e1, e2] at h
  exact h

/-- Ordered pairs are charged to both endpoints. -/
lemma pairs_le (G H : Fin N → Fin N → ℝ) (hG : ∀ i k, i < k → G i k ≤ H i k + H k i)
    (hH : ∀ i k, 0 ≤ H i k) :
    ∑ i, ∑ k, (if i < k then G i k else 0) ≤ ∑ i, ∑ k, H i k := by
  have h1 : ∑ i, ∑ k, (if i < k then G i k else 0) ≤
      ∑ i, ∑ k, ((if i < k then H i k else 0) + (if i < k then H k i else 0)) :=
    sum_le_sum fun i _ => sum_le_sum fun k _ => by
      split_ifs with h
      · exact hG i k h
      · simp
  have h2 : ∑ i, ∑ k, (if i < k then H k i else 0) = ∑ i, ∑ k, (if k < i then H i k else 0) := by
    rw [sum_comm]
  have h3 : ∑ i, ∑ k, ((if i < k then H i k else 0) + (if k < i then H i k else 0)) ≤
      ∑ i, ∑ k, H i k :=
    sum_le_sum fun i _ => sum_le_sum fun k _ => by
      split_ifs with h h'
      · exact absurd (h.trans h') (lt_irrefl _)
      · simp
      · simp
      · simpa using hH i k
  calc _ ≤ _ := h1
    _ = ∑ i, ∑ k, ((if i < k then H i k else 0) + (if k < i then H i k else 0)) := by
        simp only [sum_add_distrib]; rw [h2]
    _ ≤ _ := h3

/-- The absolute pair sum over a region `I` (with `I ρ → 0 < ρ`). -/
lemma regionAbs_le (X : Configuration d N) (I : ℝ → Prop) [DecidablePred I]
    (hI : ∀ ρ, I ρ → 0 < ρ) (P : Fin N → Fin N → ℝ) (e : UnitAddTorus (Fin d) → ℝ → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (he : ∀ p ρ, 0 ≤ ρ → 0 ≤ e p ρ)
    (hP : ∀ i k, 0 < pairRho X i k → |P i k| ≤ A * (e (X i) (pairRho X i k) + e (X k) (pairRho X i k))) :
    ∑ i, ∑ k, (if i < k then (if I (pairRho X i k) then |P i k| else 0) else 0) ≤
      A * ∑ i, ∑ k, (if I (pairRho X i k) then e (X i) (pairRho X i k) else 0) := by
  rw [mul_sum]
  simp_rw [mul_sum]
  refine pairs_le _ (fun i k => A * (if I (pairRho X i k) then e (X i) (pairRho X i k) else 0))
    (fun i k _ => ?_) (fun i k => ?_)
  · rw [pairRho_comm X k i]
    by_cases h : I (pairRho X i k)
    · rw [if_pos h, if_pos h, if_pos h, ← mul_add]
      exact hP i k (hI _ h)
    · rw [if_neg h, if_neg h, if_neg h]; simp
  · split_ifs
    · exact mul_nonneg hA (he _ _ (pairRho_nonneg X i k))
    · simp

/-- `∑_Q w̃_Q (L_X² M) ≤ 2 M`. -/
lemma sum_wS_mul_le {u : ℝ} (j : ℕ) (X : Configuration d N) {M : ℝ} (hM : 0 ≤ M) :
    ∑ κ' ∈ cellBox d j, wS d u j X κ' * (Lx d u j X ^ 2 * M) ≤ 2 * M := by
  rw [← sum_mul]
  have hsumw : ∑ κ' ∈ cellBox d j, wS d u j X κ' = Real.exp (-LxS d u j X) := by
    unfold wS; rw [← mul_sum, sum_pQ, mul_one]
  rw [hsumw]
  have hL1 := one_le_Lx u j X
  have hLS := Lx_le_LxS u j X
  have h2 : Lx d u j X ^ 2 ≤ LxS d u j X ^ 2 := pow_le_pow_left₀ (by linarith) hLS 2
  have h3 : Real.exp (-LxS d u j X) * LxS d u j X ^ 2 ≤ 2 := by
    have hx : 0 ≤ LxS d u j X := by linarith
    have h1 : LxS d u j X ^ 2 ≤ 2 * Real.exp (LxS d u j X) := by
      have := Real.quadratic_le_exp_of_nonneg hx; nlinarith
    calc Real.exp (-LxS d u j X) * LxS d u j X ^ 2 ≤
          Real.exp (-LxS d u j X) * (2 * Real.exp (LxS d u j X)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 2 := by rw [mul_left_comm, ← Real.exp_add]; simp
  have h4 : Real.exp (-LxS d u j X) * Lx d u j X ^ 2 ≤ 2 :=
    (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans h3
  calc Real.exp (-LxS d u j X) * (Lx d u j X ^ 2 * M) =
        (Real.exp (-LxS d u j X) * Lx d u j X ^ 2) * M := by ring
    _ ≤ 2 * M := mul_le_mul_of_nonneg_right h4 hM

end RieszPoincare.Providers.SmoothCase.MPBandFar
