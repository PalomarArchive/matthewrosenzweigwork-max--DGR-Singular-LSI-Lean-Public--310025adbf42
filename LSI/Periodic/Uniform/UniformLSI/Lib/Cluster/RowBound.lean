module

public import Mathlib
public import UniformLSI.Lib.Cluster.Radii

/-!
# Rows without qualifying balls (`prop:large-cluster-moments`)

The label distance `lDist X i j = torusDist (X i - X j)`, the translation of the sorted rows to
ball counts, and: if no pair `(i, n)` qualifies then `(β/N) rowSum ≤ T/2`.
-/

@[expose] public section

open Finset UniformLSI UniformLSI.Lib.PosSplit

namespace UniformLSI.Lib.Cluster

noncomputable section

section Torus
variable {d N : ℕ}

/-- The label distance `D_{ij} = dist(x_i, x_j)` on the torus. -/
noncomputable def lDist (X : Config d N) (i j : Fin N) : ℝ := torusDist (X i - X j)

theorem lDist_self (X : Config d N) (i : Fin N) : lDist X i i = 0 := by
  simp only [lDist, sub_self]; exact (torusDist_eq_zero_iff _).2 rfl

theorem lDist_symm (X : Config d N) (i j : Fin N) : lDist X i j = lDist X j i := by
  unfold lDist; rw [← torusDist_neg, neg_sub]

theorem lDist_tri (X : Config d N) (i j k : Fin N) : lDist X i k ≤ lDist X i j + lDist X j k := by
  have := torusDist_add_le (X i - X j) (X j - X k)
  rwa [sub_add_sub_cancel] at this

theorem cnt_lDist_eq (X : Config d N) (i : Fin N) (t : ℝ) :
    cnt (lDist X) i t = (univ.filter fun n : Fin N => sortedDist X i n ≤ t).card := by
  have h := congrArg (Multiset.countP (fun x => x ≤ t)) (sortedDist_perm X i)
  simp only [Multiset.countP_map] at h
  exact h.symm

end Torus

section NoQual
variable {d N : ℕ}

theorem sorted_gt (X : Config d N) (i : Fin N) {r : ℕ → ℝ} {K : ℕ}
    (hno : ¬ ∃ n, Qual (lDist X) r K i n) (n : Fin N) (hn : K ≤ (n : ℕ) + 1) :
    r ((n : ℕ) + 1) < sortedDist X i n := by
  by_contra h
  push Not at h
  apply hno
  refine ⟨(n : ℕ) + 1, hn, ?_⟩
  rw [cnt_lDist_eq]
  calc (n : ℕ) + 1 = (Finset.Iic n).card := (Fin.card_Iic n).symm
    _ ≤ _ := by
      refine Finset.card_le_card (fun m hm => ?_)
      simp only [Finset.mem_Iic] at hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (sortedDist_monotone X i hm).trans h

theorem noQual_rowSum_le {s a β T : ℝ} {K : ℕ} (hs : 0 < s) (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) (hT : 0 < T) (hN : 0 < N) (hK : 1 ≤ K) (X : Config d N) (i : Fin N)
    (hno : ¬ ∃ n, Qual (lDist X) (rad s K N a β T) K i n) :
    β / N * rowSum s K X i ≤ T / 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1a : 0 < 1 - a := by linarith
  set g : Fin N → ℝ := fun n =>
    (if (n : ℕ) + 1 = K then N * T / (4 * β) else 0) +
      (1 - a) * T / (4 * β) * ((N : ℝ) ^ a * (((n : ℕ) : ℝ) + 1) ^ (-a)) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]; positivity
  have hterm : ∀ n ∈ Finset.univ.filter (fun n : Fin N => K - 1 ≤ (n : ℕ)),
      sortedDist X i n ^ (-s) ≤ g n := by
    intro n hn
    have hnK : K ≤ (n : ℕ) + 1 := by
      have := (Finset.mem_filter.1 hn).2; omega
    have hgt := sorted_gt X i hno n hnK
    have hrp := rad_pos (s := s) ha1 hβ hT hN hK hnK
    have h1 : sortedDist X i n ^ (-s) ≤ rad s K N a β T ((n : ℕ) + 1) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hrp hgt.le (by linarith)
    rw [rad_rpow_neg hs ha1 hβ hT hN hK hnK] at h1
    refine h1.trans ?_
    unfold radS
    by_cases hc : (n : ℕ) + 1 = K
    · simp only [hg, hc, ↓reduceIte]
      rw [inv_div]
      have : 0 ≤ (1 - a) * T / (4 * β) * ((N : ℝ) ^ a * (((n : ℕ) : ℝ) + 1) ^ (-a)) := by positivity
      linarith
    · simp only [hg, hc, ↓reduceIte, zero_add]
      have hm0 : (0 : ℝ) < ((n : ℕ) : ℝ) + 1 := by positivity
      push_cast
      rw [mul_inv, inv_div, Real.rpow_neg hm0.le, ← Real.inv_rpow (by positivity),
        inv_div, Real.div_rpow hN0.le hm0.le, div_eq_mul_inv]
      field_simp
      exact le_rfl
  have hsum1 : ∑ n ∈ Finset.univ.filter (fun n : Fin N => K - 1 ≤ (n : ℕ)), sortedDist X i n ^ (-s)
      ≤ ∑ n : Fin N, g n :=
    (Finset.sum_le_sum hterm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => hg0 n))
  have hite : ∑ n : Fin N, (if (n : ℕ) + 1 = K then (N : ℝ) * T / (4 * β) else 0) ≤
      N * T / (4 * β) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter (fun n : Fin N => (n : ℕ) + 1 = K)).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb => Fin.ext (by
        have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2; omega)
    have hpos : 0 ≤ (N : ℝ) * T / (4 * β) := by positivity
    calc _ ≤ (1 : ℝ) * ((N : ℝ) * T / (4 * β)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hpos
      _ = _ := one_mul _
  have hpow : ∑ n : Fin N, (((n : ℕ) : ℝ) + 1) ^ (-a) ≤ (N : ℝ) ^ (1 - a) / (1 - a) := by
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => ((n : ℝ) + 1) ^ (-a)) N]
    exact sum_rpow_neg_le ha0 ha1 N
  have hgsum : ∑ n : Fin N, g n ≤ N * T / (2 * β) := by
    have e : ∑ n : Fin N, g n = ∑ n : Fin N, (if (n : ℕ) + 1 = K then (N : ℝ) * T / (4 * β) else 0)
        + (1 - a) * T / (4 * β) * ((N : ℝ) ^ a * ∑ n : Fin N, (((n : ℕ) : ℝ) + 1) ^ (-a)) := by
      simp only [hg, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [e]
    have h2 : (1 - a) * T / (4 * β) * ((N : ℝ) ^ a * ∑ n : Fin N, (((n : ℕ) : ℝ) + 1) ^ (-a))
        ≤ (1 - a) * T / (4 * β) * ((N : ℝ) ^ a * ((N : ℝ) ^ (1 - a) / (1 - a))) := by
      gcongr
    have h3 : (1 - a) * T / (4 * β) * ((N : ℝ) ^ a * ((N : ℝ) ^ (1 - a) / (1 - a)))
        = N * T / (4 * β) := by
      have e5 : (N : ℝ) ^ a * (N : ℝ) ^ (1 - a) = N := by
        rw [← Real.rpow_add hN0]; simp
      rw [← mul_div_assoc, e5]; field_simp
    have h4 : (N : ℝ) * T / (4 * β) + N * T / (4 * β) = N * T / (2 * β) := by field_simp; ring
    linarith
  have hfin : β / N * rowSum s K X i ≤ β / N * (N * T / (2 * β)) :=
    mul_le_mul_of_nonneg_left (hsum1.trans hgsum) (by positivity)
  have : β / N * (N * T / (2 * β)) = T / 2 := by field_simp
  linarith
end NoQual

end

end UniformLSI.Lib.Cluster

end
