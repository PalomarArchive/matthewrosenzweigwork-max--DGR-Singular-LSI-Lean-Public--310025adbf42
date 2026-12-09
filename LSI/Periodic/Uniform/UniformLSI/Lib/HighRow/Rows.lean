module

public import Mathlib
public import UniformLSI.Lib.Seeds.Rows
public import UniformLSI.Lib.PosSplit.Gauss

/-!
# High rows are carried by the included pairs

Let `I` contain every vertex whose deleted row is at least `2T`.  For an included vertex `i`,
the nearest excluded vertex `j` and the `k` largest neighbours `E` of `j` give
`t_i ≤ ∑_{j ∈ I \ {i}} v_{ij} + 2(D+1)T` (doubling of the kernel).  Consequently, for
`H ≥ (4D+5)T` and `T ≥ 1`, the high-row weight `∑ᵢ 1{t_i > H}(1 + t_i)` is at most `8 H_I`
with `H_I = λ ∑_{i<j ∈ I} G(x_i - x_j)`.
-/

@[expose] public section

open Finset

namespace UniformLSI.Lib.HighRow

open UniformLSI UniformLSI.Lib.Seeds UniformLSI.Lib.PosSplit

noncomputable section

variable {d N : ℕ}

/-- **Row bound at an included vertex.** -/
theorem rowTail_le_inc {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) (hGs : ∀ x, G (-x) = G x)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : Doubling G D) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ)
    (X : Config d N) {I : Finset (Fin N)} {T : ℝ} (hT : 0 ≤ T)
    (hext : ∀ j, j ∉ I → rowTail G lam k univ X j < 2 * T) {i : Fin N} (hi : i ∈ I) :
    rowTail G lam k univ X i ≤ ∑ j ∈ I.erase i, lam * G (X i - X j) + 2 * (D + 1) * T := by
  classical
  set v : Fin N → ℝ := fun j => lam * G (X i - X j) with hv
  have hv0 : ∀ j, 0 ≤ v j := fun j => mul_nonneg hlam (hG0 _)
  have hti : rowTail G lam k univ X i = rowAfter k (univ.erase i) v := rfl
  have hDT : 0 ≤ 2 * (D + 1) * T := by positivity
  by_cases hE : (univ \ I).Nonempty
  swap
  · have hsub : univ.erase i ⊆ I.erase i := fun j hj => by
      rw [mem_erase] at hj ⊢
      refine ⟨hj.1, ?_⟩
      by_contra hjI
      exact hE ⟨j, by simp [hjI]⟩
    have h1 := rowAfter_le_sum_sdiff k (univ.erase i) v hv0 ∅ (empty_subset _) (by simp)
    rw [sdiff_empty] at h1
    have h2 : ∑ j ∈ univ.erase i, v j ≤ ∑ j ∈ I.erase i, v j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hv0 j)
    rw [hti]; linarith
  obtain ⟨js, hjs, hmin⟩ := (univ \ I).exists_min_image (fun j => torusDist (X i - X j)) hE
  have hjsI : js ∉ I := (mem_sdiff.1 hjs).2
  have hjsi : js ≠ i := fun h => hjsI (h ▸ hi)
  set w : Fin N → ℝ := fun j => lam * G (X js - X j) with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => mul_nonneg hlam (hG0 _)
  obtain ⟨E, hEsub, hEcard, hEeq⟩ := rowAfter_exists k (univ.erase js) w
  have htjs : ∑ j ∈ (univ.erase js) \ E, w j < 2 * T := by
    rw [← hEeq]; exact hext js hjsI
  set F := E.filter (fun j => j ∉ I) with hF
  set Del := if i ∈ E then insert js F else F with hDel
  have hDelI : ∀ j ∈ Del, j ∉ I := by
    intro j hj
    rw [hDel] at hj
    split_ifs at hj
    · rcases mem_insert.1 hj with rfl | hj
      · exact hjsI
      · exact (mem_filter.1 hj).2
    · exact (mem_filter.1 hj).2
  have hDelsub : Del ⊆ univ.erase i := fun j hj =>
    mem_erase.2 ⟨fun h => hDelI j hj (h ▸ hi), mem_univ _⟩
  have hDelcard : Del.card ≤ k := by
    rw [hDel]
    split_ifs with hiE
    · have hFsub : F ⊆ E.erase i := fun j hj =>
        mem_erase.2 ⟨fun h => (mem_filter.1 hj).2 (h ▸ hi), (mem_filter.1 hj).1⟩
      have h1 := card_le_card hFsub
      have h2 := card_erase_of_mem hiE
      have h3 := card_insert_le js F
      have h4 : 1 ≤ E.card := card_pos.2 ⟨i, hiE⟩
      omega
    · exact (card_filter_le _ _).trans hEcard
  have h1 := rowAfter_le_sum_sdiff k (univ.erase i) v hv0 Del hDelsub hDelcard
  set A := (univ.erase i) \ Del with hA
  rw [← sum_filter_add_sum_filter_not A (fun j => j ∈ I)] at h1
  have hAI : ∑ j ∈ A.filter (fun j => j ∈ I), v j ≤ ∑ j ∈ I.erase i, v j := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hv0 j)
    intro j hj
    simp only [hA, mem_filter, mem_sdiff, mem_erase] at hj
    exact mem_erase.2 ⟨hj.1.1.1, hj.2⟩
  set B := A.filter (fun j => j ∉ I) with hB
  have hfar : ∑ j ∈ B.erase js, v j ≤ D * ∑ j ∈ (univ.erase js) \ E, w j := by
    calc ∑ j ∈ B.erase js, v j ≤ ∑ j ∈ B.erase js, D * w j := by
          apply sum_le_sum
          intro j hj
          have hjB := mem_of_mem_erase hj
          simp only [hB, hA, mem_filter, mem_sdiff, mem_erase] at hjB
          have hjE : j ∈ univ \ I := mem_sdiff.2 ⟨mem_univ _, hjB.2⟩
          have hmj := hmin j hjE
          have htri : torusDist (X js - X j) ≤ 2 * torusDist (X i - X j) := by
            have e : X js - X j = -(X i - X js) + (X i - X j) := by abel
            rw [e]
            have := torusDist_add_le (-(X i - X js)) (X i - X j)
            rw [torusDist_neg] at this
            linarith
          have hGD := hD (X i) (X js) (X j) htri
          simp only [hv, hw]
          calc lam * G (X i - X j) ≤ lam * (D * G (X js - X j)) :=
                mul_le_mul_of_nonneg_left hGD hlam
            _ = D * (lam * G (X js - X j)) := by ring
      _ = D * ∑ j ∈ B.erase js, w j := by rw [mul_sum]
      _ ≤ D * ∑ j ∈ (univ.erase js) \ E, w j := by
          apply mul_le_mul_of_nonneg_left _ hD0
          apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hw0 j)
          intro j hj
          have hjjs := ne_of_mem_erase hj
          have hjB := mem_of_mem_erase hj
          simp only [hB, hA, mem_filter, mem_sdiff, mem_erase] at hjB
          refine mem_sdiff.2 ⟨mem_erase.2 ⟨hjjs, mem_univ _⟩, fun hjE => hjB.1.2 ?_⟩
          rw [hDel]
          split_ifs
          · exact mem_insert_of_mem (mem_filter.2 ⟨hjE, hjB.2⟩)
          · exact mem_filter.2 ⟨hjE, hjB.2⟩
  have hnear : ∑ j ∈ B, v j ≤ ∑ j ∈ B.erase js, v j + 2 * T := by
    by_cases hjsB : js ∈ B
    · rw [← add_sum_erase B v hjsB]
      have hiE : i ∉ E := by
        intro hiE
        simp only [hB, hA, mem_filter, mem_sdiff] at hjsB
        apply hjsB.1.2
        rw [hDel]
        simp only [hiE, ↓reduceIte]
        exact mem_insert_self _ _
      have hvw : v js = w i := by
        simp only [hv, hw]
        rw [show X i - X js = -(X js - X i) by abel, hGs]
      have hwi : w i ≤ ∑ j ∈ (univ.erase js) \ E, w j :=
        single_le_sum (fun j _ => hw0 j)
          (mem_sdiff.2 ⟨mem_erase.2 ⟨hjsi.symm, mem_univ _⟩, hiE⟩)
      linarith
    · rw [erase_eq_of_notMem hjsB]
      have : 0 ≤ 2 * T := le_trans (sum_nonneg fun j _ => hw0 j) htjs.le
      linarith
  rw [hti]
  have hDw : D * ∑ j ∈ (univ.erase js) \ E, w j ≤ D * (2 * T) :=
    mul_le_mul_of_nonneg_left htjs.le hD0
  have e2 : 2 * (D + 1) * T = D * (2 * T) + 2 * T := by ring
  linarith

/-- Ordered pairs are twice the unordered pairs. -/
theorem sum_erase_eq_two_mul (I : Finset (Fin N)) (a : Fin N → Fin N → ℝ)
    (ha : ∀ i j, a i j = a j i) :
    ∑ i ∈ I, ∑ j ∈ I.erase i, a i j = 2 * ∑ i ∈ I, ∑ j ∈ I with i < j, a i j := by
  have h1 : ∀ i, ∑ j ∈ I.erase i, a i j =
      ∑ j ∈ I, (if i < j then a i j else 0) + ∑ j ∈ I, (if j < i then a i j else 0) := by
    intro i
    rw [← sum_add_distrib, ← filter_ne' I i, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne, not_lt.2 h.le]
  simp_rw [h1, sum_add_distrib]
  rw [sum_comm (s := I) (t := I) (f := fun i j => if j < i then a i j else 0)]
  simp_rw [sum_filter]
  rw [two_mul]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [ha]

/-- **The high-row weight is carried by the included pairs.** -/
theorem weight_le {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) (hGs : ∀ x, G (-x) = G x)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : Doubling G D) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ)
    (X : Config d N) {I : Finset (Fin N)} {T H : ℝ} (hT : 1 ≤ T) (hH : (4 * D + 5) * T ≤ H)
    (hinc : ∀ j, 2 * T ≤ rowTail G lam k univ X j → j ∈ I) :
    ∑ i, (if H < rowTail G lam k univ X i then 1 + rowTail G lam k univ X i else 0) ≤
      8 * (lam * ∑ i ∈ I, ∑ j ∈ I with i < j, G (X i - X j)) := by
  have hext : ∀ j, j ∉ I → rowTail G lam k univ X j < 2 * T := fun j hj =>
    lt_of_not_ge fun h => hj (hinc j h)
  have hT0 : 0 ≤ T := by linarith
  have hDT : 0 ≤ D * T := mul_nonneg hD0 hT0
  have hterm : ∀ i, (if H < rowTail G lam k univ X i then 1 + rowTail G lam k univ X i else 0) ≤
      if i ∈ I then 2 * ∑ j ∈ I.erase i, lam * G (X i - X j) else 0 := by
    intro i
    split_ifs with h1 h2 h2
    · have hb := rowTail_le_inc hG0 hGs hD0 hD hlam k X hT0 hext h2
      have e : (4 * D + 5) * T = 2 * (2 * (D + 1) * T) + T := by ring
      linarith
    · exact absurd (hinc i (by nlinarith)) h2
    · exact mul_nonneg zero_le_two (sum_nonneg fun j _ => mul_nonneg hlam (hG0 _))
    · exact le_rfl
  refine (sum_le_sum fun i _ => hterm i).trans ?_
  rw [sum_ite_mem, univ_inter, ← mul_sum,
    sum_erase_eq_two_mul I (fun i j => lam * G (X i - X j)) fun i j => by
      rw [show X i - X j = -(X j - X i) by abel, hGs]]
  have h0 : 0 ≤ ∑ i ∈ I, ∑ j ∈ I with i < j, lam * G (X i - X j) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg hlam (hG0 _)
  simp_rw [← mul_sum] at h0 ⊢
  linarith

end

end UniformLSI.Lib.HighRow
