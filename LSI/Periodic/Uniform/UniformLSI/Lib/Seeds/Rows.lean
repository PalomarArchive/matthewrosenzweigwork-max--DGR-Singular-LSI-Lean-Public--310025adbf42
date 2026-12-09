module

public import Mathlib
public import UniformLSI.Lib.Seeds.Defs

/-!
# Row sums after deleting the largest terms

Elementary combinatorics of `rowAfter k S v` (sum of the family `v` on `S` after deleting its `k`
largest values): the exchange bound `rowAfter_le_sum_sdiff`, attainment, monotonicity.
-/

@[expose] public section

open Finset

namespace UniformLSI.Lib.Seeds

section Rows

variable {ι : Type*}

theorem rowAfter_zero (S : Finset ι) (v : ι → ℝ) : rowAfter 0 S v = ∑ i ∈ S, v i := by
  unfold rowAfter
  simp only [List.drop_zero]
  have h : (((S.val.map v).sort (· ≥ ·) : List ℝ) : Multiset ℝ) = S.val.map v :=
    Multiset.sort_eq _ _
  rw [← Multiset.sum_coe, h]
  rfl

theorem rowAfter_empty (k : ℕ) (v : ι → ℝ) : rowAfter k (∅ : Finset ι) v = 0 := by
  simp [rowAfter]

theorem rowAfter_congr {S : Finset ι} {v w : ι → ℝ} (k : ℕ) (h : ∀ i ∈ S, v i = w i) :
    rowAfter k S v = rowAfter k S w := by
  unfold rowAfter
  rw [Multiset.map_congr rfl h]

theorem rowAfter_nonneg {ι : Type*} (k : ℕ) (S : Finset ι) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ rowAfter k S v := by
  unfold rowAfter
  apply List.sum_nonneg
  intro x hx
  have hx' := List.mem_of_mem_drop hx
  rw [Multiset.mem_sort, Multiset.mem_map] at hx'
  obtain ⟨i, _, rfl⟩ := hx'
  exact hv i

theorem rowAfter_succ_of_max [DecidableEq ι] {S : Finset ι} {v : ι → ℝ} {i : ι} (hi : i ∈ S)
    (hmax : ∀ j ∈ S, v j ≤ v i) (k : ℕ) :
    rowAfter (k + 1) S v = rowAfter k (S.erase i) v := by
  have hm : S.val.map v = v i ::ₘ ((S.erase i).val.map v) := by
    conv_lhs => rw [← Multiset.cons_erase (Finset.mem_def.mp hi)]
    rw [Multiset.map_cons, Finset.erase_val]
  have hs : ((S.val.map v).sort (· ≥ ·)) = v i :: (((S.erase i).val.map v).sort (· ≥ ·)) := by
    rw [hm]
    apply Multiset.sort_cons
    intro b hb
    rw [Multiset.mem_map] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    exact hmax j (Finset.mem_of_mem_erase hj)
  unfold rowAfter
  rw [hs]
  rfl

theorem rowAfter_exists [DecidableEq ι] (k : ℕ) :
    ∀ (S : Finset ι) (v : ι → ℝ), ∃ T ⊆ S, T.card ≤ k ∧ rowAfter k S v = ∑ i ∈ S \ T, v i := by
  induction k with
  | zero =>
    intro S v
    exact ⟨∅, Finset.empty_subset _, by simp, by simp [rowAfter_zero]⟩
  | succ k ih =>
    intro S v
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp [rowAfter_empty]⟩
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S v hne
      obtain ⟨T, hT, hTc, hTe⟩ := ih (S.erase i) v
      refine ⟨insert i T, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hi (hT.trans (Finset.erase_subset _ _))
      · have : i ∉ T := fun h => by simpa using hT h
        rw [Finset.card_insert_of_notMem this]
        omega
      · rw [rowAfter_succ_of_max hi hmax, hTe]
        congr 1
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
        tauto

private theorem drop_sum_anti (k : ℕ) :
    ∀ l : List ℝ, (∀ x ∈ l, 0 ≤ x) → (l.drop (k + 1)).sum ≤ (l.drop k).sum := by
  induction k with
  | zero =>
    intro l hl
    cases l with
    | nil => simp
    | cons a t =>
      have ha : 0 ≤ a := hl a (by simp)
      simp only [List.drop_succ_cons, List.drop_zero, List.sum_cons]
      linarith
  | succ k ih =>
    intro l hl
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.drop_succ_cons]
      exact ih t (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem rowAfter_succ_le (k : ℕ) (S : Finset ι) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    rowAfter (k + 1) S v ≤ rowAfter k S v := by
  unfold rowAfter
  apply drop_sum_anti
  intro x hx
  rw [Multiset.mem_sort, Multiset.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact hv i

theorem rowAfter_mono_set [DecidableEq ι] (k : ℕ) :
    ∀ (S S' : Finset ι) (v : ι → ℝ), (∀ i, 0 ≤ v i) → S ⊆ S' →
      rowAfter k S v ≤ rowAfter k S' v := by
  induction k with
  | zero =>
    intro S S' v hv hS
    rw [rowAfter_zero, rowAfter_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => hv i)
  | succ k ih =>
    intro S S' v hv hS
    rcases S'.eq_empty_or_nonempty with rfl | hne
    · have : S = ∅ := Finset.subset_empty.mp hS
      subst this
      exact le_rfl
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S' v hne
      by_cases his : i ∈ S
      · have hmaxS : ∀ j ∈ S, v j ≤ v i := fun j hj => hmax j (hS hj)
        rw [rowAfter_succ_of_max his hmaxS, rowAfter_succ_of_max hi hmax]
        exact ih _ _ v hv (Finset.erase_subset_erase i hS)
      · have hS' : S ⊆ S'.erase i := fun j hj =>
          Finset.mem_erase.mpr ⟨fun h => his (h ▸ hj), hS hj⟩
        rw [rowAfter_succ_of_max hi hmax]
        exact (rowAfter_succ_le k S v hv).trans (ih _ _ v hv hS')

private theorem rowAfter_aux [DecidableEq ι] (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (k : ℕ) :
    ∀ (S T : Finset ι), T ⊆ S → T.card ≤ k →
      ∑ i ∈ T, v i + rowAfter k S v ≤ ∑ i ∈ S, v i := by
  induction k with
  | zero =>
    intro S T hT hk
    have : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    simp [rowAfter_zero]
  | succ k ih =>
    intro S T hT hk
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have : T = ∅ := Finset.subset_empty.mp hT
      subst this
      simp [rowAfter_empty]
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S v hne
      rw [rowAfter_succ_of_max hi hmax]
      have hSum : ∑ j ∈ S, v j = v i + ∑ j ∈ S.erase i, v j := (Finset.add_sum_erase _ _ hi).symm
      by_cases hiT : i ∈ T
      · have h1 := ih (S.erase i) (T.erase i) (Finset.erase_subset_erase i hT)
          (by have := Finset.card_erase_of_mem hiT; omega)
        have hT' : ∑ j ∈ T, v j = v i + ∑ j ∈ T.erase i, v j :=
          (Finset.add_sum_erase _ _ hiT).symm
        linarith
      · rcases T.eq_empty_or_nonempty with rfl | hTne
        · have h1 := ih (S.erase i) ∅ (Finset.empty_subset _) (by simp)
          have := hv i
          simp only [Finset.sum_empty] at h1 ⊢
          linarith
        · obtain ⟨t, ht⟩ := hTne
          have hti : t ≠ i := fun h => hiT (h ▸ ht)
          have hsub : T.erase t ⊆ S.erase i := by
            intro x hx
            have hxT := Finset.mem_of_mem_erase hx
            exact Finset.mem_erase.mpr ⟨fun h => hiT (h ▸ hxT), hT hxT⟩
          have h1 := ih (S.erase i) (T.erase t) hsub
            (by have := Finset.card_erase_of_mem ht; omega)
          have hT' : ∑ j ∈ T, v j = v t + ∑ j ∈ T.erase t, v j :=
            (Finset.add_sum_erase _ _ ht).symm
          have hvt : v t ≤ v i := hmax t (hT ht)
          linarith

theorem rowAfter_le_sum_sdiff {ι : Type*} [DecidableEq ι] (k : ℕ) (S : Finset ι) (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) (T : Finset ι) (hT : T ⊆ S) (hk : T.card ≤ k) :
    rowAfter k S v ≤ ∑ i ∈ S \ T, v i := by
  have h := rowAfter_aux v hv k S T hT hk
  rw [Finset.sum_sdiff_eq_sub hT]
  linarith

end Rows

end UniformLSI.Lib.Seeds

end
