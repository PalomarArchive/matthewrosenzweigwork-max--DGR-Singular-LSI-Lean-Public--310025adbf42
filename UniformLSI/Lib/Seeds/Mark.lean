module

public import Mathlib
public import UniformLSI.Lib.Seeds.Rows
public import UniformLSI.Lib.PosSplit.Gauss

/-!
# Mark geometry of a doubling kernel

`hs_mark_geometry` and `sel_nearest_mark`: abstract combinatorics of the rows
`λ G(x_i - x_j)` of a kernel with the doubling property (`eq:hs-mark-geometry`).
-/

@[expose] public section

open Finset

namespace UniformLSI.Lib.Seeds

open UniformLSI UniformLSI.Lib.PosSplit

section Mark

variable {d N : ℕ} {G : Torus d → ℝ}

theorem mem_marked_iff {lam : ℝ} {k : ℕ} {T₀ : ℝ} {X : Config d N} {i j : Fin N} :
    j ∈ marked G lam k T₀ X i ↔
      j ≠ i ∧ T₀ < rowAfter (k - 1) ((Finset.univ.erase i).erase j)
        (fun l => lam * G (X j - X l)) := by
  exact ⟨fun h => ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1, (Finset.mem_filter.mp h).2⟩,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩, h.2⟩⟩

theorem marked_subset {lam : ℝ} {k : ℕ} {T₀ : ℝ} {X : Config d N} {i : Fin N} :
    marked G lam k T₀ X i ⊆ Finset.univ.erase i := fun _ hj =>
  (Finset.mem_filter.mp hj).1

private theorem tri_near {c y p : Torus d} (h : torusDist (c - y) ≤ torusDist (c - p)) :
    torusDist (y - p) ≤ 2 * torusDist (c - p) := by
  have h1 : y - p = (y - c) + (c - p) := by abel
  have h2 : torusDist (y - c) = torusDist (c - y) := by
    rw [← torusDist_neg (c - y)]
    congr 1
    abel
  have := torusDist_add_le (y - c) (c - p)
  rw [← h1, h2] at this
  linarith

private theorem pt_le {D : ℝ} (hD : Doubling G D) {lam : ℝ} (hlam : 0 ≤ lam)
    (X : Config d N) (c y : Torus d) (l : Fin N)
    (h : torusDist (y - X l) ≤ 2 * torusDist (c - X l)) :
    lam * G (c - X l) ≤ D * (lam * G (y - X l)) := by
  have := hD c y (X l) h
  calc lam * G (c - X l) ≤ lam * (D * G (y - X l)) := mul_le_mul_of_nonneg_left this hlam
    _ = D * (lam * G (y - X l)) := by ring

private theorem sum_le_D {D : ℝ} (hD : Doubling G D) {lam : ℝ}
    (hlam : 0 ≤ lam) (X : Config d N) (c y : Torus d) (A B : Finset (Fin N)) (hAB : A ⊆ B)
    (hnear : ∀ l ∈ A, torusDist (y - X l) ≤ 2 * torusDist (c - X l))
    (hB : ∀ l ∈ B, 0 ≤ D * (lam * G (y - X l))) :
    ∑ l ∈ A, lam * G (c - X l) ≤ D * ∑ l ∈ B, lam * G (y - X l) := by
  rw [Finset.mul_sum]
  calc ∑ l ∈ A, lam * G (c - X l) ≤ ∑ l ∈ A, D * (lam * G (y - X l)) :=
        Finset.sum_le_sum fun l hl => pt_le hD hlam X c y l (hnear l hl)
    _ ≤ ∑ l ∈ B, D * (lam * G (y - X l)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hAB fun l hl _ => hB l hl

theorem hs_mark_geometry {d N : ℕ} {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) {D : ℝ}
    (hD : Doubling G D) {lam : ℝ} (hlam : 0 ≤ lam)
    {k : ℕ} (hk : 1 ≤ k) {T T₀ : ℝ} (hT : 1 ≤ T) (hT₀ : 0 ≤ T₀) (hTT₀ : T₀ < T / D)
    (X : Config d N) (i : Fin N) (z : Torus d) :
    (marked G lam k T₀ X i).card ≤ bigRows G lam k T₀ (Function.update X i z) ∧
    (T < rowTail G lam k Finset.univ (Function.update X i z) i →
      T - D * T₀ < markPot G lam k T₀ X i z) := by
  classical
  have hv : ∀ (c : Torus d) (l : Fin N), 0 ≤ lam * G (c - X l) :=
    fun c l => mul_nonneg hlam (hG0 _)
  constructor
  · apply Finset.card_le_card
    intro j hj
    obtain ⟨hji, hlt⟩ := mem_marked_iff.mp hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    refine lt_of_lt_of_le hlt ?_
    have hcongr : rowAfter (k - 1) ((Finset.univ.erase i).erase j) (fun l => lam * G (X j - X l)) =
        rowAfter (k - 1) ((Finset.univ.erase i).erase j)
          (fun l => lam * G (Function.update X i z j - Function.update X i z l)) := by
      apply rowAfter_congr
      intro l hl
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp only [Function.update_of_ne hli, Function.update_of_ne hji]
    rw [hcongr]
    unfold rowTail
    apply rowAfter_mono_set
    · intro l; exact mul_nonneg hlam (hG0 _)
    · intro l hl
      exact Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hl).1, Finset.mem_univ _⟩
  · intro hlt
    have hDpos : 0 < D := by
      by_contra hneg
      push Not at hneg
      have : T / D ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) hneg
      linarith
    have hrow : rowTail G lam k Finset.univ (Function.update X i z) i =
        rowAfter k (Finset.univ.erase i) (fun j => lam * G (z - X j)) := by
      unfold rowTail
      apply rowAfter_congr
      intro l hl
      have hli : l ≠ i := (Finset.mem_erase.mp hl).1
      simp only [Function.update_self, Function.update_of_ne hli]
    rw [hrow] at hlt
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hk1 : k - 1 = m := by omega
    set M := marked G lam k T₀ X i with hMdef
    have hMsub : M ⊆ Finset.univ.erase i := marked_subset
    -- the key bound
    have key : rowAfter k (Finset.univ.erase i) (fun j => lam * G (z - X j)) ≤
        ∑ j ∈ M, lam * G (z - X j) + D * T₀ := by
      have hDT : 0 ≤ D * T₀ := mul_nonneg hDpos.le hT₀
      by_cases hU : ((Finset.univ.erase i) \ M).Nonempty
      · obtain ⟨j₀, hj₀U, hmin⟩ :=
          Finset.exists_min_image ((Finset.univ.erase i) \ M) (fun j => torusDist (z - X j)) hU
        have hj₀i : j₀ ∈ Finset.univ.erase i := (Finset.mem_sdiff.mp hj₀U).1
        have hj₀M : j₀ ∉ M := (Finset.mem_sdiff.mp hj₀U).2
        have hj₀ne : j₀ ≠ i := (Finset.mem_erase.mp hj₀i).1
        have hj₀le : rowAfter m ((Finset.univ.erase i).erase j₀) (fun l => lam * G (X j₀ - X l)) ≤ T₀ := by
          by_contra hcon
          push Not at hcon
          apply hj₀M
          rw [hMdef, mem_marked_iff, hk1]
          exact ⟨hj₀ne, hcon⟩
        obtain ⟨T'', hT'', hT''c, hT''e⟩ := rowAfter_exists m ((Finset.univ.erase i).erase j₀)
          (fun l => lam * G (X j₀ - X l))
        have hj₀T'' : j₀ ∉ T'' := fun h => by simpa using hT'' h
        have hT'sub : insert j₀ T'' ⊆ Finset.univ.erase i :=
          Finset.insert_subset hj₀i (hT''.trans (Finset.erase_subset _ _))
        have hT'c : (insert j₀ T'').card ≤ k := by
          rw [Finset.card_insert_of_notMem hj₀T'']; omega
        have h1 := rowAfter_le_sum_sdiff k (Finset.univ.erase i) (fun j => lam * G (z - X j))
          (fun l => hv z l) (insert j₀ T'') hT'sub hT'c
        have hsplit : ∑ j ∈ (Finset.univ.erase i) \ insert j₀ T'', lam * G (z - X j) ≤
            ∑ j ∈ M, lam * G (z - X j) +
              ∑ j ∈ ((Finset.univ.erase i) \ M) \ insert j₀ T'', lam * G (z - X j) := by
          have hdisj : Disjoint M (((Finset.univ.erase i) \ M) \ insert j₀ T'') := by
            rw [Finset.disjoint_left]
            intro x hx hx'
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx').1).2 hx
          rw [← Finset.sum_union hdisj]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            rw [Finset.mem_sdiff] at hx
            rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
            by_cases hxM : x ∈ M
            · exact Or.inl hxM
            · exact Or.inr ⟨⟨hx.1, hxM⟩, hx.2⟩
          · intro x _ _; exact hv z x
        have h2 : ∑ j ∈ ((Finset.univ.erase i) \ M) \ insert j₀ T'', lam * G (z - X j) ≤
            D * rowAfter m ((Finset.univ.erase i).erase j₀) (fun l => lam * G (X j₀ - X l)) := by
          rw [hT''e]
          refine sum_le_D hD hlam X z (X j₀) _ _ ?_ ?_ ?_
          · intro l hl
            rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_insert, not_or] at hl
            obtain ⟨⟨hl1, hl2⟩, hl3, hl4⟩ := hl
            rw [Finset.mem_sdiff, Finset.mem_erase]
            exact ⟨⟨hl3, hl1⟩, hl4⟩
          · intro l hl
            rw [Finset.mem_sdiff, Finset.mem_sdiff] at hl
            exact tri_near (hmin l (Finset.mem_sdiff.mpr hl.1))
          · intro l _
            exact mul_nonneg hDpos.le (hv _ _)
        have h3 : D * rowAfter m ((Finset.univ.erase i).erase j₀) (fun l => lam * G (X j₀ - X l)) ≤
            D * T₀ := mul_le_mul_of_nonneg_left hj₀le hDpos.le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hU
        have hMeq : M = Finset.univ.erase i := Finset.Subset.antisymm hMsub hU
        have h1 := rowAfter_le_sum_sdiff k (Finset.univ.erase i) (fun j => lam * G (z - X j))
          (fun l => hv z l) ∅ (Finset.empty_subset _) (by simp)
        rw [Finset.sdiff_empty] at h1
        rw [hMeq]
        linarith
    unfold markPot
    linarith

theorem sel_nearest_mark {d N : ℕ} {G : Torus d → ℝ} (hG0 : ∀ x, 0 ≤ G x) {D : ℝ}
    (hD : Doubling G D) {lam : ℝ} (hlam : 0 ≤ lam)
    {k : ℕ} (hk : 1 ≤ k) (X : Config d N) (i j : Fin N) (hji : j ≠ i)
    (hnear : ∀ p, p ≠ i → torusDist (X i - X j) ≤ torusDist (X i - X p)) :
    rowTail G lam k Finset.univ X i ≤ D * rowTail G lam (k - 1) (Finset.univ.erase i) X j := by
  classical
  have hv : ∀ (c : Torus d) (l : Fin N), 0 ≤ lam * G (c - X l) :=
    fun c l => mul_nonneg hlam (hG0 _)
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hk1 : k - 1 = m := by omega
  obtain ⟨T'', hT'', hT''c, hT''e⟩ := rowAfter_exists m ((Finset.univ.erase i).erase j)
    (fun l => lam * G (X j - X l))
  have hjE : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
  have hjT'' : j ∉ T'' := fun h => by simpa using hT'' h
  have hT'sub : insert j T'' ⊆ Finset.univ.erase i :=
    Finset.insert_subset hjE (hT''.trans (Finset.erase_subset _ _))
  have hT'c : (insert j T'').card ≤ k := by
    rw [Finset.card_insert_of_notMem hjT'']; omega
  have h1 := rowAfter_le_sum_sdiff k (Finset.univ.erase i) (fun l => lam * G (X i - X l))
    (fun l => hv _ l) (insert j T'') hT'sub hT'c
  have hptw : ∀ l ∈ (Finset.univ.erase i).erase j,
      torusDist (X j - X l) ≤ 2 * torusDist (X i - X l) := fun l hl =>
    tri_near (hnear l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1)
  have h2 : ∑ l ∈ (Finset.univ.erase i) \ insert j T'', lam * G (X i - X l) ≤
      D * ∑ l ∈ ((Finset.univ.erase i).erase j) \ T'', lam * G (X j - X l) := by
    have hA : ∀ l ∈ (Finset.univ.erase i) \ insert j T'', l ∈ (Finset.univ.erase i).erase j := by
      intro l hl
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hl
      rw [Finset.mem_erase]
      exact ⟨hl.2.1, hl.1⟩
    refine sum_le_D hD hlam X (X i) (X j) _ _ ?_ (fun l hl => hptw l (hA l hl)) ?_
    · intro l hl
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hl
      rw [Finset.mem_sdiff, Finset.mem_erase]
      exact ⟨⟨hl.2.1, hl.1⟩, hl.2.2⟩
    · intro l hl
      have hl' := (Finset.mem_sdiff.mp hl).1
      exact (hv _ _).trans (pt_le hD hlam X (X i) (X j) l (hptw l hl'))
  unfold rowTail
  rw [hk1, hT''e]
  exact h1.trans h2

end Mark

end UniformLSI.Lib.Seeds

end
