module

public import Mathlib
public import UniformLSI.Lib.Sparse.Factor
public import UniformLSI.Lib.PosSplit.Gauss

/-!
# Counting for `prop:sparse-jumps`

The near sets `{k ≠ i, j : d(y, x_k) < ρ}`, the pigeonhole for the retained neighbour, the
`≤ b` multiplicity of the cutoff supports, and the `≤ 3` dyadic multiplicity.
-/

@[expose] public section

open MeasureTheory

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

variable {d N : ℕ}

theorem ite_pos' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem torusDist_tri (x y z : Torus d) :
    torusDist (x - z) ≤ torusDist (x - y) + torusDist (y - z) := by
  have := torusDist_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

theorem torusDist_comm (x y : Torus d) : torusDist (x - y) = torusDist (y - x) := by
  rw [← torusDist_neg, neg_sub]

open Classical in
/-- The labels other than `i, j` within distance `< ρ` of `y`. -/
def nearSet (X : Config d N) (i j : Fin N) (y : Torus d) (ρ : ℝ) : Finset (Fin N) :=
  (pairO i j).filter fun k => torusDist (y - X k) < ρ

theorem nearSet_mono (X : Config d N) (i j : Fin N) {y y' : Torus d} {ρ δ : ℝ}
    (h : torusDist (y' - y) ≤ δ) : nearSet X i j y ρ ⊆ nearSet X i j y' (ρ + δ) := by
  intro k hk
  classical
  simp only [nearSet, Finset.mem_filter] at hk ⊢
  refine ⟨hk.1, ?_⟩
  have := torusDist_tri y' y (X k)
  linarith [hk.2]

theorem nearSet_mono_radius (X : Config d N) (i j : Fin N) (y : Torus d) {ρ ρ' : ℝ}
    (h : ρ ≤ ρ') : nearSet X i j y ρ ⊆ nearSet X i j y ρ' := by
  intro k hk
  classical
  simp only [nearSet, Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hk.2.trans_le h⟩

/-- Pigeonhole: if at least `b` labels other than `i, j` are within `ρ` of `x_i` and also
`r_ij < ρ`, then some label outside a deletion set of size `≤ b` is within `ρ`. -/
theorem exists_retained (X : Config d N) {i j : Fin N} (hij : i ≠ j) {ρ : ℝ} {b : ℕ}
    (hn : ¬ (nearSet X i j (X i) ρ).card < b) (hr : torusDist (X i - X j) < ρ)
    {D : Finset (Fin N)} (hDb : D.card ≤ b) :
    ∃ k ∈ Finset.univ.erase i \ D, torusDist (X i - X k) < ρ := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : insert j (nearSet X i j (X i) ρ) ⊆ D := by
    intro k hk
    by_contra hkD
    rcases Finset.mem_insert.1 hk with rfl | hk'
    · exact absurd hr (not_lt.2 (hcon k (Finset.mem_sdiff.2
        ⟨Finset.mem_erase.2 ⟨fun h => hij h.symm, Finset.mem_univ _⟩, hkD⟩)))
    · simp only [nearSet, Finset.mem_filter] at hk'
      have hk1 := mem_pairO hk'.1
      exact absurd hk'.2 (not_lt.2 (hcon k (Finset.mem_sdiff.2
        ⟨Finset.mem_erase.2 ⟨hk1.1, Finset.mem_univ _⟩, hkD⟩)))
  have hj : j ∉ nearSet X i j (X i) ρ := by
    simp only [nearSet, Finset.mem_filter, not_and]
    intro hj
    exact absurd rfl (mem_pairO hj).2
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hj] at this
  omega

/-- The cutoff support condition `ℓ/2 ≤ r_ij ≤ 3ℓ`, fewer than `b` labels within `9ℓ`. -/
def supp (X : Config d N) (i j : Fin N) (b : ℕ) (ℓ : ℝ) : Prop :=
  ℓ / 2 ≤ torusDist (X i - X j) ∧ torusDist (X i - X j) ≤ 3 * ℓ ∧
    (nearSet X i j (X i) (9 * ℓ)).card < b

open Classical in
/-- At most `b` labels `j` carry a cutoff at `i` (at any positive scale). -/
theorem card_supp_j_le (X : Config d N) (i : Fin N) (b : ℕ) (Ls : Finset ℝ)
    (hLs : ∀ ℓ ∈ Ls, 0 < ℓ) :
    ((Finset.univ.erase i).filter fun j => ∃ ℓ ∈ Ls, supp X i j b ℓ).card ≤ b := by
  classical
  set T := (Finset.univ.erase i).filter fun j => ∃ ℓ ∈ Ls, supp X i j b ℓ with hT
  rcases T.eq_empty_or_nonempty with hE | hne
  · rw [hE]; exact Nat.zero_le _
  obtain ⟨j0, hj0, hmax⟩ := T.exists_max_image (fun j => torusDist (X i - X j)) hne
  have hj0' := hj0
  rw [hT, Finset.mem_filter, Finset.mem_erase] at hj0'
  obtain ⟨⟨hj0i, -⟩, ℓ0, hℓ0, h1, h2, h3⟩ := hj0'
  have hℓpos := hLs ℓ0 hℓ0
  have hsub : T.erase j0 ⊆ nearSet X i j0 (X i) (9 * ℓ0) := by
    intro j hj
    have hj' := hj
    rw [Finset.mem_erase] at hj'
    have hjT := hj'.2
    rw [hT, Finset.mem_filter, Finset.mem_erase] at hjT
    simp only [nearSet, Finset.mem_filter, pairO, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨⟨hj'.1, hjT.1.1⟩, ?_⟩
    have := hmax j hj'.2
    linarith
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hj0] at this
  omega

open Classical in
/-- At most `b` centres `i` carry a cutoff towards a fixed `j` at a fixed scale. -/
theorem card_supp_i_le (X : Config d N) (j : Fin N) (b : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ((Finset.univ.erase j).filter fun i => supp X i j b ℓ).card ≤ b := by
  classical
  set T := (Finset.univ.erase j).filter fun i => supp X i j b ℓ with hT
  rcases T.eq_empty_or_nonempty with hE | ⟨i1, hi1⟩
  · rw [hE]; exact Nat.zero_le _
  have hi1' := hi1
  rw [hT, Finset.mem_filter, Finset.mem_erase] at hi1'
  obtain ⟨⟨hi1j, -⟩, -, h12, h13⟩ := hi1'
  have hsub : T.erase i1 ⊆ nearSet X i1 j (X i1) (9 * ℓ) := by
    intro i hi
    have hi' := hi
    rw [Finset.mem_erase] at hi'
    have hiT := hi'.2
    rw [hT, Finset.mem_filter, Finset.mem_erase] at hiT
    obtain ⟨⟨hij, -⟩, -, h22, -⟩ := hiT
    simp only [nearSet, Finset.mem_filter, pairO, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨⟨hij, hi'.1⟩, ?_⟩
    have := torusDist_tri (X i1) (X j) (X i)
    rw [torusDist_comm (X j) (X i)] at this
    linarith
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hi1] at this
  omega

/-- The dyadic scales `ℓ_k = L / 2^k`. -/
def dyad (L : ℝ) (k : ℕ) : ℝ := L / 2 ^ k

theorem dyad_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < dyad L k := by
  unfold dyad; positivity

theorem dyad_le {L : ℝ} (hL : 0 < L) (k : ℕ) : dyad L k ≤ L := by
  unfold dyad
  exact div_le_self hL.le (one_le_pow₀ (by norm_num))

theorem dyad_succ (L : ℝ) (k : ℕ) : dyad L (k + 1) = dyad L k / 2 := by
  unfold dyad; rw [pow_succ, div_div]

theorem dyad_add (L : ℝ) (k m : ℕ) : dyad L (k + m) = dyad L k / 2 ^ m := by
  unfold dyad; rw [pow_add, div_div]

/-- At most three dyadic scales with `ℓ/2 ≤ r ≤ 3ℓ`. -/
theorem card_dyad_le (L r : ℝ) (hL : 0 < L) (hr : 0 < r) (K : Finset ℕ) :
    (K.filter fun k => dyad L k / 2 ≤ r ∧ r ≤ 3 * dyad L k).card ≤ 3 := by
  classical
  set T := K.filter fun k => dyad L k / 2 ≤ r ∧ r ≤ 3 * dyad L k with hT
  rcases T.eq_empty_or_nonempty with hE | hne
  · rw [hE]; exact Nat.zero_le _
  set m := T.min' hne with hm
  have hsub : T ⊆ Finset.Icc m (m + 2) := by
    intro k hk
    have hmk : m ≤ k := T.min'_le k hk
    refine Finset.mem_Icc.2 ⟨hmk, ?_⟩
    by_contra hlt
    push Not at hlt
    have hmT : m ∈ T := T.min'_mem hne
    rw [hT, Finset.mem_filter] at hk hmT
    obtain ⟨e, he⟩ : ∃ e, k = m + 3 + e := ⟨k - (m + 3), by omega⟩
    have h1 : dyad L k = dyad L m / 2 ^ (3 + e) := by rw [he, add_assoc, dyad_add]
    have hpow : (8 : ℝ) ≤ 2 ^ (3 + e) := by
      rw [pow_add]; norm_num
      exact one_le_pow₀ (by norm_num)
    have hdm := dyad_pos hL m
    have h2 : dyad L k ≤ dyad L m / 8 := by
      rw [h1]; exact div_le_div_of_nonneg_left hdm.le (by norm_num) hpow
    have := hk.2.2
    have := hmT.2.1
    linarith
  calc T.card ≤ (Finset.Icc m (m + 2)).card := Finset.card_le_card hsub
    _ = 3 := by rw [Nat.card_Icc]; omega

end

end UniformLSI.Lib.Sparse
