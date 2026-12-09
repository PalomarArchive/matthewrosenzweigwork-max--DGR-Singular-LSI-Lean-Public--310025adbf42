module

public import Mathlib

/-!
# Deterministic covering for `prop:large-cluster-moments`

Abstract in a pseudo-metric `D` on the finite label set `Fin N`: given a radius profile `r` with
the growth property `(m/n)^ρ r_n ≤ r_m` (`m ≥ n ≥ K`), the labels `i` that are centres of a
qualifying ball (`≥ n` labels within `r_n`, `n ≥ K`) are covered by a disjoint family of label
clusters `A`, each of size `≥ K` and diameter `≤ 2 r_{|A|}`, with
`#centres ≤ 2^{1/ρ} Σ |A|`.
-/

@[expose] public section

open Finset

namespace UniformLSI.Lib.Cluster

noncomputable section

section Vitali

variable {N : ℕ} (D : Fin N → Fin N → ℝ)

/-- Greedy selection of disjoint balls in decreasing radius. -/
theorem vitali_select (h0 : ∀ i, D i i = 0) (hs : ∀ i j, D i j = D j i) (ρ : Fin N → ℝ) :
    ∀ Q : Finset (Fin N), (∀ i ∈ Q, 0 ≤ ρ i) → ∃ J ⊆ Q,
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → ρ i + ρ j < D i j) ∧
      (∀ i ∈ Q, ∃ j ∈ J, D i j ≤ 2 * ρ j) := by
  intro Q
  induction' hQ : Q.card using Nat.strong_induction_on with n ih generalizing Q
  intro hρ
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Q.exists_max_image ρ hne
  set Q' := Q.filter (fun i => ρ i + ρ i₀ < D i i₀) with hQ'
  have hi₀' : i₀ ∉ Q' := by
    simp only [hQ', mem_filter, h0]
    rintro ⟨_, h⟩
    linarith [hρ i₀ hi₀]
  have hsub : Q' ⊂ Q := ⟨filter_subset _ _, fun h => hi₀' (h hi₀)⟩
  obtain ⟨J', hJ'Q', hJ'd, hJ'c⟩ :=
    ih Q'.card (hQ ▸ card_lt_card hsub) Q' rfl (fun i hi => hρ i (filter_subset _ _ hi))
  have hJ'i₀ : i₀ ∉ J' := fun h => hi₀' (hJ'Q' h)
  have hJ'ρ : ∀ j ∈ J', ρ j + ρ i₀ < D j i₀ := fun j hj => (mem_filter.1 (hJ'Q' hj)).2
  refine ⟨insert i₀ J', ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hi₀
    · exact filter_subset _ _ (hJ'Q' hx)
  · intro i hi j hj hij
    rcases mem_insert.1 hi with h1 | h1 <;> rcases mem_insert.1 hj with h2 | h2
    · exact absurd (h1.trans h2.symm) hij
    · subst h1; rw [hs]; have := hJ'ρ j h2; linarith
    · subst h2; have := hJ'ρ i h1; linarith
    · exact hJ'd i h1 j h2 hij
  · intro i hi
    by_cases hiQ' : i ∈ Q'
    · obtain ⟨j, hj, hij⟩ := hJ'c i hiQ'
      exact ⟨j, mem_insert_of_mem hj, hij⟩
    · refine ⟨i₀, mem_insert_self _ _, ?_⟩
      have : ¬ (ρ i + ρ i₀ < D i i₀) := fun h => hiQ' (mem_filter.2 ⟨hi, h⟩)
      have := hmax i hi
      linarith

end Vitali

section Cover

variable {N : ℕ} (D : Fin N → Fin N → ℝ) (r : ℕ → ℝ) (K : ℕ)

/-- Number of labels within `t` of `i`. -/
def cnt (i : Fin N) (t : ℝ) : ℕ := (univ.filter fun j => D i j ≤ t).card

/-- `(i, n)` is a qualifying pair: `n ≥ K` and at least `n` labels lie within `r_n` of `i`. -/
def Qual (i : Fin N) (n : ℕ) : Prop := K ≤ n ∧ n ≤ cnt D i (r n)

theorem cnt_mono (i : Fin N) {s t : ℝ} (h : s ≤ t) : cnt D i s ≤ cnt D i t :=
  card_le_card (fun j hj => by
    simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj.trans h)

theorem cnt_le (i : Fin N) (t : ℝ) : cnt D i t ≤ N := by
  unfold cnt
  calc _ ≤ (univ : Finset (Fin N)).card := card_le_univ _
    _ = N := by simp

theorem exists_max_qual {i : Fin N} (h : ∃ n, Qual D r K i n) :
    ∃ n, Qual D r K i n ∧ ∀ m, Qual D r K i m → m ≤ n := by
  classical
  have hne : ((range (N + 1)).filter (fun n => Qual D r K i n)).Nonempty := by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (hn.2.trans (cnt_le D i _))), hn⟩⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image _ id hne
  refine ⟨n, (mem_filter.1 hn).2, fun m hm => hmax m ?_⟩
  exact mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (hm.2.trans (cnt_le D i _))), hm⟩

variable {D r K}

theorem tripling {ρ : ℝ} (hK : 1 ≤ K) (hρ : 0 < ρ) (hr0 : ∀ n, K ≤ n → 0 < r n)
    (hrat : ∀ m n : ℕ, K ≤ n → n ≤ m → ((m : ℝ) / n) ^ ρ * r n ≤ r m)
    {i : Fin N} {n : ℕ} (hq : Qual D r K i n) (hmax : ∀ m, Qual D r K i m → m ≤ n)
    {τ : ℝ} (hτ : 1 ≤ τ) :
    (cnt D i (τ * r n) : ℝ) ≤ τ ^ (1 / ρ) * n := by
  by_contra hcon
  push Not at hcon
  set m := cnt D i (τ * r n) with hm
  have hnK : K ≤ n := hq.1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hK hnK)
  have hrn := hr0 n hnK
  have hnm : n ≤ m := hq.2.trans (cnt_mono D i (by nlinarith))
  have hτ1 : 1 ≤ τ ^ (1 / ρ) := Real.one_le_rpow hτ (by positivity)
  have hlt : τ < ((m : ℝ) / n) ^ ρ := by
    have h1 : τ ^ (1 / ρ) < (m : ℝ) / n := by rw [lt_div_iff₀ hnpos]; exact hcon
    have h2 := Real.rpow_lt_rpow (by positivity) h1 hρ
    rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hρ.ne', Real.rpow_one] at h2
  have hrm : τ * r n < r m := by
    have := hrat m n hnK hnm
    nlinarith
  have hQm : Qual D r K i m := ⟨hnK.trans hnm, by
    rw [hm]; exact cnt_mono D i hrm.le⟩
  have := hmax m hQm
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast this
  nlinarith

/-- The covering family: disjoint clusters of size `≥ K` and diameter `≤ 2 r_{|A|}` carrying all
centres of qualifying balls, with `#centres ≤ 2^{1/ρ} Σ |A|`. -/
theorem cover_exists {ρ : ℝ} (hK : 1 ≤ K) (hρ : 0 < ρ) (hr0 : ∀ n, K ≤ n → 0 < r n)
    (hrat : ∀ m n : ℕ, K ≤ n → n ≤ m → ((m : ℝ) / n) ^ ρ * r n ≤ r m)
    (h0 : ∀ i, D i i = 0) (hs : ∀ i j, D i j = D j i)
    (ht : ∀ i j k, D i k ≤ D i j + D j k) :
    ∃ 𝒜 : Finset (Finset (Fin N)), (𝒜 : Set (Finset (Fin N))).PairwiseDisjoint id ∧
      (∀ A ∈ 𝒜, K ≤ A.card ∧ ∀ a ∈ A, ∀ a' ∈ A, D a a' ≤ 2 * r A.card) ∧
      ∀ S : Finset (Fin N), (∀ i ∈ S, ∃ n, Qual D r K i n) →
        (S.card : ℝ) ≤ (2 : ℝ) ^ (1 / ρ) * ∑ A ∈ 𝒜, (A.card : ℝ) := by
  classical
  set Q := univ.filter fun i => ∃ n, Qual D r K i n with hQ
  let nm : Fin N → ℕ := fun i =>
    if h : ∃ n, Qual D r K i n then Classical.choose (exists_max_qual D r K h) else 0
  have hnm : ∀ i ∈ Q, Qual D r K i (nm i) ∧ ∀ m, Qual D r K i m → m ≤ nm i := by
    intro i hi
    have h : ∃ n, Qual D r K i n := (mem_filter.1 hi).2
    simp only [nm, h, ↓reduceDIte]
    exact Classical.choose_spec (exists_max_qual D r K h)
  have hrnm : ∀ i ∈ Q, 0 < r (nm i) := fun i hi => hr0 _ (hnm i hi).1.1
  obtain ⟨J, hJQ, hJd, hJc⟩ := vitali_select D h0 hs (fun i => r (nm i)) Q
    (fun i hi => (hrnm i hi).le)
  let Aset : Fin N → Finset (Fin N) := fun j => univ.filter fun k => D j k ≤ r (nm j)
  have hAcard : ∀ j ∈ Q, (Aset j).card = nm j := by
    intro j hj
    obtain ⟨hq, hmx⟩ := hnm j hj
    have h1 := tripling hK hρ hr0 hrat hq hmx (le_refl (1 : ℝ))
    rw [one_mul, Real.one_rpow, one_mul] at h1
    have h2 : (cnt D j (r (nm j)) : ℝ) ≤ nm j := h1
    have h3 : nm j ≤ cnt D j (r (nm j)) := hq.2
    exact le_antisymm (by exact_mod_cast h2) h3
  have hjA : ∀ j ∈ Q, j ∈ Aset j := fun j hj => by
    simp only [Aset, mem_filter, mem_univ, true_and, h0]; exact (hrnm j hj).le
  have hAdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Aset i) (Aset j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro k hki hkj
    simp only [Aset, mem_filter, mem_univ, true_and] at hki hkj
    have := hJd i hi j hj hij
    have h3 := ht i k j
    have h4 := hs j k
    linarith
  have hinj : Set.InjOn Aset (J : Set (Fin N)) := by
    intro i hi j hj hAij
    by_contra hij
    have hd := hAdisj i hi j hj hij
    have h1 : i ∈ Aset i := hjA i (hJQ hi)
    exact Finset.disjoint_left.1 hd h1 (hAij ▸ h1)
  refine ⟨J.image Aset, ?_, ?_, ?_⟩
  · intro A hA B hB hne
    simp only [coe_image, Set.mem_image, mem_coe] at hA hB
    obtain ⟨i, hi, rfl⟩ := hA
    obtain ⟨j, hj, rfl⟩ := hB
    exact hAdisj i hi j hj (fun h => hne (h ▸ rfl))
  · intro A hA
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hA
    have hjQ := hJQ hj
    rw [hAcard j hjQ]
    refine ⟨(hnm j hjQ).1.1, fun a ha a' ha' => ?_⟩
    simp only [Aset, mem_filter, mem_univ, true_and] at ha ha'
    have h3 := ht a j a'
    have h4 := hs a j
    linarith
  · intro S hS
    have hsub : S ⊆ J.biUnion (fun j => univ.filter fun k => D j k ≤ 2 * r (nm j)) := by
      intro i hi
      have hiQ : i ∈ Q := mem_filter.2 ⟨mem_univ _, hS i hi⟩
      obtain ⟨j, hj, hij⟩ := hJc i hiQ
      exact mem_biUnion.2 ⟨j, hj, by simp only [mem_filter, mem_univ, true_and]; rw [hs]; exact hij⟩
    have hc1 : S.card ≤ ∑ j ∈ J, cnt D j (2 * r (nm j)) :=
      (card_le_card hsub).trans card_biUnion_le
    have hc2 : ((∑ j ∈ J, cnt D j (2 * r (nm j)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (1 / ρ) * ∑ j ∈ J, (nm j : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hq, hmx⟩ := hnm j (hJQ hj)
      exact tripling hK hρ hr0 hrat hq hmx (by norm_num : (1 : ℝ) ≤ 2)
    rw [Finset.sum_image hinj]
    have : ∑ j ∈ J, ((Aset j).card : ℝ) = ∑ j ∈ J, (nm j : ℝ) :=
      Finset.sum_congr rfl fun j hj => by rw [hAcard j (hJQ hj)]
    rw [this]
    exact (Nat.cast_le.2 hc1).trans hc2

end Cover

end

end UniformLSI.Lib.Cluster

end
