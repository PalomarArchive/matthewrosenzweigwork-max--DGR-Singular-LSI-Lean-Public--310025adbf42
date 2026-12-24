module

/-
Graph node `lm:count#rank-sum` (enumeration half, L5088–L5096): for pairwise distinct
projected positions, a fixed starting label has at most one successor of each cyclic rank
`k ∈ {1, …, N-1}`; combined with `lm_count_rank_sum` this bounds the summed singular
contributions by `N · N/(1-s)`.
-/
public import RieszPoincare.Providers.PlanarMain.Count.RankSum
public import RieszPoincare.Providers.PlanarMain.Count.Velocity

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.Planar

open Finset

/-- Cyclic rank `k(i,j) = #{ℓ : 0 < {t_ℓ - t_i} ≤ {t_j - t_i}}`. -/
noncomputable def arcCount {N : ℕ} (t : Fin N → ℝ) (i j : Fin N) : ℕ :=
  (univ.filter fun ℓ => 0 < Int.fract (t ℓ - t i) ∧
    Int.fract (t ℓ - t i) ≤ Int.fract (t j - t i)).card

lemma fract_sub_pos_of_ne {a b : ℝ} (ha : 0 ≤ a ∧ a < 1) (hb : 0 ≤ b ∧ b < 1) (h : a ≠ b) :
    0 < Int.fract (a - b) := by
  rcases (Int.fract_nonneg (a - b)).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    have hf := Int.self_sub_floor (a - b)
    set z : ℤ := ⌊a - b⌋
    have h1 : z < 1 := by
      have : (z : ℝ) < 1 := by linarith [ha.2, hb.1]
      exact_mod_cast this
    have h2 : -1 < z := by
      have : (-1 : ℝ) < z := by linarith [ha.1, hb.2]
      exact_mod_cast this
    have : z = 0 := by omega
    rw [this] at hf; simp at hf; exact h (by linarith)

lemma fract_sub_inj {a b c : ℝ} (ha : 0 ≤ a ∧ a < 1) (hb : 0 ≤ b ∧ b < 1)
    (h : Int.fract (a - c) = Int.fract (b - c)) : a = b := by
  have hfa := Int.self_sub_floor (a - c)
  have hfb := Int.self_sub_floor (b - c)
  have hz : a - b = ((⌊a - c⌋ - ⌊b - c⌋ : ℤ) : ℝ) := by push_cast; linarith
  set z : ℤ := ⌊a - c⌋ - ⌊b - c⌋
  have h1 : z < 1 := by have : (z : ℝ) < 1 := by linarith [ha.2, hb.1]
                        exact_mod_cast this
  have h2 : -1 < z := by have : (-1 : ℝ) < z := by linarith [ha.1, hb.2]
                         exact_mod_cast this
  have : z = 0 := by omega
  rw [this] at hz; simp at hz; linarith

/-- **Cyclic-rank enumeration**: for pairwise distinct positions in `[0,1)`, the map
`j ↦ k(i,j)` is injective on `j ≠ i` with values in `{1, …, N-1}`. -/
theorem arcCount_mapsTo_injOn {N : ℕ} (t : Fin N → ℝ) (ht : ∀ k, 0 ≤ t k ∧ t k < 1)
    (hinj : Function.Injective t) (i : Fin N) :
    Set.MapsTo (arcCount t i) (univ.erase i : Set (Fin N)) (Icc 1 (N - 1) : Set ℕ) ∧
    Set.InjOn (arcCount t i) (univ.erase i : Set (Fin N)) := by
  have hpos : ∀ j, j ≠ i → 0 < Int.fract (t j - t i) := fun j hj =>
    fract_sub_pos_of_ne (ht j) (ht i) (fun h => hj (hinj h))
  constructor
  · intro j hj
    have hj : j ≠ i := by simpa using hj
    simp only [coe_Icc, Set.mem_Icc]
    constructor
    · exact Finset.card_pos.2 ⟨j, by simp [hpos j hj]⟩
    · have hsub : (univ.filter fun ℓ => 0 < Int.fract (t ℓ - t i) ∧
          Int.fract (t ℓ - t i) ≤ Int.fract (t j - t i)) ⊆ univ.erase i := by
        intro ℓ hℓ
        simp only [mem_filter, mem_univ, true_and] at hℓ
        simp only [mem_erase, mem_univ, and_true]
        rintro rfl; simp at hℓ
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
      exact this
  · intro j hj j' hj' heq
    have hj : j ≠ i := by simpa using hj
    have hj' : j' ≠ i := by simpa using hj'
    by_contra hne
    have hfne : Int.fract (t j - t i) ≠ Int.fract (t j' - t i) := fun h =>
      hne (hinj (fract_sub_inj (ht j) (ht j') h))
    -- strict monotonicity of the count in the arc length
    have key : ∀ a b, a ≠ i → b ≠ i → Int.fract (t a - t i) < Int.fract (t b - t i) →
        arcCount t i a < arcCount t i b := by
      intro a b ha hb hlt
      apply Finset.card_lt_card
      refine ⟨fun ℓ hℓ => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hℓ ⊢
        exact ⟨hℓ.1, hℓ.2.trans hlt.le⟩
      · have : b ∈ univ.filter fun ℓ => 0 < Int.fract (t ℓ - t i) ∧
            Int.fract (t ℓ - t i) ≤ Int.fract (t b - t i) := by simp [hpos b hb]
        have := hsub this
        simp only [mem_filter, mem_univ, true_and] at this
        linarith [this.2]
    rcases lt_or_gt_of_ne hfne with h | h
    · exact absurd heq (key j j' hj hj' h).ne
    · exact absurd heq (key j' j hj' hj h).ne'

/-- Sum over successors is bounded by the sum over cyclic ranks. -/
theorem sum_succ_le_sum_rank {N : ℕ} (t : Fin N → ℝ) (ht : ∀ k, 0 ≤ t k ∧ t k < 1)
    (hinj : Function.Injective t) (i : Fin N) (φ : ℕ → ℝ) (hφ : ∀ k, 0 ≤ φ k) :
    ∑ j ∈ univ.erase i, φ (arcCount t i j) ≤ ∑ k ∈ Icc 1 (N - 1), φ k := by
  obtain ⟨hmaps, hinjOn⟩ := arcCount_mapsTo_injOn t ht hinj i
  rw [← Finset.sum_image (f := φ) (fun a ha b hb h => hinjOn ha hb h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      exact hmaps hj)
    (fun k _ _ => hφ k)

/-- **`lm:count#rank-sum`** (combined): for pairwise distinct positions and `0 < s < 1`,
`∑_i ∑_{j ≠ i} (N / k(i,j))^s ≤ N · (1-s)⁻¹ N`. -/
theorem lm_count_rank_sum_total {N : ℕ} (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (t : Fin N → ℝ)
    (ht : ∀ k, 0 ≤ t k ∧ t k < 1) (hinj : Function.Injective t) :
    ∑ i, ∑ j ∈ univ.erase i, ((N : ℝ) / arcCount t i j) ^ s ≤ N * ((1 - s)⁻¹ * N) := by
  calc ∑ i, ∑ j ∈ univ.erase i, ((N : ℝ) / arcCount t i j) ^ s
      ≤ ∑ _i : Fin N, ∑ k ∈ Icc 1 (N - 1), ((N : ℝ) / k) ^ s :=
        Finset.sum_le_sum fun i _ => sum_succ_le_sum_rank t ht hinj i
          (fun k => ((N : ℝ) / k) ^ s) (fun k => Real.rpow_nonneg (by positivity) _)
    _ ≤ ∑ _i : Fin N, (1 - s)⁻¹ * N :=
        Finset.sum_le_sum fun _ _ => lm_count_rank_sum s hs hs1 N
    _ = N * ((1 - s)⁻¹ * N) := by simp

end RieszPoincare.Providers.Planar
