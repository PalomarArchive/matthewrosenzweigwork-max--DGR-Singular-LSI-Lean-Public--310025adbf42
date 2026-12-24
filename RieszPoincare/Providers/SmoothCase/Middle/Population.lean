module

public import RieszPoincare.Providers.SmoothCase.Middle.Select

@[expose] public section

set_option autoImplicit false

/-!
# Ball populations in terms of `L_{X_N}` (`eq:middle#cube-population-bounds`, source L939–L941)

"Covering each ball of radius `v ≥ r` with boundedly many grid cubes of comparable side bounds its
population by `C L_{X_N} N v^u`."  Proved for sup-balls (which contain the Euclidean balls of the
same radius) with the explicit constant `9^d 2^u`:

* `nQ_le_Lx_mul`: `n_Q ≤ L_{X_N} N R^u` for every cube of side `R = 2^{-i} ≥ r`;
* `card_ball_le_Lx`: `#{l : ‖x_l - z‖ < v} ≤ 9^d 2^u L_{X_N} N v^u` for `v ≥ r = 2^{-j}`.

These hold for every configuration (no event), as used in the integrated estimates of the core.
-/

open Finset Real
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly2

namespace RieszPoincare.Providers.SmoothCase.Middle

variable {d : ℕ}

/-- `n_Q ≤ L_{X_N} m_R`, `m_R = N R^u`, for every cube of side `R = 2^{-i}`, `i ≤ j`. -/
theorem nQ_le_Lx_mul {N : ℕ} (hN : 0 < N) (u : ℝ) {i j : ℕ} (hij : i ≤ j) {κ : Fin d → ℤ}
    (hκ : κ ∈ cellBox d i) (X : Fin N → UnitAddTorus (Fin d)) :
    nQ d i κ X ≤ Lx d u j X * mr N u i := by
  have hm : 0 < mr N u i := by unfold mr; positivity
  have hmem : (⟨i, κ⟩ : Σ _ : ℕ, Fin d → ℤ) ∈ levelCells d j :=
    Finset.mem_sigma.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hij), hκ⟩
  have h1 : nQ d i κ X / mr N u i ≤ Lx d u j X := by
    unfold Lx
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup' (fun p : Σ _ : ℕ, Fin d → ℤ => nQ d p.1 p.2 X / mr N u p.1) hmem
  rwa [div_le_iff₀ hm] at h1

/-- Cell counts are bounded by the corresponding `n_Q` bound, also for indices off the box. -/
lemma cellCount_le_Lx_mul {N : ℕ} (u : ℝ) {i j : ℕ} (hij : i ≤ j)
    (X : Fin N → UnitAddTorus (Fin d)) (κ : Fin d → ℤ) :
    (cellCount (torusIdx d) i X κ : ℝ) ≤ Lx d u j X * mr N u i := by
  by_cases h0 : cellCount (torusIdx d) i X κ = 0
  · rw [h0, Nat.cast_zero]
    exact mul_nonneg (le_trans zero_le_one (one_le_Lx u j X)) (mr_nonneg N u i)
  · have hne := h0
    unfold cellCount at hne
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hlκ : torusIdx d i (X l) = κ := by
      by_contra h; exact hl (if_neg h)
    have hN : 0 < N := Fin.pos l
    have hκ : κ ∈ cellBox d i := hlκ ▸ torusIdx_mem_cellBox i (X l)
    exact (cellCount_le_nQ i κ X).trans (nQ_le_Lx_mul hN u hij hκ X)

/-- Points within sup-distance `2^{-i}` of `z` lie in at most `9^d` level-`i` cells. -/
lemma card_near_le_sum {N : ℕ} (i : ℕ) (X : Fin N → UnitAddTorus (Fin d))
    (z : UnitAddTorus (Fin d)) :
    (univ.filter fun l => ‖X l - z‖ < ((2 : ℝ) ^ i)⁻¹).card ≤
      ∑ κ ∈ nearCells i z, cellCount (torusIdx d) i X κ := by
  classical
  calc (univ.filter fun l => ‖X l - z‖ < ((2 : ℝ) ^ i)⁻¹).card
      ≤ ∑ l, if torusIdx d i (X l) ∈ nearCells i z then 1 else 0 := by
        rw [card_filter]
        refine sum_le_sum fun l _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (torusIdx_mem_nearCells h1) h2
        · exact Nat.zero_le _
        · exact le_rfl
    _ = ∑ κ ∈ nearCells i z, cellCount (torusIdx d) i X κ := by
        unfold cellCount
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [sum_ite_eq]

/-- **Ball populations** (L939–L941): for `v ≥ r = 2^{-j}`, `u ≥ 0`,
`#{l : ‖x_l - z‖ < v} ≤ 9^d 2^u L_{X_N} N v^u`. -/
theorem card_ball_le_Lx {N : ℕ} {u : ℝ} (hu : 0 ≤ u) {j : ℕ} (X : Fin N → UnitAddTorus (Fin d))
    (z : UnitAddTorus (Fin d)) {v : ℝ} (hv : ((2 : ℝ) ^ j)⁻¹ ≤ v) :
    ((univ.filter fun l => ‖X l - z‖ < v).card : ℝ) ≤
      9 ^ d * 2 ^ u * Lx d u j X * N * v ^ u := by
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hL1 := one_le_Lx u j X
  have h9 : (1 : ℝ) ≤ 9 ^ d := one_le_pow₀ (by norm_num)
  have h2u : (1 : ℝ) ≤ 2 ^ u := Real.one_le_rpow (by norm_num) hu
  rcases le_or_gt 1 v with h1 | h1
  · -- large balls: at most `N` labels
    have hvu : (1 : ℝ) ≤ v ^ u := Real.one_le_rpow h1 hu
    have hc : ((univ.filter fun l => ‖X l - z‖ < v).card : ℝ) ≤ N := by
      exact_mod_cast (card_filter_le _ _).trans (by simp)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hA : (1 : ℝ) ≤ 9 ^ d * 2 ^ u * Lx d u j X := by
      have := mul_le_mul h9 h2u zero_le_one (by positivity)
      nlinarith
    calc ((univ.filter fun l => ‖X l - z‖ < v).card : ℝ) ≤ N := hc
      _ = 1 * N * 1 := by ring
      _ ≤ 9 ^ d * 2 ^ u * Lx d u j X * N * v ^ u := by gcongr
  · -- choose the level `i` with `v < 2^{-i} ≤ 2v`, `i < j`
    classical
    have hex : ∃ n : ℕ, ((2 : ℝ) ^ n)⁻¹ ≤ v := ⟨j, hv⟩
    have hnv : ((2 : ℝ) ^ Nat.find hex)⁻¹ ≤ v := Nat.find_spec hex
    have hnj : Nat.find hex ≤ j := Nat.find_min' hex hv
    have hn0 : Nat.find hex ≠ 0 := by
      intro h0; rw [h0] at hnv; simp at hnv; linarith
    obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
    rw [hi] at hnv hnj
    have hiv : v < ((2 : ℝ) ^ i)⁻¹ := by
      have := Nat.find_min hex (show i < Nat.find hex by omega)
      exact lt_of_not_ge this
    have hi2v : ((2 : ℝ) ^ i)⁻¹ ≤ 2 * v := by
      have e : ((2 : ℝ) ^ i)⁻¹ = 2 * ((2 : ℝ) ^ (i + 1))⁻¹ := by rw [pow_succ]; field_simp
      rw [e]; linarith
    have hij : i ≤ j := by omega
    have hsub : ((univ.filter fun l => ‖X l - z‖ < v).card : ℝ) ≤
        ((univ.filter fun l => ‖X l - z‖ < ((2 : ℝ) ^ i)⁻¹).card : ℝ) := by
      have hss : (univ.filter fun l => ‖X l - z‖ < v) ⊆
          (univ.filter fun l => ‖X l - z‖ < ((2 : ℝ) ^ i)⁻¹) := fun l hl =>
        mem_filter.2 ⟨(mem_filter.1 hl).1, lt_trans (mem_filter.1 hl).2 hiv⟩
      exact_mod_cast card_le_card hss
    have hcount : ((univ.filter fun l => ‖X l - z‖ < ((2 : ℝ) ^ i)⁻¹).card : ℝ) ≤
        ∑ κ ∈ nearCells i z, (cellCount (torusIdx d) i X κ : ℝ) := by
      exact_mod_cast card_near_le_sum i X z
    have hsum : ∑ κ ∈ nearCells i z, (cellCount (torusIdx d) i X κ : ℝ) ≤
        9 ^ d * (Lx d u j X * mr N u i) := by
      calc ∑ κ ∈ nearCells i z, (cellCount (torusIdx d) i X κ : ℝ)
          ≤ ∑ _κ ∈ nearCells i z, Lx d u j X * mr N u i :=
            sum_le_sum fun κ _ => cellCount_le_Lx_mul u hij X κ
        _ = (nearCells i z).card * (Lx d u j X * mr N u i) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ 9 ^ d * (Lx d u j X * mr N u i) := by
            gcongr
            · exact mul_nonneg (by linarith) (mr_nonneg N u i)
            · exact_mod_cast card_nearCells_le i z
    have hmr : mr N u i ≤ 2 ^ u * N * v ^ u := by
      unfold mr
      have := Real.rpow_le_rpow (by positivity) hi2v hu
      rw [Real.mul_rpow (by norm_num) hv0.le] at this
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    calc ((univ.filter fun l => ‖X l - z‖ < v).card : ℝ) ≤ 9 ^ d * (Lx d u j X * mr N u i) :=
          hsub.trans (hcount.trans hsum)
      _ ≤ 9 ^ d * (Lx d u j X * (2 ^ u * N * v ^ u)) := by
          gcongr
      _ = 9 ^ d * 2 ^ u * Lx d u j X * N * v ^ u := by ring

end RieszPoincare.Providers.SmoothCase.Middle
