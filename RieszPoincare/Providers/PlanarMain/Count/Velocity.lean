module

/-
Graph nodes `lm:count#velocity` (construction, L4944–L4960), `eq:rough-velocity-bounds`
(L4961–L4964) and `eq:rough-B-rank` (L5013–L5028) of App. B.

Projected first coordinates are real numbers `t i ∈ [0,1)`. Bins are `I_ℓ = [ℓ/J, (ℓ+1)/J)`,
`ℓ : Fin J` (0-indexed), and `F_ℓ(t) = J ∫_0^t 1_{I_ℓ}` is written in closed form
`min (max (J t - ℓ) 0) 1` (equal for `t ∈ [0,1]`).
-/
public import RieszPoincare.Providers.PlanarMain.Count.SoftMax

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.Planar

open Finset

/-- `F_ℓ(t) = r^{-1} ∫_0^t 1_{I_ℓ}` with `r = 1/J`, in closed form. -/
noncomputable def binRamp (J : ℕ) (ℓ : Fin J) (t : ℝ) : ℝ :=
  min (max ((J : ℝ) * t - ℓ) 0) 1

lemma binRamp_nonneg (J : ℕ) (ℓ : Fin J) (t : ℝ) : 0 ≤ binRamp J ℓ t :=
  le_min (le_max_right _ _) zero_le_one

lemma binRamp_le_one (J : ℕ) (ℓ : Fin J) (t : ℝ) : binRamp J ℓ t ≤ 1 := min_le_right _ _

lemma binRamp_mono (J : ℕ) (ℓ : Fin J) : Monotone (binRamp J ℓ) := by
  intro a b hab
  unfold binRamp
  gcongr

/-- The bin-correction `A_i = ∑_ℓ w_ℓ F_ℓ(t_i) - t_i` for weights `w` (in App. B,
`w = p^{-i}`). -/
noncomputable def binCorr (J : ℕ) (w : Fin J → ℝ) (t : ℝ) : ℝ :=
  ∑ ℓ, w ℓ * binRamp J ℓ t - t

/-- The rank correction `B_i = N⁻¹ ∑_{j ≠ i} (1/2 - {t_i - t_j})`. -/
noncomputable def rankCorr {N : ℕ} (t : Fin N → ℝ) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, (1 / 2 - Int.fract (t i - t j))

/-- Bin index `ℓ(t) = ⌊J t⌋` (clamped to `J - 1`). -/
noncomputable def binIndex (J : ℕ) [NeZero J] (x : ℝ) : Fin J :=
  ⟨min (Nat.floor ((J : ℝ) * x)) (J - 1), by have := NeZero.pos J; omega⟩

/-- Deleted soft-max weights `p^{-i}_ℓ` at `λ`. -/
noncomputable def delWeights {N : ℕ} (J : ℕ) [NeZero J] (lam : ℝ) (t : Fin N → ℝ) (i : Fin N) :
    Fin J → ℝ :=
  softmaxWeight lam (binCountDel (fun k => binIndex J (t k)) i)

/-- The first-coordinate velocity `V_i = A_i + B_i + 3/2` of `lm:count#velocity`. -/
noncomputable def roughVelocity {N : ℕ} (J : ℕ) [NeZero J] (lam : ℝ) (t : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  binCorr J (delWeights J lam t i) (t i) + rankCorr t i + 3 / 2

lemma binCorr_bounds (J : ℕ) (w : Fin J → ℝ) (hw0 : ∀ ℓ, 0 ≤ w ℓ) (hw1 : ∑ ℓ, w ℓ = 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : |binCorr J w t| ≤ 1 := by
  unfold binCorr
  have hlo : 0 ≤ ∑ ℓ, w ℓ * binRamp J ℓ t :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (hw0 ℓ) (binRamp_nonneg _ _ _)
  have hhi : ∑ ℓ, w ℓ * binRamp J ℓ t ≤ 1 := by
    calc ∑ ℓ, w ℓ * binRamp J ℓ t ≤ ∑ ℓ, w ℓ * 1 :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (binRamp_le_one _ _ _) (hw0 ℓ)
      _ = 1 := by simp [hw1]
  rw [abs_le]; constructor <;> linarith

lemma rankCorr_abs_le {N : ℕ} (t : Fin N → ℝ) (i : Fin N) : |rankCorr t i| ≤ 1 / 2 := by
  unfold rankCorr
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact i.elim0
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ j ∈ univ.erase i, |1 / 2 - Int.fract (t i - t j)| ≤ 1 / 2 := by
    intro j _
    have h0 := Int.fract_nonneg (t i - t j)
    have h1 := Int.fract_lt_one (t i - t j)
    rw [abs_le]; constructor <;> linarith
  have hcard : ((univ.erase i).card : ℝ) ≤ N := by
    rw [Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_le N 1
  rw [abs_mul, abs_inv, abs_of_pos hNpos]
  calc (N : ℝ)⁻¹ * |∑ j ∈ univ.erase i, (1 / 2 - Int.fract (t i - t j))|
      ≤ (N : ℝ)⁻¹ * ∑ j ∈ univ.erase i, (1 / 2 : ℝ) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ 1 / 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, inv_mul_le_iff₀ hNpos]
        nlinarith

/-- **`eq:rough-velocity-bounds`**: `|A_i| ≤ 1`, `|B_i| ≤ 1/2`, `0 ≤ V_i ≤ 3`. -/
theorem rough_velocity_bounds {N : ℕ} (J : ℕ) [NeZero J] (lam : ℝ) (t : Fin N → ℝ)
    (ht : ∀ k, 0 ≤ t k ∧ t k < 1) (i : Fin N) :
    |binCorr J (delWeights J lam t i) (t i)| ≤ 1 ∧ |rankCorr t i| ≤ 1 / 2 ∧
    0 ≤ roughVelocity J lam t i ∧ roughVelocity J lam t i ≤ 3 := by
  have : Nonempty (Fin J) := ⟨⟨0, NeZero.pos J⟩⟩
  have hA := binCorr_bounds J (delWeights J lam t i) (fun ℓ => softmaxWeight_nonneg _ _ _)
    (sum_softmaxWeight _ _) (t i) (ht i).1 (ht i).2
  have hB := rankCorr_abs_le t i
  refine ⟨hA, hB, ?_, ?_⟩ <;> unfold roughVelocity <;> rw [abs_le] at hA hB <;>
    linarith [hA.1, hA.2, hB.1, hB.2]

/-- Per-particle identity behind the rank formula: with `u = {x}`, `δ = {y}`,
`{-x} - {y - x} = 1_{0 < u ≤ δ} - δ`. -/
lemma fract_neg_sub_fract_sub (x y : ℝ) :
    Int.fract (-x) - Int.fract (y - x) =
      (if 0 < Int.fract x ∧ Int.fract x ≤ Int.fract y then 1 else 0) - Int.fract y := by
  set u := Int.fract x with hu
  set δ := Int.fract y with hδ
  have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hu1 : u < 1 := Int.fract_lt_one x
  have hδ0 : 0 ≤ δ := Int.fract_nonneg y
  have hδ1 : δ < 1 := Int.fract_lt_one y
  have hyx : Int.fract (y - x) = if u ≤ δ then δ - u else δ - u + 1 := by
    rw [Int.fract_eq_iff]
    split_ifs with h
    · refine ⟨by linarith, by linarith, ⌊y⌋ - ⌊x⌋, ?_⟩
      push_cast; rw [hu, hδ, Int.fract, Int.fract]; ring
    · refine ⟨by linarith, by linarith, ⌊y⌋ - ⌊x⌋ - 1, ?_⟩
      push_cast; rw [hu, hδ, Int.fract, Int.fract]; ring
  rw [hyx]
  by_cases hu0' : u = 0
  · have h0 : Int.fract (-x) = 0 := by rw [Int.fract_neg_eq_zero]; exact hu0'
    rw [h0]
    have h1 : u ≤ δ := by rw [hu0']; exact hδ0
    have h2 : ¬ (0 < u ∧ u ≤ δ) := by rw [hu0']; simp
    rw [if_pos h1, if_neg h2, hu0']; ring
  · have h0 : Int.fract (-x) = 1 - u := Int.fract_neg hu0'
    rw [h0]
    have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0')
    by_cases h1 : u ≤ δ
    · rw [if_pos h1, if_pos ⟨hupos, h1⟩]; ring
    · rw [if_neg h1, if_neg (fun h => h1 h.2)]; ring

/-- **`eq:rough-B-rank`**: for every configuration and labels `i, j`, with
`δ = {t_j - t_i}` the length of the positively oriented arc from `t_i` to `t_j` and
`k = #{ℓ : 0 < {t_ℓ - t_i} ≤ δ}` the number of projected positions on that arc (excluding
`t_i`, including `t_j`): `B_j - B_i = k/N - δ`. (No distinctness is needed in this form.) -/
theorem rough_B_rank {N : ℕ} (t : Fin N → ℝ) (i j : Fin N) :
    rankCorr t j - rankCorr t i =
      ((univ.filter fun ℓ => 0 < Int.fract (t ℓ - t i) ∧
          Int.fract (t ℓ - t i) ≤ Int.fract (t j - t i)).card : ℝ) / N -
        Int.fract (t j - t i) := by
  have hN : (0 : ℝ) < N := by
    have : 0 < N := Fin.pos i; exact_mod_cast this
  -- full sums
  have hfull : ∀ m : Fin N, rankCorr t m =
      (N : ℝ)⁻¹ * (∑ ℓ, (1 / 2 - Int.fract (t m - t ℓ)) - 1 / 2) := by
    intro m
    unfold rankCorr
    rw [← Finset.add_sum_erase _ _ (mem_univ m)]
    simp
  rw [hfull, hfull, ← mul_sub]
  have hsum : (∑ ℓ, (1 / 2 - Int.fract (t j - t ℓ)) - 1 / 2) -
      (∑ ℓ, (1 / 2 - Int.fract (t i - t ℓ)) - 1 / 2) =
      ∑ ℓ, (Int.fract (-(t ℓ - t i)) - Int.fract ((t j - t i) - (t ℓ - t i))) := by
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have e1 : -(t ℓ - t i) = t i - t ℓ := by ring
    have e2 : (t j - t i) - (t ℓ - t i) = t j - t ℓ := by ring
    rw [e1, e2]; ring
  rw [hsum]
  simp_rw [fract_neg_sub_fract_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  field_simp

end RieszPoincare.Providers.Planar
