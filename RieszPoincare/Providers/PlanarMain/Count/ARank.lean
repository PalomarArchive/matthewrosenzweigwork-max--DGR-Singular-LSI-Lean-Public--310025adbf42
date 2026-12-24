module

/-
Graph nodes `eq:rough-A-rank` (L5030–L5057) and `eq:rank` (L5059–L5061) of App. B:
along the positively oriented arc from `t_i` to `t_j` of length `δ`,
`A_j - A_i ≥ -δ` and hence `V_j - V_i ≥ k/N - 2δ`.
-/
public import RieszPoincare.Providers.PlanarMain.Count.Velocity

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.Planar

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exponential numerator/denominator form of a bump of one count. -/
lemma softmax_bump_aux (lam : ℝ) (n : ι → ℝ) (ℓ₀ : ι) (g : ι → ℝ) :
    let n' : ι → ℝ := fun ℓ => n ℓ + if ℓ = ℓ₀ then 1 else 0
    let a := (Real.exp lam - 1) * Real.exp (lam * n ℓ₀)
    (∑ ℓ, Real.exp (lam * n' ℓ) = ∑ ℓ, Real.exp (lam * n ℓ) + a) ∧
    (∑ ℓ, Real.exp (lam * n' ℓ) * g ℓ = ∑ ℓ, Real.exp (lam * n ℓ) * g ℓ + a * g ℓ₀) := by
  intro n' a
  have hterm : ∀ ℓ, Real.exp (lam * n' ℓ) =
      Real.exp (lam * n ℓ) + if ℓ = ℓ₀ then a else 0 := by
    intro ℓ
    simp only [n', a]
    split_ifs with h
    · subst h; rw [mul_add, mul_one, Real.exp_add]; ring
    · simp
  constructor
  · simp_rw [hterm]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  · simp_rw [hterm, add_mul]; rw [Finset.sum_add_distrib]
    congr 1
    simp [ite_mul]

/-- Raising the count of a bin where `g` is maximal raises the soft-max average of `g`. -/
theorem softmax_avg_bump_max [Nonempty ι] (lam : ℝ) (hlam : 0 ≤ lam) (n : ι → ℝ) (ℓ₀ : ι)
    (g : ι → ℝ) (hg : ∀ ℓ, g ℓ ≤ g ℓ₀) :
    ∑ ℓ, softmaxWeight lam n ℓ * g ℓ ≤
      ∑ ℓ, softmaxWeight lam (fun ℓ => n ℓ + if ℓ = ℓ₀ then 1 else 0) ℓ * g ℓ := by
  obtain ⟨hZ, hS⟩ := softmax_bump_aux lam n ℓ₀ g
  unfold softmaxWeight
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hZ, hS]
  set Z := ∑ ℓ, Real.exp (lam * n ℓ)
  set S := ∑ ℓ, Real.exp (lam * n ℓ) * g ℓ
  set a := (Real.exp lam - 1) * Real.exp (lam * n ℓ₀)
  have hZpos : 0 < Z := softmax_denom_pos lam n
  have ha : 0 ≤ a := mul_nonneg (by linarith [Real.add_one_le_exp lam]) (Real.exp_pos _).le
  have hSZ : S ≤ Z * g ℓ₀ := by
    simp only [S, Z, Finset.sum_mul]
    exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hg ℓ) (Real.exp_pos _).le
  rw [div_le_div_iff₀ hZpos (by linarith)]
  nlinarith

/-- Raising the count of a bin where `g` is minimal lowers the soft-max average of `g`. -/
theorem softmax_avg_bump_min [Nonempty ι] (lam : ℝ) (hlam : 0 ≤ lam) (n : ι → ℝ) (ℓ₀ : ι)
    (g : ι → ℝ) (hg : ∀ ℓ, g ℓ₀ ≤ g ℓ) :
    ∑ ℓ, softmaxWeight lam (fun ℓ => n ℓ + if ℓ = ℓ₀ then 1 else 0) ℓ * g ℓ ≤
      ∑ ℓ, softmaxWeight lam n ℓ * g ℓ := by
  have h := softmax_avg_bump_max lam hlam n ℓ₀ (fun ℓ => -g ℓ) (fun ℓ => neg_le_neg (hg ℓ))
  simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h
  exact h

/-- Counts with two particles deleted. -/
noncomputable def binCountDel2 {N : ℕ} (b : Fin N → ι) (i j : Fin N) (ℓ : ι) : ℝ :=
  ((univ.filter fun k => k ≠ i ∧ k ≠ j ∧ b k = ℓ).card : ℝ)

lemma binCountDel_eq_del2 {N : ℕ} (b : Fin N → ι) (i j : Fin N) (hij : i ≠ j) :
    binCountDel b i = fun ℓ => binCountDel2 b i j ℓ + if ℓ = b j then 1 else 0 := by
  funext ℓ
  unfold binCountDel binCountDel2
  split_ifs with h
  · have : (univ.filter fun k => k ≠ i ∧ b k = ℓ) =
        insert j (univ.filter fun k => k ≠ i ∧ k ≠ j ∧ b k = ℓ) := by
      ext k; by_cases hk : k = j
      · subst hk; simp [h, Ne.symm hij]
      · simp [hk]
    rw [this, Finset.card_insert_of_notMem (by simp)]; push_cast; ring
  · simp only [add_zero]
    have hfe : (univ.filter fun k => k ≠ i ∧ b k = ℓ) =
        (univ.filter fun k => k ≠ i ∧ k ≠ j ∧ b k = ℓ) := by
      ext k; by_cases hk : k = j
      · subst hk; simp [Ne.symm h]
      · simp [hk]
    rw [hfe]

lemma binCountDel_eq_of_same_bin {N : ℕ} (b : Fin N → ι) (i j : Fin N) (h : b i = b j) :
    binCountDel b i = binCountDel b j := by
  funext ℓ
  by_cases hij : i = j
  · rw [hij]
  rw [binCountDel_eq_del2 b i j hij, binCountDel_eq_del2 b j i (Ne.symm hij)]
  simp only [h]
  unfold binCountDel2
  have hfe : (univ.filter fun k => k ≠ i ∧ k ≠ j ∧ b k = ℓ) =
      (univ.filter fun k => k ≠ j ∧ k ≠ i ∧ b k = ℓ) := by
    ext k; simp [and_left_comm]
  rw [hfe]

/-! ### Bin geometry -/

lemma binIndex_spec (J : ℕ) [NeZero J] (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ((binIndex J x : ℕ) : ℝ) ≤ J * x ∧ J * x < (binIndex J x : ℕ) + 1 := by
  have hJ : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  have hJx : 0 ≤ (J : ℝ) * x := by positivity
  have hfl : Nat.floor ((J : ℝ) * x) ≤ J - 1 := by
    have : (J : ℝ) * x < J := by nlinarith
    have h2 := Nat.floor_lt hJx |>.2 this
    omega
  have heq : (binIndex J x : ℕ) = Nat.floor ((J : ℝ) * x) := by
    simp [binIndex, min_eq_left hfl]
  rw [heq]
  exact ⟨Nat.floor_le hJx, Nat.lt_floor_add_one _⟩

lemma binIndex_mono (J : ℕ) [NeZero J] {x y : ℝ} (hxy : x ≤ y) : binIndex J x ≤ binIndex J y := by
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  show (binIndex J x : ℕ) ≤ binIndex J y
  simp only [binIndex]
  exact min_le_min_right _ (Nat.floor_mono (mul_le_mul_of_nonneg_left hxy hJ))

lemma binRamp_eq_one_of_lt (J : ℕ) [NeZero J] (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (ℓ : Fin J) (hℓ : ℓ < binIndex J x) : binRamp J ℓ x = 1 := by
  have := (binIndex_spec J x hx0 hx1).1
  have h : ((ℓ : ℕ) : ℝ) + 1 ≤ (binIndex J x : ℕ) := by exact_mod_cast hℓ
  unfold binRamp
  rw [min_eq_right]
  exact le_max_of_le_left (by linarith)

lemma binRamp_eq_zero_of_gt (J : ℕ) [NeZero J] (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (ℓ : Fin J) (hℓ : binIndex J x < ℓ) : binRamp J ℓ x = 0 := by
  have := (binIndex_spec J x hx0 hx1).2
  have h : ((binIndex J x : ℕ) : ℝ) + 1 ≤ (ℓ : ℕ) := by exact_mod_cast hℓ
  unfold binRamp
  rw [max_eq_right (by linarith)]
  simp

/-- **`eq:rough-A-rank`**: with `δ = {t_j - t_i}` (positively oriented arc),
`A_j - A_i ≥ -δ`. -/
theorem rough_A_rank {N : ℕ} (J : ℕ) [NeZero J] (lam : ℝ) (hlam : 0 ≤ lam) (t : Fin N → ℝ)
    (ht : ∀ k, 0 ≤ t k ∧ t k < 1) (i j : Fin N) :
    -Int.fract (t j - t i) ≤
      binCorr J (delWeights J lam t j) (t j) - binCorr J (delWeights J lam t i) (t i) := by
  have : Nonempty (Fin J) := ⟨⟨0, NeZero.pos J⟩⟩
  set b : Fin N → Fin J := fun k => binIndex J (t k) with hb
  -- weighted averages
  set Sj := ∑ ℓ, delWeights J lam t j ℓ * binRamp J ℓ (t j)
  set Si := ∑ ℓ, delWeights J lam t i ℓ * binRamp J ℓ (t i)
  have havg : ∀ (w : Fin J → ℝ), (∀ ℓ, 0 ≤ w ℓ) → ∑ ℓ, w ℓ = 1 → ∀ x,
      0 ≤ ∑ ℓ, w ℓ * binRamp J ℓ x ∧ ∑ ℓ, w ℓ * binRamp J ℓ x ≤ 1 := by
    intro w hw0 hw1 x
    refine ⟨Finset.sum_nonneg fun ℓ _ => mul_nonneg (hw0 ℓ) (binRamp_nonneg _ _ _), ?_⟩
    calc ∑ ℓ, w ℓ * binRamp J ℓ x ≤ ∑ ℓ, w ℓ * 1 :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (binRamp_le_one _ _ _) (hw0 ℓ)
      _ = 1 := by simp [hw1]
  have hSj := havg (delWeights J lam t j) (fun ℓ => softmaxWeight_nonneg _ _ _) (sum_softmaxWeight _ _) (t j)
  have hSi := havg (delWeights J lam t i) (fun ℓ => softmaxWeight_nonneg _ _ _) (sum_softmaxWeight _ _) (t i)
  show -Int.fract (t j - t i) ≤ (Sj - t j) - (Si - t i)
  obtain ⟨hi0, hi1⟩ := ht i
  obtain ⟨hj0, hj1⟩ := ht j
  rcases lt_or_ge (t j) (t i) with hlt | hle
  · -- the arc crosses zero
    have : Int.fract (t j - t i) = t j - t i + 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩
    rw [this]; linarith [hSj.1, hSi.2]
  · have hfr : Int.fract (t j - t i) = t j - t i := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rw [hfr]
    suffices Si ≤ Sj by linarith
    have hmono : ∀ w : Fin J → ℝ, (∀ ℓ, 0 ≤ w ℓ) →
        ∑ ℓ, w ℓ * binRamp J ℓ (t i) ≤ ∑ ℓ, w ℓ * binRamp J ℓ (t j) := fun w hw0 =>
      Finset.sum_le_sum fun ℓ _ =>
        mul_le_mul_of_nonneg_left (binRamp_mono J ℓ hle) (hw0 ℓ)
    by_cases hbin : b i = b j
    · have hw : delWeights J lam t i = delWeights J lam t j := by
        unfold delWeights; rw [binCountDel_eq_of_same_bin b i j hbin]
      simp only [Si, Sj, hw]
      exact hmono _ (fun ℓ => softmaxWeight_nonneg _ _ _)
    · have hij : i ≠ j := fun h => hbin (by rw [h])
      have hblt : b i < b j := lt_of_le_of_ne (binIndex_mono J hle) hbin
      set n2 := binCountDel2 b i j
      -- `p^{-j}` adds particle `i` back to the doubly deleted counts
      have hj' : delWeights J lam t j =
          softmaxWeight lam (fun ℓ => n2 ℓ + if ℓ = b i then 1 else 0) := by
        unfold delWeights
        rw [binCountDel_eq_del2 b j i (Ne.symm hij)]
        congr 1; funext ℓ; congr 1
        unfold n2 binCountDel2
        have hfe : (univ.filter fun k => k ≠ j ∧ k ≠ i ∧ b k = ℓ) =
            (univ.filter fun k => k ≠ i ∧ k ≠ j ∧ b k = ℓ) := by
          ext k; simp [and_left_comm]
        rw [hfe]
      have hi' : delWeights J lam t i =
          softmaxWeight lam (fun ℓ => n2 ℓ + if ℓ = b j then 1 else 0) := by
        unfold delWeights
        rw [binCountDel_eq_del2 b i j hij]
      have h1 : ∑ ℓ, softmaxWeight lam n2 ℓ * binRamp J ℓ (t j) ≤ Sj := by
        simp only [Sj, hj']
        refine softmax_avg_bump_max lam hlam n2 (b i) (fun ℓ => binRamp J ℓ (t j)) fun ℓ => ?_
        rw [binRamp_eq_one_of_lt J (t j) hj0 hj1 (b i) hblt]; exact binRamp_le_one _ _ _
      have h2 : Si ≤ ∑ ℓ, softmaxWeight lam n2 ℓ * binRamp J ℓ (t i) := by
        simp only [Si, hi']
        refine softmax_avg_bump_min lam hlam n2 (b j) (fun ℓ => binRamp J ℓ (t i)) fun ℓ => ?_
        rw [binRamp_eq_zero_of_gt J (t i) hi0 hi1 (b j) hblt]; exact binRamp_nonneg _ _ _
      exact h2.trans ((hmono _ (fun ℓ => softmaxWeight_nonneg _ _ _)).trans h1)

/-- **`eq:rank`**: `V_j - V_i ≥ k/N - 2δ` along the positively oriented arc, with `k` and `δ`
as in `rough_B_rank`. -/
theorem rough_rank {N : ℕ} (J : ℕ) [NeZero J] (lam : ℝ) (hlam : 0 ≤ lam) (t : Fin N → ℝ)
    (ht : ∀ k, 0 ≤ t k ∧ t k < 1) (i j : Fin N) :
    ((univ.filter fun ℓ => 0 < Int.fract (t ℓ - t i) ∧
          Int.fract (t ℓ - t i) ≤ Int.fract (t j - t i)).card : ℝ) / N -
        2 * Int.fract (t j - t i) ≤
      roughVelocity J lam t j - roughVelocity J lam t i := by
  have hA := rough_A_rank J lam hlam t ht i j
  have hB := rough_B_rank t i j
  unfold roughVelocity
  linarith

end RieszPoincare.Providers.Planar
