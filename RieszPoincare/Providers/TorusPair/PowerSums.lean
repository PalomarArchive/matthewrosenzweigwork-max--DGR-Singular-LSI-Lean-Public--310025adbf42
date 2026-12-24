module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# One-dimensional power-sum estimates (helpers for `lem:pair#covariance-norm`)

`∑_{m ≥ 1} m^{-1-ξ} min(1, m² r²) ≤ C r^ξ` for `0 < ξ < 2`, via telescoping
(mean value theorem for `t ↦ t^q`).
-/

open Real Finset

namespace RieszPoincare.Providers.TorusPair

lemma rpow_mvt (q x : ℝ) (hx : 0 < x) :
    ∃ c ∈ Set.Ioo x (x + 1), (x + 1) ^ q - x ^ q = q * c ^ (q - 1) := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (fun t => t ^ q) (fun t => q * t ^ (q - 1))
    (lt_add_one x)
    (fun t ht => (Real.continuousAt_rpow_const _ _
      (Or.inl (show (0 : ℝ) < t by linarith [ht.1]).ne')).continuousWithinAt)
    (fun t ht => Real.hasDerivAt_rpow_const (Or.inl (show (0 : ℝ) < t by linarith [ht.1]).ne'))
  refine ⟨c, hc, ?_⟩
  rw [h]; simp

/-- Head telescoping: `(m+1)^{q-1} ≤ (2/q)((m+1)^q - m^q)` for `0 < q < 2`. -/
lemma head_step {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) (m : ℕ) :
    ((m : ℝ) + 1) ^ (q - 1) ≤ 2 / q * (((m : ℝ) + 1) ^ q - (m : ℝ) ^ q) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.zero_rpow hq0.ne']
    rw [le_div_iff₀ hq0]; linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨c, hc, h⟩ := rpow_mvt q m hm'
  rw [h]
  have hc0 : 0 < c := hm'.trans hc.1
  rcases le_or_gt q 1 with hq1 | hq1
  · -- `q ≤ 1`: `c^{q-1} ≥ (m+1)^{q-1}`
    have : ((m : ℝ) + 1) ^ (q - 1) ≤ c ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos hc0 hc.2.le (by linarith)
    have h2 : 2 / q * (q * c ^ (q - 1)) = 2 * c ^ (q - 1) := by field_simp
    rw [h2]
    have : 0 ≤ c ^ (q - 1) := (Real.rpow_pos_of_pos hc0 _).le
    linarith
  · -- `q > 1`: `(m+1)^{q-1} ≤ (2m)^{q-1} ≤ 2 c^{q-1}`
    have h1 : ((m : ℝ) + 1) ^ (q - 1) ≤ (2 * c) ^ (q - 1) := by
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith [hc.1]
    have h3 : (2 * c) ^ (q - 1) ≤ 2 * c ^ (q - 1) := by
      rw [Real.mul_rpow (by norm_num) hc0.le]
      gcongr
      calc (2 : ℝ) ^ (q - 1) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := by simp
    have h2 : 2 / q * (q * c ^ (q - 1)) = 2 * c ^ (q - 1) := by field_simp
    rw [h2]; linarith

lemma head_sum {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) (L : ℕ) :
    ∑ m ∈ range L, ((m : ℝ) + 1) ^ (q - 1) ≤ 2 / q * (L : ℝ) ^ q := by
  induction L with
  | zero => simp [Real.zero_rpow hq0.ne']
  | succ L ih =>
    rw [sum_range_succ]
    have := head_step hq0 hq2 L
    push_cast
    linarith

/-- Tail telescoping: `(m+1)^{-1-ξ} ≤ ξ⁻¹ (m^{-ξ} - (m+1)^{-ξ})` for `m ≥ 1`. -/
lemma tail_step {ξ : ℝ} (hξ : 0 < ξ) {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1) ^ (-1 - ξ) ≤ ξ⁻¹ * ((m : ℝ) ^ (-ξ) - ((m : ℝ) + 1) ^ (-ξ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨c, hc, h⟩ := rpow_mvt (-ξ) m hm'
  have hc0 : 0 < c := hm'.trans hc.1
  have e : (m : ℝ) ^ (-ξ) - ((m : ℝ) + 1) ^ (-ξ) = ξ * c ^ (-ξ - 1) := by linarith
  rw [e, ← mul_assoc, inv_mul_cancel₀ hξ.ne', one_mul, show -1 - ξ = -ξ - 1 by ring]
  exact Real.rpow_le_rpow_of_nonpos hc0 hc.2.le (by linarith)

lemma tail_sum {ξ : ℝ} (hξ : 0 < ξ) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-1 - ξ) ≤ ξ⁻¹ * (n : ℝ) ^ (-ξ) := by
  have key : ∀ M, n ≤ M → ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-1 - ξ) ≤
      ξ⁻¹ * ((n : ℝ) ^ (-ξ) - (M : ℝ) ^ (-ξ)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hnM ih =>
      rw [sum_Ico_succ_top hnM]
      have := tail_step hξ (hn.trans hnM)
      push_cast
      linarith
  rcases le_or_gt n M with h | h
  · have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ (-ξ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have := key M h
    have : 0 ≤ ξ⁻¹ := (inv_pos.mpr hξ).le
    nlinarith
  · rw [Finset.Ico_eq_empty_of_le h.le, sum_empty]
    exact mul_nonneg (inv_pos.mpr hξ).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma full_sum {ξ : ℝ} (hξ : 0 < ξ) (M : ℕ) :
    ∑ m ∈ range M, ((m : ℝ) + 1) ^ (-1 - ξ) ≤ 1 + ξ⁻¹ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp; positivity
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hM]
  have := tail_sum hξ (le_refl 1) M
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, Nat.cast_one] at this ⊢
  linarith

/-- **1D estimate.** For `0 < ξ < 2` there is `C` with
`∑_{m<M} (m+1)^{-1-ξ} min(1, (m+1)² r²) ≤ C r^ξ` for all `r ≥ 0`, `M`. -/
theorem powerSum_min_le {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → ∀ M : ℕ,
      ∑ m ∈ range M, ((m : ℝ) + 1) ^ (-1 - ξ) * min 1 (((m : ℝ) + 1) ^ 2 * r ^ 2) ≤
        C * r ^ ξ := by
  set q := 2 - ξ with hq
  have hq0 : 0 < q := by linarith
  have hq2 : q < 2 := by linarith
  refine ⟨max (1 + ξ⁻¹) (2 / q + 4 * ξ⁻¹), le_max_of_le_left (by positivity), ?_⟩
  intro r hr M
  have hterm0 : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1) ^ (-1 - ξ) * min 1 (((m : ℝ) + 1) ^ 2 * r ^ 2) :=
    fun m => mul_nonneg (Real.rpow_nonneg (by positivity) _) (le_min zero_le_one (by positivity))
  rcases eq_or_lt_of_le hr with rfl | hr0
  · simp [Real.zero_rpow hξ0.ne']
  rcases le_or_gt 1 r with hr1 | hr1
  · -- `r ≥ 1`
    have hb : ∑ m ∈ range M, ((m : ℝ) + 1) ^ (-1 - ξ) * min 1 (((m : ℝ) + 1) ^ 2 * r ^ 2) ≤
        ∑ m ∈ range M, ((m : ℝ) + 1) ^ (-1 - ξ) :=
      sum_le_sum fun m _ => mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
        (min_le_left _ _)
    have h1 : (1 : ℝ) ≤ r ^ ξ := Real.one_le_rpow hr1 hξ0.le
    calc _ ≤ _ := hb
      _ ≤ 1 + ξ⁻¹ := full_sum hξ0 M
      _ ≤ (1 + ξ⁻¹) * r ^ ξ := by nlinarith [inv_pos.mpr hξ0]
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · -- `0 < r < 1`
    set L := ⌊r⁻¹⌋₊ with hL
    have hLr : (L : ℝ) ≤ r⁻¹ := Nat.floor_le (by positivity)
    have hL1 : 1 ≤ L := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_inv_iff₀.mpr ⟨hr0, hr1.le⟩)
    have hLr2 : r⁻¹ < L + 1 := Nat.lt_floor_add_one _
    have hL2 : (2 * r)⁻¹ ≤ L := by
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      rw [mul_inv]; nlinarith [inv_pos.mpr hr0]
    rw [← sum_filter_add_sum_filter_not (range M) (fun m => m < L)]
    have hhead : ∑ m ∈ (range M).filter (fun m => m < L),
        ((m : ℝ) + 1) ^ (-1 - ξ) * min 1 (((m : ℝ) + 1) ^ 2 * r ^ 2) ≤ 2 / q * r ^ ξ := by
      calc _ ≤ ∑ m ∈ (range M).filter (fun m => m < L), ((m : ℝ) + 1) ^ (q - 1) * r ^ 2 := by
            refine sum_le_sum fun m _ => ?_
            have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            calc ((m : ℝ) + 1) ^ (-1 - ξ) * min 1 (((m : ℝ) + 1) ^ 2 * r ^ 2)
                ≤ ((m : ℝ) + 1) ^ (-1 - ξ) * (((m : ℝ) + 1) ^ 2 * r ^ 2) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg hp.le _)
              _ = ((m : ℝ) + 1) ^ (q - 1) * r ^ 2 := by
                  rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hp]
                  congr 2; push_cast; ring
        _ ≤ ∑ m ∈ range L, ((m : ℝ) + 1) ^ (q - 1) * r ^ 2 := by
            refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun m _ _ => by positivity)
            simp only [Finset.mem_filter, Finset.mem_range] at hm
            exact Finset.mem_range.2 hm.2
        _ = r ^ 2 * ∑ m ∈ range L, ((m : ℝ) + 1) ^ (q - 1) := by rw [mul_sum]; simp [mul_comm]
        _ ≤ r ^ 2 * (2 / q * (L : ℝ) ^ q) := by gcongr; exact head_sum hq0 hq2 L
        _ ≤ r ^ 2 * (2 / q * (r⁻¹) ^ q) := by gcongr
        _ = 2 / q * r ^ ξ := by
            rw [Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le, hq]
            rw [show r ^ 2 * (2 / (2 - ξ) * r ^ (-(2 - ξ))) =
              2 / (2 - ξ) * (r ^ (2 : ℝ) * r ^ (-(2 - ξ))) by rw [Real.rpow_two]; ring]
            rw [← Real.rpow_add hr0]; congr 2; ring
    have htail : ∑ m ∈ (range M).filter (fun m => ¬ m < L),
        ((m : ℝ) + 1) ^ (-1 - ξ) * min 1 (((m : ℝ) + 1) ^ 2 * r ^ 2) ≤ 4 * ξ⁻¹ * r ^ ξ := by
      calc _ ≤ ∑ m ∈ Ico L M, ((m : ℝ) + 1) ^ (-1 - ξ) := by
            refine (sum_le_sum fun m _ => mul_le_of_le_one_right
              (Real.rpow_nonneg (by positivity) _) (min_le_left _ _)).trans ?_
            refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ =>
              Real.rpow_nonneg (by positivity) _
            simp only [Finset.mem_filter, Finset.mem_range, not_lt] at hm
            exact Finset.mem_Ico.2 ⟨hm.2, hm.1⟩
        _ ≤ ξ⁻¹ * (L : ℝ) ^ (-ξ) := tail_sum hξ0 hL1 M
        _ ≤ ξ⁻¹ * ((2 * r)⁻¹) ^ (-ξ) := by
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) hL2 (by linarith))
              (inv_pos.mpr hξ0).le
        _ = ξ⁻¹ * (2 ^ ξ * r ^ ξ) := by
            rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
              Real.mul_rpow (by norm_num) hr0.le]
        _ ≤ ξ⁻¹ * (4 * r ^ ξ) := by
            gcongr
            calc (2 : ℝ) ^ ξ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hξ2.le
              _ = 4 := by norm_num
        _ = 4 * ξ⁻¹ * r ^ ξ := by ring
    calc _ ≤ 2 / q * r ^ ξ + 4 * ξ⁻¹ * r ^ ξ := add_le_add hhead htail
      _ = (2 / q + 4 * ξ⁻¹) * r ^ ξ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end RieszPoincare.Providers.TorusPair
