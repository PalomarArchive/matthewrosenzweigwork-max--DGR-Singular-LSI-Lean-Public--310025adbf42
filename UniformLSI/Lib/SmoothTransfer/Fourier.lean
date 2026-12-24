module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.Defs

/-!
# Fourier coefficients of the positive-definite kernel

Under `hKF`, `K̂(k)` is real (`= fcoef K k`), even in `k`, and nonnegative for `k ≠ 0`.
Under `hKs`, the series defining `D_K` and `L_K` converge, every finite partial sum of
`Σ_k √(w_k K̂(k)) (1 + 2√2π|k|)` (`0 ≤ w ≤ 1`, `k ≠ 0`) is at most `D_K`, and every finite
partial sum of `Σ_k 4π² w_k K̂(k) (k·v)²` is at most `L_K² |v|²`.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexOrder

namespace UniformLSI.Lib.SmoothTransfer

open UniformLSI

variable {d : ℕ} {K : Torus d → ℝ}

theorem mFourierCoeff_eq_fcoef
    (hKF : ∀ k, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k)
    (k : Fin d → ℤ) : UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k = (fcoef K k : ℂ) := by
  refine Complex.ext (by simp [fcoef]) ?_
  simp only [Complex.ofReal_im]
  by_cases hk : k = 0
  · subst hk
    unfold UnitAddTorus.mFourierCoeff
    simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul]
    rw [integral_complex_ofReal]
    simp
  · exact (Complex.nonneg_iff.1 (hKF k hk)).2.symm

theorem fcoef_neg (K : Torus d → ℝ) (k : Fin d → ℤ) : fcoef K (-k) = fcoef K k := by
  have h : UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) (-k) =
      (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k) := by
    unfold UnitAddTorus.mFourierCoeff
    rw [← integral_conj]
    congr 1
    funext t
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, UnitAddTorus.mFourier_neg,
      Complex.conj_conj, neg_neg]
  unfold fcoef
  rw [h, Complex.conj_re]

theorem fcoef_nonneg
    (hKF : ∀ k, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k)
    {k : Fin d → ℤ} (hk : k ≠ 0) : 0 ≤ fcoef K k :=
  (Complex.nonneg_iff.1 (hKF k hk)).1

/-! ### Summability -/

section Summ

variable (hKF : ∀ k, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k)
  (hKs : Summable fun k : Fin d → ℤ => (1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k))
include hKF hKs

omit hKF in
theorem summable_defect_terms : Summable fun k : Fin d → ℤ =>
    if k = 0 then (0 : ℝ) else (1 + 2 * Real.sqrt 2 * Real.pi * Real.sqrt (freqSq k)) *
      Real.sqrt (fcoef K k) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (hKs.mul_left (1 + 2 * Real.sqrt 2 * Real.pi))
  · split_ifs
    · exact le_rfl
    · positivity
  · split_ifs
    · positivity
    · have h1 : 0 ≤ Real.sqrt (freqSq k) := Real.sqrt_nonneg _
      have h2 : 0 ≤ Real.sqrt (fcoef K k) := Real.sqrt_nonneg _
      have h3 : 0 ≤ 2 * Real.sqrt 2 * Real.pi := by positivity
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ h2
      nlinarith

omit hKF in
theorem summable_sq_terms : Summable fun k : Fin d → ℤ =>
    ((1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k)) ^ 2 := by
  have h0 : ∀ k : Fin d → ℤ, 0 ≤ (1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k) := fun k =>
    by positivity
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
    (hKs.mul_left (∑' k, (1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k)))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hKs.le_tsum k fun j _ => h0 j) (h0 k)

omit hKs in
theorem lip_term_le (k : Fin d → ℤ) (w : Fin d → ℝ) :
    0 ≤ 4 * Real.pi ^ 2 * fcoef K k * (∑ j, (k j : ℝ) * w j) ^ 2 ∧
      4 * Real.pi ^ 2 * fcoef K k * (∑ j, (k j : ℝ) * w j) ^ 2 ≤
        4 * Real.pi ^ 2 * ((1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k)) ^ 2 *
          ∑ j, w j ^ 2 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero]
    refine ⟨by simp, ?_⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hf := fcoef_nonneg hKF hk
  refine ⟨by positivity, ?_⟩
  have hcs : (∑ j, (k j : ℝ) * w j) ^ 2 ≤ freqSq k * ∑ j, w j ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => (k j : ℝ)) w
    simpa [freqSq] using this
  have hfs : fcoef K k * freqSq k ≤ ((1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hf]
    have h1 : freqSq k ≤ (1 + Real.sqrt (freqSq k)) ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ freqSq k by unfold freqSq; positivity)
      nlinarith [Real.sqrt_nonneg (freqSq k)]
    nlinarith
  have hw : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  calc 4 * Real.pi ^ 2 * fcoef K k * (∑ j, (k j : ℝ) * w j) ^ 2
      ≤ 4 * Real.pi ^ 2 * fcoef K k * (freqSq k * ∑ j, w j ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = 4 * Real.pi ^ 2 * (fcoef K k * freqSq k) * ∑ j, w j ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem summable_lip_terms (w : Fin d → ℝ) : Summable fun k : Fin d → ℤ =>
    4 * Real.pi ^ 2 * fcoef K k * (∑ j, (k j : ℝ) * w j) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun k => (lip_term_le hKF k w).1)
    (fun k => (lip_term_le hKF k w).2) ?_
  exact ((summable_sq_terms hKs).mul_left (4 * Real.pi ^ 2)).mul_right _

/-- `Σ_k 4π² K̂(k) (k·w)² ≤ L_K² |w|²`. -/
theorem tsum_lip_le (w : Fin d → ℝ) :
    ∑' k : Fin d → ℤ, 4 * Real.pi ^ 2 * fcoef K k * (∑ j, (k j : ℝ) * w j) ^ 2 ≤
      fourierLip K ^ 2 * ∑ j, w j ^ 2 := by
  set B := ∑' k : Fin d → ℤ, 4 * Real.pi ^ 2 * ((1 + Real.sqrt (freqSq k)) *
    Real.sqrt (fcoef K k)) ^ 2
  have hbdd : BddAbove (Set.range fun v : {v : EuclideanSpace ℝ (Fin d) // ‖v‖ ≤ 1} =>
      Real.sqrt (∑' k : Fin d → ℤ, 4 * Real.pi ^ 2 * fcoef K k *
        (∑ j, (k j : ℝ) * v.1 j) ^ 2)) := by
    refine ⟨Real.sqrt B, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    have hv : ∑ j, v.1 j ^ 2 ≤ 1 := by
      have h := v.2
      have h2 : ‖v.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v.1]
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    refine (summable_lip_terms hKF hKs _).tsum_le_tsum (fun k => ?_)
      ((summable_sq_terms hKs).mul_left _)
    refine (lip_term_le hKF k _).2.trans ?_
    calc _ ≤ 4 * Real.pi ^ 2 * ((1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k)) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := mul_one _
  have hL0 : 0 ≤ fourierLip K := by
    have h0 : ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by simp
    exact (Real.sqrt_nonneg _).trans (le_ciSup hbdd ⟨0, h0⟩)
  set s := ∑ j, w j ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases hs0.eq_or_lt with h0 | hpos
  · have hw : ∀ j, w j = 0 := fun j => by
      have := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j)) |>.1 h0.symm j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    simp [hw, ← h0]
  set r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs0
  let v : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm fun j => w j / r
  have hvj : ∀ j, v j = w j / r := fun j => rfl
  have hvn : ‖v‖ ≤ 1 := by
    have : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, hvj, div_pow, ← Finset.sum_div, ← hs, hr2]
      exact div_self hpos.ne'
    nlinarith [norm_nonneg v]
  have hle := le_ciSup hbdd ⟨v, hvn⟩
  simp only at hle
  have hsum : ∑' k : Fin d → ℤ, 4 * Real.pi ^ 2 * fcoef K k * (∑ j, (k j : ℝ) * w j) ^ 2 =
      s * ∑' k : Fin d → ℤ, 4 * Real.pi ^ 2 * fcoef K k * (∑ j, (k j : ℝ) * v j) ^ 2 := by
    rw [← tsum_mul_left]
    congr 1
    funext k
    have : ∑ j, (k j : ℝ) * w j = r * ∑ j, (k j : ℝ) * v j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hvj]; field_simp
    rw [this, mul_pow, hr2]
    ring
  have hT0 : 0 ≤ ∑' k : Fin d → ℤ, 4 * Real.pi ^ 2 * fcoef K k * (∑ j, (k j : ℝ) * v j) ^ 2 :=
    tsum_nonneg fun k => (lip_term_le hKF k _).1
  have hT : ∑' k : Fin d → ℤ, 4 * Real.pi ^ 2 * fcoef K k * (∑ j, (k j : ℝ) * v j) ^ 2 ≤
      fourierLip K ^ 2 := by
    have := Real.sq_sqrt hT0
    rw [← this]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [hsum, mul_comm]
  exact mul_le_mul_of_nonneg_right hT hs0

/-- Finite weighted partial sums of the Lipschitz series. -/
theorem sum_lip_le (M : Finset (Fin d → ℤ)) (W : (Fin d → ℤ) → ℝ)
    (hW1 : ∀ m, W m ≤ 1) (w : Fin d → ℝ) :
    ∑ m ∈ M, 4 * Real.pi ^ 2 * (W m * fcoef K m) * (∑ j, (m j : ℝ) * w j) ^ 2 ≤
      fourierLip K ^ 2 * ∑ j, w j ^ 2 := by
  refine le_trans ?_ (tsum_lip_le hKF hKs w)
  refine le_trans (Finset.sum_le_sum fun m _ => ?_)
    ((summable_lip_terms hKF hKs w).sum_le_tsum M fun m _ => (lip_term_le hKF m w).1)
  have h := (lip_term_le hKF m w).1
  have : 4 * Real.pi ^ 2 * (W m * fcoef K m) * (∑ j, (m j : ℝ) * w j) ^ 2 =
      W m * (4 * Real.pi ^ 2 * fcoef K m * (∑ j, (m j : ℝ) * w j) ^ 2) := by ring
  rw [this]
  exact mul_le_of_le_one_left h (hW1 m)

/-- Finite weighted partial sums of the defect series. -/
theorem sum_defect_le (M : Finset (Fin d → ℤ)) (hM : ∀ m ∈ M, m ≠ 0) (W : (Fin d → ℤ) → ℝ)
    (hW1 : ∀ m, W m ≤ 1) :
    ∑ m ∈ M, (1 + 2 * Real.sqrt 2 * Real.pi * Real.sqrt (freqSq m)) *
      Real.sqrt (W m * fcoef K m) ≤ fourierDefect K := by
  have hnn : ∀ k : Fin d → ℤ, 0 ≤ (if k = 0 then (0 : ℝ) else
      (1 + 2 * Real.sqrt 2 * Real.pi * Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k)) := by
    intro k; split_ifs
    · exact le_rfl
    · positivity
  refine le_trans ?_ ((summable_defect_terms hKs).sum_le_tsum M fun k _ => hnn k)
  refine Finset.sum_le_sum fun m hm => ?_
  simp only [hM m hm, ↓reduceIte]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.sqrt_le_sqrt ?_
  by_cases hm0 : 0 ≤ fcoef K m
  · exact mul_le_of_le_one_left hm0 (hW1 m)
  · exact absurd (fcoef_nonneg hKF (hM m hm)) hm0

end Summ

end UniformLSI.Lib.SmoothTransfer
