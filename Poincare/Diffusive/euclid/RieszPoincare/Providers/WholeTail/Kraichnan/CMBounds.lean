import RieszPoincare.Providers.WholeTail.Kraichnan.EnvelopeFields
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Bounds on `c_M` (source L2066–L2067: `0 ≤ c_M ≤ c_∞ < ∞`, monotone in `M`)

`c_M = ((d−1)/d) ∫_{1≤|k|≤M} |k|^{-d-ξ} dk` is nonnegative, nondecreasing in `M`, and bounded
uniformly in `M` by `cInf n ξ = ((d−1)/d) 2^{d+ξ} ∫ (1+|k|)^{-(d+ξ)} dk < ∞` for `ξ > 0`.
-/

open MeasureTheory Set Filter Topology

namespace RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma annW_nonneg (ξ M r : ℝ) : 0 ≤ annW n ξ M r := by
  unfold annW
  by_cases hr : r ∈ Icc 1 M
  · rw [indicator_of_mem hr]; exact Real.rpow_nonneg (by linarith [hr.1]) _
  · rw [indicator_of_notMem hr]

lemma annW_mono (ξ : ℝ) {M M' : ℝ} (hM : M ≤ M') (r : ℝ) : annW n ξ M r ≤ annW n ξ M' r := by
  unfold annW
  by_cases hr : r ∈ Icc 1 M
  · have hr' : r ∈ Icc 1 M' := ⟨hr.1, hr.2.trans hM⟩
    rw [indicator_of_mem hr, indicator_of_mem hr']
  · rw [indicator_of_notMem hr]; exact annW_nonneg (n := n) ξ M' r

lemma cM_nonneg (ξ M : ℝ) : 0 ≤ cM n ξ M := by
  unfold cM
  exact mul_nonneg (by positivity) (integral_nonneg fun k => annW_nonneg ξ M _)

lemma cM_mono {ξ : ℝ} (hξ : 0 ≤ ξ) {M M' : ℝ} (hM : M ≤ M') : cM n ξ M ≤ cM n ξ M' := by
  unfold cM
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_annW hξ M) (integrable_annW hξ M')
    fun k => annW_mono ξ hM _) (by positivity)

/-- The uniform bound `c_∞`. -/
noncomputable def cInf (n : ℕ) (ξ : ℝ) : ℝ :=
  (n : ℝ) / (n + 1) * (2 ^ (((n + 1 : ℕ) : ℝ) + ξ) *
    ∫ k : E n, (1 + ‖k‖) ^ (-(((n + 1 : ℕ) : ℝ) + ξ)))

lemma annW_le_bracket {ξ : ℝ} (hξ : 0 ≤ ξ) (M : ℝ) (k : E n) :
    annW n ξ M ‖k‖ ≤ 2 ^ (((n + 1 : ℕ) : ℝ) + ξ) * (1 + ‖k‖) ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) := by
  set r : ℝ := ((n + 1 : ℕ) : ℝ) + ξ
  have hr : 0 ≤ r := by positivity
  unfold annW
  by_cases hk : ‖k‖ ∈ Icc 1 M
  · rw [indicator_of_mem hk]
    have hk1 : 1 ≤ ‖k‖ := hk.1
    have hle : 1 + ‖k‖ ≤ 2 * ‖k‖ := by linarith
    have h1 : (2 * ‖k‖) ^ (-r) ≤ (1 + ‖k‖) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
    have h2 : (2 : ℝ) ^ r * (2 : ℝ) ^ (-r) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have h3 : 0 < (2 : ℝ) ^ r := by positivity
    calc ‖k‖ ^ (-r) = (2 : ℝ) ^ r * ((2 : ℝ) ^ (-r) * ‖k‖ ^ (-r)) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ 2 ^ r * (1 + ‖k‖) ^ (-r) := mul_le_mul_of_nonneg_left h1 h3.le
  · rw [indicator_of_notMem hk]; positivity

lemma integrable_bracket {ξ : ℝ} (hξ : 0 < ξ) :
    Integrable fun k : E n => (1 + ‖k‖) ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) := by
  apply integrable_one_add_norm
  rw [finrank_euclideanSpace, Fintype.card_fin]
  push_cast; linarith

/-- **`c_M ≤ c_∞` uniformly in `M`.** -/
theorem cM_le_cInf {ξ : ℝ} (hξ : 0 < ξ) (M : ℝ) : cM n ξ M ≤ cInf n ξ := by
  unfold cM cInf
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]
  exact integral_mono (integrable_annW hξ.le M) ((integrable_bracket hξ).const_mul _)
    fun k => annW_le_bracket hξ.le M k

end RieszPoincare.WholeTail.Kraichnan
