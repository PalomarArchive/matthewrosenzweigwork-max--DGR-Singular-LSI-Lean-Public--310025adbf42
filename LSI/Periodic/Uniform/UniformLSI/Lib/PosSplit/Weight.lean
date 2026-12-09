module

public import Mathlib
public import UniformLSI.Lib.PosSplit.Defs

/-!
# The weight `w_R(t) = (1 - e^{-R²/t})^p`

Elementary bounds, integrability of `t^β w_R(t)` and the scaling identity behind
`M_R = M_p R^{d-s}`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

open UniformLSI

noncomputable section

section Elementary

variable {p : ℕ} {R t : ℝ}

theorem one_sub_exp_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - Real.exp (-x) := by
  have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

theorem one_sub_exp_le_one (x : ℝ) : 1 - Real.exp (-x) ≤ 1 := by
  have := Real.exp_pos (-x); linarith

theorem one_sub_exp_le_self (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  have := Real.add_one_le_exp (-x); linarith

theorem wR_nonneg (ht : 0 < t) : 0 ≤ wR p R t :=
  pow_nonneg (one_sub_exp_nonneg (by positivity)) _

theorem wR_le_one (ht : 0 < t) : wR p R t ≤ 1 :=
  pow_le_one₀ (one_sub_exp_nonneg (by positivity)) (one_sub_exp_le_one _)

theorem wR_le_pow (ht : 0 < t) : wR p R t ≤ (R ^ 2 / t) ^ p :=
  pow_le_pow_left₀ (one_sub_exp_nonneg (by positivity)) (one_sub_exp_le_self _) p

theorem measurable_wR : Measurable (wR p R) := by
  unfold wR
  fun_prop

end Elementary

section Integrability

variable {p : ℕ} {R β : ℝ}

/-- `t^β w_R(t)` is integrable on `(0, ∞)` when `-1 < β < p - 1`. -/
theorem integrableOn_rpow_wR (hβ : -1 < β) (hβp : β < (p : ℝ) - 1) (hR : 0 < R) :
    IntegrableOn (fun t : ℝ => t ^ β * wR p R t) (Set.Ioi 0) := by
  have hR2 : 0 < R ^ 2 := by positivity
  rw [← Set.Ioc_union_Ioi_eq_Ioi hR2.le]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun t : ℝ => t ^ β) (Set.Ioc 0 (R ^ 2)) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hR2.le]
      exact intervalIntegral.intervalIntegrable_rpow' hβ
    refine Integrable.mono' h1 ?_ ?_
    · exact ((Measurable.mul (by fun_prop) measurable_wR).aestronglyMeasurable)
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
      have ht0 : 0 < t := ht.1
      have hp : 0 < t ^ β := Real.rpow_pos_of_pos ht0 _
      rw [norm_mul, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (wR_nonneg ht0)]
      calc t ^ β * wR p R t ≤ t ^ β * 1 := by gcongr; exact wR_le_one ht0
        _ = t ^ β := mul_one _
  · have h1 : IntegrableOn (fun t : ℝ => t ^ (β - p)) (Set.Ioi (R ^ 2)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hR2
    have h2 := h1.const_mul ((R ^ 2) ^ p)
    refine Integrable.mono' h2 ?_ ?_
    · exact ((Measurable.mul (by fun_prop) measurable_wR).aestronglyMeasurable)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := lt_trans hR2 ht
      have hp : 0 < t ^ β := Real.rpow_pos_of_pos ht0 _
      rw [norm_mul, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (wR_nonneg ht0)]
      calc t ^ β * wR p R t ≤ t ^ β * (R ^ 2 / t) ^ p := by gcongr; exact wR_le_pow ht0
        _ = (R ^ 2) ^ p * t ^ (β - p) := by
          rw [div_pow, Real.rpow_sub ht0, Real.rpow_natCast]
          field_simp

end Integrability

section Scaling

variable {p : ℕ} {β R : ℝ}

/-- scaling `t = R² v`: `∫ t^β w_R(t) dt = R^{2β+2} ∫ v^β (1 - e^{-1/v})^p dv`. -/
theorem integral_rpow_wR (hR : 0 < R) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ β * wR p R t =
      R ^ (2 * β + 2) * ∫ v in Set.Ioi (0 : ℝ), v ^ β * (1 - Real.exp (-(1 / v))) ^ p := by
  have hR2 : 0 < R ^ 2 := by positivity
  set f : ℝ → ℝ := fun t => t ^ β * wR p R t with hf
  have key : ∀ v : ℝ, 0 < v →
      f (R ^ 2 * v) = (R ^ 2) ^ β * (v ^ β * (1 - Real.exp (-(1 / v))) ^ p) := by
    intro v hv
    simp only [hf, wR]
    rw [Real.mul_rpow hR2.le hv.le]
    have : R ^ 2 / (R ^ 2 * v) = 1 / v := by field_simp
    rw [this]; ring
  have h1 := integral_comp_mul_left_Ioi f 0 hR2
  rw [mul_zero, smul_eq_mul] at h1
  have h2 : ∫ v in Set.Ioi (0 : ℝ), f (R ^ 2 * v) =
      (R ^ 2) ^ β * ∫ v in Set.Ioi (0 : ℝ), v ^ β * (1 - Real.exp (-(1 / v))) ^ p := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun v hv => key v hv
  have h3 : (R ^ 2) ^ β = R ^ (2 * β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num
  rw [h2, h3] at h1
  have h4 : ∫ t in Set.Ioi (0 : ℝ), f t = R ^ 2 * (R ^ (2 * β) * ∫ v in Set.Ioi (0 : ℝ),
      v ^ β * (1 - Real.exp (-(1 / v))) ^ p) := by
    rw [h1]; field_simp
  rw [h4, ← mul_assoc, show R ^ (2 * β + 2) = R ^ 2 * R ^ (2 * β) by
    rw [Real.rpow_add hR, mul_comm]; norm_num]

end Scaling

end

end UniformLSI.Lib.PosSplit
