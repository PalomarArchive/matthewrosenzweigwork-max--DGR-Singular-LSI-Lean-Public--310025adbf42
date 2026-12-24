module

public import Mathlib
public import UniformLSI.Lib.PosSplit.JInt

/-!
# The tail integral `J(V)` for `s = 0`

Two-sided comparison `J(V) ≍ log(1 + (R²/V)^p)`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

noncomputable section

variable {p : ℕ} {R V : ℝ}

theorem mul_log_two_le_log_one_add {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y * Real.log 2 ≤ Real.log (1 + y) := by
  have h := rpow_one_add_le_one_add_mul_self (s := 1) (p := y) (by norm_num) hy0 hy1
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_rpow (by norm_num)] at h2
  norm_num at h2
  linarith

theorem integral_Ioc_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in Set.Ioc a b, t ^ (-(0 : ℝ) / 2 - 1) = Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [← intervalIntegral.integral_of_le hab, ← integral_inv_of_pos ha hb]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [Real.rpow_neg_one]

theorem integrableOn_Ioc_inv {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (-(0 : ℝ) / 2 - 1)) (Set.Ioc a b) := by
  rcases le_total a b with hab | hab
  · have : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b :=
      intervalIntegral.intervalIntegrable_inv (fun t ht => by
        have := Set.uIcc_of_le hab ▸ ht
        exact (lt_of_lt_of_le ha this.1).ne') continuousOn_id
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp this).congr_fun
      (fun t _ => ?_) measurableSet_Ioc
    simp [Real.rpow_neg_one]
  · rw [Set.Ioc_eq_empty (by linarith : ¬ (a < b))]
    exact integrableOn_empty

/-- `log(1 + (R²/V)^p) ≲ J(V)` for `s = 0`. -/
theorem Jint_zero_lower (hp : 1 ≤ p) (hR : 0 < R) (hV : 0 < V) :
    Real.log (1 + (R ^ 2 / V) ^ p) ≤ (2 * 2 ^ p + p) * Jint 0 p R V := by
  have hI := integrableOn_Jint (le_refl (0 : ℝ)) hp hR hV
  have hJ0 := Jint_nonneg (s := 0) (p := p) hR hV
  have hwin := Jint_lower_window (le_refl (0 : ℝ)) hp hR hV
  simp only [neg_zero, zero_div, Real.rpow_zero, one_mul, zero_add, Real.rpow_one] at hwin
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt (R ^ 2) V with h | h
  · have hy : (R ^ 2 / V) ^ p ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one hV]; exact h)
    have hw : wbar p R V = (R ^ 2 / V) ^ p := wbar_eq_pow_of_ge h hV
    have h1 := (mul_log_two_le_log_one_add (y := (R ^ 2 / V) ^ p) (by positivity) hy)
    rw [hw] at hwin
    have h2 : Real.log (1 + (R ^ 2 / V) ^ p) ≤ (R ^ 2 / V) ^ p := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (R ^ 2 / V) ^ p)
      linarith
    have h3 : (0 : ℝ) ≤ p * Jint 0 p R V := by positivity
    nlinarith
  · have hw : wbar p R V = 1 := wbar_eq_one_of_le hV h.le
    rw [hw] at hwin
    have hy : 1 ≤ (R ^ 2 / V) ^ p := one_le_pow₀ (by rw [le_div_iff₀ hV]; linarith)
    -- `∫_V^{R²} t⁻¹ ≤ J`
    have hlog : Real.log (R ^ 2 / V) ≤ Jint 0 p R V := by
      rw [← integral_Ioc_inv hV h.le]
      calc ∫ t in Set.Ioc V (R ^ 2), t ^ (-(0 : ℝ) / 2 - 1)
          = ∫ t in Set.Ioc V (R ^ 2), t ^ (-(0 : ℝ) / 2 - 1) * wbar p R t := by
            refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
            rw [wbar_eq_one_of_le (lt_trans hV ht.1) ht.2, mul_one]
        _ ≤ Jint 0 p R V := by
            refine setIntegral_mono_set hI ?_ (Set.Ioc_subset_Ioi_self.eventuallyLE)
            exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
              mul_nonneg (Real.rpow_pos_of_pos (lt_trans hV ht) _).le
                (wbar_nonneg hR (lt_trans hV ht))
    have hq : 0 < R ^ 2 / V := by positivity
    have h1 : Real.log (1 + (R ^ 2 / V) ^ p) ≤ Real.log 2 + p * Real.log (R ^ 2 / V) := by
      calc Real.log (1 + (R ^ 2 / V) ^ p) ≤ Real.log (2 * (R ^ 2 / V) ^ p) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + p * Real.log (R ^ 2 / V) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h2 : p * Real.log (R ^ 2 / V) ≤ p * Jint 0 p R V :=
      mul_le_mul_of_nonneg_left hlog hp0.le
    have h3 : Real.log 2 ≤ 2 * 2 ^ p * Jint 0 p R V := by
      have : (1 : ℝ) ≤ 2 * 2 ^ p * Jint 0 p R V := by linarith
      linarith
    linarith

/-- `J(V) ≲ log(1 + (R²/V)^p)` for `s = 0`. -/
theorem Jint_zero_upper (hp : 1 ≤ p) (hR : 0 < R) (hV : 0 < V) :
    Jint 0 p R V ≤ (1 / p * (1 + 1 / Real.log 2)) * Real.log (1 + (R ^ 2 / V) ^ p) := by
  have hI := integrableOn_Jint (le_refl (0 : ℝ)) hp hR hV
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR2 : 0 < R ^ 2 := by positivity
  -- tail integral of the pure power
  have htail : ∀ c : ℝ, 0 < c → R ^ 2 ≤ c →
      ∫ t in Set.Ioi c, (R ^ 2) ^ p * t ^ (-(0 : ℝ) / 2 - 1 - (p : ℝ)) = (R ^ 2 / c) ^ p / p ∧
      IntegrableOn (fun t : ℝ => (R ^ 2) ^ p * t ^ (-(0 : ℝ) / 2 - 1 - (p : ℝ))) (Set.Ioi c) := by
    intro c hc _
    refine ⟨?_, (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul _⟩
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hc]
    have e : -(0 : ℝ) / 2 - 1 - (p : ℝ) + 1 = -(p : ℝ) := by ring
    rw [e, Real.rpow_neg hc.le, Real.rpow_natCast, div_pow]
    have : c ^ p ≠ 0 := by positivity
    have : (p : ℝ) ≠ 0 := hp0.ne'
    field_simp
  have hcmp : ∀ c : ℝ, 0 < c → ∀ t ∈ Set.Ioi c,
      t ^ (-(0 : ℝ) / 2 - 1) * wbar p R t ≤ (R ^ 2) ^ p * t ^ (-(0 : ℝ) / 2 - 1 - (p : ℝ)) := by
    intro c hc t ht
    have ht0 : 0 < t := lt_trans hc ht
    rw [← rpow_mul_pow_div ht0]
    exact mul_le_mul_of_nonneg_left (wbar_le_pow hR ht0) (Real.rpow_pos_of_pos ht0 _).le
  rcases le_or_gt (R ^ 2) V with h | h
  · have hy : (R ^ 2 / V) ^ p ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one hV]; exact h)
    obtain ⟨he, hg⟩ := htail V hV h
    have h1 : Jint 0 p R V ≤ (R ^ 2 / V) ^ p / p := by
      rw [← he]
      exact setIntegral_mono_on hI hg measurableSet_Ioi (hcmp V hV)
    have h2 := mul_log_two_le_log_one_add (y := (R ^ 2 / V) ^ p) (by positivity) hy
    have h3 : (R ^ 2 / V) ^ p ≤ Real.log (1 + (R ^ 2 / V) ^ p) / Real.log 2 := by
      rw [le_div_iff₀ hl20]; exact h2
    calc Jint 0 p R V ≤ (R ^ 2 / V) ^ p / p := h1
      _ ≤ (Real.log (1 + (R ^ 2 / V) ^ p) / Real.log 2) / p := by gcongr
      _ ≤ _ := by
        have hL : 0 ≤ Real.log (1 + (R ^ 2 / V) ^ p) := Real.log_nonneg (by
          have : 0 ≤ (R ^ 2 / V) ^ p := by positivity
          linarith)
        field_simp
        nlinarith [mul_nonneg hL hl20.le]
  · have hy : 1 ≤ (R ^ 2 / V) ^ p := one_le_pow₀ (by rw [le_div_iff₀ hV]; linarith)
    have hq : 0 < R ^ 2 / V := by positivity
    have hsplit : Jint 0 p R V = (∫ t in Set.Ioc V (R ^ 2), t ^ (-(0 : ℝ) / 2 - 1) * wbar p R t) +
        ∫ t in Set.Ioi (R ^ 2), t ^ (-(0 : ℝ) / 2 - 1) * wbar p R t := by
      unfold Jint
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hI.mono_set Set.Ioc_subset_Ioi_self) (hI.mono_set (Set.Ioi_subset_Ioi h.le)),
        Set.Ioc_union_Ioi_eq_Ioi h.le]
    obtain ⟨he, hg⟩ := htail (R ^ 2) hR2 le_rfl
    have h1 : ∫ t in Set.Ioi (R ^ 2), t ^ (-(0 : ℝ) / 2 - 1) * wbar p R t ≤ 1 / p := by
      have := setIntegral_mono_on (hI.mono_set (Set.Ioi_subset_Ioi h.le)) hg measurableSet_Ioi
        (hcmp (R ^ 2) hR2)
      rw [he, div_self hR2.ne', one_pow] at this
      exact this
    have h2 : ∫ t in Set.Ioc V (R ^ 2), t ^ (-(0 : ℝ) / 2 - 1) * wbar p R t ≤
        Real.log (R ^ 2 / V) := by
      rw [← integral_Ioc_inv hV h.le]
      refine setIntegral_mono_on (hI.mono_set Set.Ioc_subset_Ioi_self) (integrableOn_Ioc_inv hV)
        measurableSet_Ioc fun t ht => ?_
      have ht0 : 0 < t := lt_trans hV ht.1
      calc t ^ (-(0 : ℝ) / 2 - 1) * wbar p R t ≤ t ^ (-(0 : ℝ) / 2 - 1) * 1 :=
            mul_le_mul_of_nonneg_left (wbar_le_one hR ht0) (Real.rpow_pos_of_pos ht0 _).le
        _ = _ := mul_one _
    have h3 : Real.log (R ^ 2 / V) ≤ Real.log (1 + (R ^ 2 / V) ^ p) / p := by
      rw [le_div_iff₀ hp0, mul_comm, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by linarith)
    have h4 : Real.log 2 ≤ Real.log (1 + (R ^ 2 / V) ^ p) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h5 : 1 / (p : ℝ) ≤ Real.log (1 + (R ^ 2 / V) ^ p) / (p * Real.log 2) := by
      rw [div_le_div_iff₀ hp0 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h4 hp0.le]
    rw [hsplit]
    calc _ ≤ Real.log (1 + (R ^ 2 / V) ^ p) / p + Real.log (1 + (R ^ 2 / V) ^ p) / (p * Real.log 2) :=
          by linarith
      _ = _ := by field_simp

end

end UniformLSI.Lib.PosSplit
