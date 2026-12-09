module

public import Mathlib
public import UniformLSI.Lib.PosSplit.ProfileComp

/-!
# Monotonicity and doubling of the profile, and `1 - e^{-λu} ≤ λ (1 - e^{-u})`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

noncomputable section

variable {s : ℝ} {p : ℕ} {R V V₁ V₂ : ℝ}

theorem profile_anti (hR : 0 < R) (hV₁ : 0 < V₁) (h : V₁ ≤ V₂) :
    profile s p R (Real.sqrt V₂) ≤ profile s p R (Real.sqrt V₁) := by
  have hV₂ : 0 < V₂ := lt_of_lt_of_le hV₁ h
  by_cases h0 : 0 < s
  · rw [profile_pos_eq h0 hR hV₁, profile_pos_eq h0 hR hV₂]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hV₁ h (by linarith)) (wbar_anti hR hV₁ h)
      (wbar_nonneg hR hV₂) (Real.rpow_pos_of_pos hV₁ _).le
  · rw [profile_zero_eq h0 hV₁, profile_zero_eq h0 hV₂]
    refine Real.log_le_log (by positivity) ?_
    have : R ^ 2 / V₂ ≤ R ^ 2 / V₁ := div_le_div_of_nonneg_left (by positivity) hV₁ h
    have := pow_le_pow_left₀ (by positivity) this p
    linarith

theorem profile_quarter (hs : 0 ≤ s) (hR : 0 < R) (hV : 0 < V) :
    profile s p R (Real.sqrt (V / 4)) ≤ 4 ^ (s / 2) * 4 ^ p * profile s p R (Real.sqrt V) := by
  have hV4 : 0 < V / 4 := by positivity
  by_cases h0 : 0 < s
  · rw [profile_pos_eq h0 hR hV4, profile_pos_eq h0 hR hV]
    have h1 : (V / 4) ^ (-s / 2) = 4 ^ (s / 2) * V ^ (-s / 2) := by
      have e : (4 : ℝ) ^ (-s / 2) = ((4 : ℝ) ^ (s / 2))⁻¹ := by
        rw [neg_div, Real.rpow_neg (by norm_num)]
      rw [Real.div_rpow hV.le (by norm_num), e, div_inv_eq_mul, mul_comm]
    have h2 : wbar p R (V / 4) ≤ 4 ^ p * wbar p R V := by
      have := wbar_le_mul (p := p) hR hV4 (by linarith : V / 4 ≤ V)
      have e : V / (V / 4) = 4 := by field_simp
      rw [e] at this
      exact this
    rw [h1]
    calc 4 ^ (s / 2) * V ^ (-s / 2) * wbar p R (V / 4)
        ≤ 4 ^ (s / 2) * V ^ (-s / 2) * (4 ^ p * wbar p R V) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  · have hs0 : s = 0 := le_antisymm (not_lt.mp h0) hs
    subst hs0
    rw [profile_zero_eq h0 hV4, profile_zero_eq h0 hV]
    have e : R ^ 2 / (V / 4) = 4 * (R ^ 2 / V) := by field_simp
    rw [e, mul_pow]
    simp only [zero_div, Real.rpow_zero, one_mul]
    set y : ℝ := (R ^ 2 / V) ^ p with hy
    have hy0 : 0 ≤ y := by positivity
    have hb := one_add_mul_le_pow (a := y) (by linarith) (4 ^ p)
    push_cast at hb
    calc Real.log (1 + 4 ^ p * y) ≤ Real.log ((1 + y) ^ (4 ^ p)) :=
          Real.log_le_log (by positivity) hb
      _ = 4 ^ p * Real.log (1 + y) := by rw [Real.log_pow]; push_cast; ring

theorem one_sub_exp_mul_le {lam u : ℝ} (hlam : 1 ≤ lam) (hu : 0 ≤ u) :
    1 - Real.exp (-(lam * u)) ≤ lam * (1 - Real.exp (-u)) := by
  have hq1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hq0 : 0 < Real.exp (-u) := Real.exp_pos _
  have h := one_add_mul_self_le_rpow_one_add (s := Real.exp (-u) - 1) (by linarith) hlam
  have e : Real.exp (-u) ^ lam = Real.exp (-(lam * u)) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [add_sub_cancel, e] at h
  linarith

end

end UniformLSI.Lib.PosSplit
