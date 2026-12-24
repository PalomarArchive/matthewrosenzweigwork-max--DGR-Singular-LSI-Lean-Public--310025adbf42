module

public import Mathlib
public import UniformLSI.Lib.Mobile.Newton

/-!
# The Newton potential as a time integral of the Euclidean heat kernel
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

noncomputable section

theorem integral_inv_gamma {α s : ℝ} (hα : 1 < α) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t ^ (-α) * Real.exp (-(s / (4 * t)))) (Ioi 0) ∧
      ∫ t in Ioi 0, t ^ (-α) * Real.exp (-(s / (4 * t))) =
        (1 / (s / 4)) ^ (α - 1) * Real.Gamma (α - 1) := by
  set g : ℝ → ℝ := fun u => u ^ (α - 1 - 1) * Real.exp (-((s / 4) * u)) with hg
  have hgi : IntegrableOn g (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := α - 1 - 1) (b := s / 4)
      (by linarith) one_pos (by positivity)
    refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only [hg, Real.rpow_one, neg_mul]
  have hgint : ∫ u in Ioi 0, g u = (1 / (s / 4)) ^ (α - 1) * Real.Gamma (α - 1) :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)
  have hfun : ∀ x : ℝ, 0 < x → ((|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • g (x ^ (-1 : ℝ))) =
      x ^ (-α) * Real.exp (-(s / (4 * x))) := by
    intro x hx
    simp only [hg, smul_eq_mul, abs_neg, abs_one, one_mul]
    rw [← Real.rpow_mul hx.le, show (-1 : ℝ) * (α - 1 - 1) = -(α - 1 - 1) by ring,
      ← mul_assoc, ← Real.rpow_add hx]
    rw [show (-1 : ℝ) - 1 + -(α - 1 - 1) = -α by ring, Real.rpow_neg_one]
    congr 2
    field_simp
  have hmain := integral_comp_rpow_Ioi g (p := (-1 : ℝ)) (by norm_num)
  have hI := (integrableOn_Ioi_comp_rpow_iff g (p := (-1 : ℝ)) (by norm_num)).mpr hgi
  constructor
  · refine hI.congr_fun (fun x hx => hfun x hx) measurableSet_Ioi
  · rw [← hgint, ← hmain]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => (hfun x hx).symm

theorem newtonPot_eq_integral (d : ℕ) (hd : 3 ≤ d) (a : ℝ) {y : Eucl d} (hy : y ≠ 0) :
    IntegrableOn (fun t : ℝ => gaussE d t y) (Ioi 0) ∧
      newtonPot d a y = a * ∫ t in Ioi 0, gaussE d t y := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hα : 1 < (d : ℝ) / 2 := one_lt_half hd
  obtain ⟨hI, hJ⟩ := integral_inv_gamma hα (by positivity : 0 < ‖y‖ ^ 2)
  have hcongr : ∀ t ∈ Ioi (0 : ℝ), gaussE d t y =
      gC d * (t ^ (-((d : ℝ) / 2)) * Real.exp (-(‖y‖ ^ 2 / (4 * t)))) :=
    fun t ht => gaussE_eq ht y
  refine ⟨?_, ?_⟩
  · have h2 : IntegrableOn (fun t : ℝ => gC d * (t ^ (-((d : ℝ) / 2)) *
        Real.exp (-(‖y‖ ^ 2 / (4 * t))))) (Ioi 0) := hI.const_mul (gC d)
    exact h2.congr_fun (fun t ht => (hcongr t ht).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hJ]
    unfold newtonPot newtonConst gC
    set r := ‖y‖ with hrdef
    set α : ℝ := (d : ℝ) / 2 with hαdef
    have h4 : (0 : ℝ) < 4 := by norm_num
    have e1 : (4 * Real.pi) ^ (-α) = 4 ^ (-α) * Real.pi ^ (-α) :=
      Real.mul_rpow h4.le Real.pi_pos.le
    have e2 : (1 / (r ^ 2 / 4)) ^ (α - 1) = 4 ^ (α - 1) * r ^ (-((d : ℝ) - 2)) := by
      rw [one_div_div, Real.div_rpow h4.le (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hr.le, show ((2 : ℕ) : ℝ) * (α - 1) = (d : ℝ) - 2 by rw [hαdef]; push_cast; ring,
        Real.rpow_neg hr.le, div_eq_mul_inv]
    have e3 : (4 : ℝ) ^ (-α) * 4 ^ (α - 1) = 4⁻¹ := by
      rw [← Real.rpow_add h4, show -α + (α - 1) = -1 by ring, Real.rpow_neg_one]
    have e4 : Real.pi ^ (-α) = (Real.pi ^ α)⁻¹ := Real.rpow_neg Real.pi_pos.le α
    rw [e1, e2]
    have e5 : (Real.pi ^ α) ≠ 0 := by positivity
    calc a * Real.Gamma (α - 1) / (4 * Real.pi ^ α) * r ^ (-((d : ℝ) - 2))
        = a * (4 ^ (-α) * 4 ^ (α - 1)) * (Real.pi ^ (-α)) * Real.Gamma (α - 1) *
            r ^ (-((d : ℝ) - 2)) := by
          rw [e3, e4]; field_simp
      _ = _ := by ring

end

end UniformLSI.Lib.Mobile
