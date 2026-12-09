module

public import Mathlib
public import UniformLSI.Lib.Mobile.BlockCurv
public import UniformLSI.Lib.Mobile.C2Param

/-!
# Calculus of the cosine terms of the heat series
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

theorem contDiff_cosTerm {d : ℕ} (ℓ : Eucl d →L[ℝ] ℝ) (c0 : ℝ) :
    ContDiff ℝ ∞ (fun z : Eucl d => c0 * Real.cos (ℓ z)) :=
  contDiff_const.mul (Real.contDiff_cos.comp ℓ.contDiff)

theorem hasFDerivAt_cosTerm {d : ℕ} (ℓ : Eucl d →L[ℝ] ℝ) (c0 : ℝ) (z : Eucl d) :
    HasFDerivAt (fun z : Eucl d => c0 * Real.cos (ℓ z)) ((-(c0 * Real.sin (ℓ z))) • ℓ) z := by
  have h := ((ℓ.hasFDerivAt (x := z)).cos).const_mul c0
  refine h.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul]
  ring

theorem fderiv_cosTerm {d : ℕ} (ℓ : Eucl d →L[ℝ] ℝ) (c0 : ℝ) (z : Eucl d) :
    fderiv ℝ (fun z : Eucl d => c0 * Real.cos (ℓ z)) z = (-(c0 * Real.sin (ℓ z))) • ℓ :=
  (hasFDerivAt_cosTerm ℓ c0 z).fderiv

theorem fderiv2_cosTerm_apply {d : ℕ} (ℓ : Eucl d →L[ℝ] ℝ) (c0 : ℝ) (z a v : Eucl d) :
    fderiv ℝ (fderiv ℝ (fun z : Eucl d => c0 * Real.cos (ℓ z))) z a v =
      -(c0 * Real.cos (ℓ z)) * ℓ a * ℓ v := by
  have hc2 : ContDiff ℝ 2 (fun z : Eucl d => c0 * Real.cos (ℓ z)) :=
    (contDiff_cosTerm ℓ c0).of_le (by norm_num)
  rw [← fderiv_apply_vec hc2]
  have hFv : (fun x => fderiv ℝ (fun z : Eucl d => c0 * Real.cos (ℓ z)) x v) =
      fun x => (-(c0 * ℓ v)) * Real.sin (ℓ x) := by
    funext x
    rw [fderiv_cosTerm]
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [hFv]
  have h := ((ℓ.hasFDerivAt (x := z)).sin).const_mul (-(c0 * ℓ v))
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem norm_fderiv_cosTerm {d : ℕ} (ℓ : Eucl d →L[ℝ] ℝ) (c0 : ℝ) (z : Eucl d) :
    ‖fderiv ℝ (fun z : Eucl d => c0 * Real.cos (ℓ z)) z‖ ≤ |c0| * ‖ℓ‖ := by
  rw [fderiv_cosTerm]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul]
  have : |Real.sin (ℓ z)| ≤ 1 := Real.abs_sin_le_one _
  calc |c0| * |Real.sin (ℓ z)| * ‖ℓ‖ ≤ |c0| * 1 * ‖ℓ‖ := by gcongr
    _ = _ := by ring

theorem norm_fderiv2_cosTerm {d : ℕ} (ℓ : Eucl d →L[ℝ] ℝ) (c0 : ℝ) (z : Eucl d) :
    ‖fderiv ℝ (fderiv ℝ (fun z : Eucl d => c0 * Real.cos (ℓ z))) z‖ ≤ |c0| * ‖ℓ‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv2_cosTerm_apply, Real.norm_eq_abs]
  have h1 : |ℓ a| ≤ ‖ℓ‖ * ‖a‖ := by
    have := ℓ.le_opNorm a
    rwa [Real.norm_eq_abs] at this
  have h2 : |ℓ v| ≤ ‖ℓ‖ * ‖v‖ := by
    have := ℓ.le_opNorm v
    rwa [Real.norm_eq_abs] at this
  have h3 : |Real.cos (ℓ z)| ≤ 1 := Real.abs_cos_le_one _
  rw [abs_mul, abs_mul, abs_neg, abs_mul]
  calc |c0| * |Real.cos (ℓ z)| * |ℓ a| * |ℓ v|
      ≤ |c0| * 1 * (‖ℓ‖ * ‖a‖) * (‖ℓ‖ * ‖v‖) := by gcongr
    _ = _ := by ring

end

end UniformLSI.Lib.Mobile
