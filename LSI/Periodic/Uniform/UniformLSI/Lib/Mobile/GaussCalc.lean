module

public import Mathlib
public import UniformLSI.Lib.Mobile.Newton
public import UniformLSI.Lib.Mobile.WeightBounds
public import UniformLSI.Lib.Mobile.BlockCurv
public import UniformLSI.Lib.Kernel.ThetaBounds

/-!
# Calculus of the Euclidean heat kernel `gaussE`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

theorem contDiff_gaussE (d : ℕ) (τ : ℝ) : ContDiff ℝ ∞ (gaussE d τ) := by
  unfold gaussE
  exact contDiff_const.mul (Real.contDiff_exp.comp (((contDiff_norm_sq ℝ).div_const _).neg))

theorem gaussE_nonneg' (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (w : Eucl d) : 0 ≤ gaussE d τ w :=
  gaussE_nonneg d hτ w

theorem hasFDerivAt_gaussE (d : ℕ) (τ : ℝ) (w : Eucl d) :
    HasFDerivAt (gaussE d τ) ((-(1 / (2 * τ)) * gaussE d τ w) • innerSL ℝ w) w := by
  have h1 := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have h2 := ((h1.const_mul (-(1 / (4 * τ)))).exp).const_mul ((4 * Real.pi * τ) ^ (-((d : ℝ) / 2)))
  have e : gaussE d τ = fun y => (4 * Real.pi * τ) ^ (-((d : ℝ) / 2)) *
      Real.exp (-(1 / (4 * τ)) * ‖y‖ ^ 2) := by
    funext y; unfold gaussE; congr 2; ring
  rw [e]
  refine h2.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hτ : τ = 0
  · subst hτ; simp
  · field_simp
    ring

theorem fderiv_gaussE (d : ℕ) (τ : ℝ) (w : Eucl d) :
    fderiv ℝ (gaussE d τ) w = (-(1 / (2 * τ)) * gaussE d τ w) • innerSL ℝ w :=
  (hasFDerivAt_gaussE d τ w).fderiv

theorem norm_fderiv_gaussE (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (w : Eucl d) :
    ‖fderiv ℝ (gaussE d τ) w‖ ≤ gaussE d τ w * (‖w‖ / (2 * τ)) := by
  rw [fderiv_gaussE]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  have hg := gaussE_nonneg d hτ w
  rw [innerSL_apply_norm, Real.norm_eq_abs, abs_of_nonpos (by
    have : 0 ≤ 1 / (2 * τ) * gaussE d τ w := by positivity
    linarith)]
  have : -(-(1 / (2 * τ)) * gaussE d τ w) = gaussE d τ w / (2 * τ) := by ring
  rw [this]
  apply le_of_eq
  ring

theorem fderiv2_gaussE_apply (d : ℕ) (τ : ℝ) (w a v : Eucl d) :
    fderiv ℝ (fderiv ℝ (gaussE d τ)) w a v =
      (-(1 / (2 * τ)) * gaussE d τ w) * inner ℝ v a +
        inner ℝ v w * (-(1 / (2 * τ)) * ((-(1 / (2 * τ)) * gaussE d τ w) * inner ℝ w a)) := by
  have hc2 : ContDiff ℝ 2 (gaussE d τ) := (contDiff_gaussE d τ).of_le (by norm_num)
  rw [← fderiv_apply_vec hc2]
  have hc := (hasFDerivAt_gaussE d τ w).const_mul (-(1 / (2 * τ)))
  have hFv : (fun x => fderiv ℝ (gaussE d τ) x v) =
      fun x => (-(1 / (2 * τ)) * gaussE d τ x) * innerSL ℝ v x := by
    funext x
    rw [fderiv_gaussE]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [real_inner_comm]
  rw [hFv]
  have hF := hc.mul (innerSL ℝ v).hasFDerivAt
  rw [show (fun x => -(1 / (2 * τ)) * gaussE d τ x * innerSL ℝ v x) =
    ((fun y => -(1 / (2 * τ)) * gaussE d τ y) * ⇑(innerSL ℝ v)) from rfl, hF.fderiv]
  simp only [_root_.add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]

theorem norm_fderiv2_gaussE (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (w : Eucl d) :
    ‖fderiv ℝ (fderiv ℝ (gaussE d τ)) w‖ ≤
      gaussE d τ w * (‖w‖ ^ 2 / (4 * τ ^ 2) + 1 / (2 * τ)) := by
  have hg := gaussE_nonneg d hτ w
  have hK : 0 ≤ gaussE d τ w * (‖w‖ ^ 2 / (4 * τ ^ 2) + 1 / (2 * τ)) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun a => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv2_gaussE_apply, Real.norm_eq_abs]
  have h1 : |inner ℝ v a| ≤ ‖v‖ * ‖a‖ := abs_real_inner_le_norm v a
  have h2 : |inner ℝ v w| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
  have h3 : |inner ℝ w a| ≤ ‖w‖ * ‖a‖ := abs_real_inner_le_norm w a
  have c1 : |-(1 / (2 * τ)) * gaussE d τ w| = gaussE d τ w / (2 * τ) := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg hg]; ring
  have t1 : |(-(1 / (2 * τ)) * gaussE d τ w) * inner ℝ v a| ≤
      gaussE d τ w / (2 * τ) * (‖v‖ * ‖a‖) := by
    rw [abs_mul, c1]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have t2 : |inner ℝ v w * (-(1 / (2 * τ)) * ((-(1 / (2 * τ)) * gaussE d τ w) * inner ℝ w a))| ≤
      (‖v‖ * ‖w‖) * (1 / (2 * τ) * (gaussE d τ w / (2 * τ) * (‖w‖ * ‖a‖))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * τ)), c1]
    refine mul_le_mul h2 ?_ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ gaussE d τ w / (2 * τ) * (‖v‖ * ‖a‖) +
        (‖v‖ * ‖w‖) * (1 / (2 * τ) * (gaussE d τ w / (2 * τ) * (‖w‖ * ‖a‖))) := add_le_add t1 t2
    _ = _ := by field_simp; ring

theorem key_ineq (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ s : ℝ, 1 ≤ s → ∀ q : ℝ, ρ ^ 2 ≤ q →
      s ^ m * (2 + q) * Real.exp (-(q * s / 4)) ≤ K0 * Real.exp (-(q / 8)) := by
  refine ⟨18 * (m.factorial / (ρ ^ 2 / 16) ^ m), by positivity, ?_⟩
  intro s hs q hq
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  have hs0 : 0 < s := by linarith
  have e1 : Real.exp (-(q * s / 4)) = Real.exp (-(q * s / 8)) * Real.exp (-(q * s / 8)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(q * s / 8)) ≤ Real.exp (-(q / 8)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have e3 : q * Real.exp (-(q * s / 16)) ≤ 16 := by
    have h := Real.add_one_le_exp (q * s / 16)
    have hx : 0 ≤ q * s / 16 := by positivity
    have : (q * s / 16) * Real.exp (-(q * s / 16)) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      linarith
    have h2 : q * Real.exp (-(q * s / 16)) = (16 / s) * ((q * s / 16) * Real.exp (-(q * s / 16))) := by
      field_simp
    rw [h2]
    have : 16 / s ≤ 16 := by
      rw [div_le_iff₀ hs0]; nlinarith
    calc 16 / s * ((q * s / 16) * Real.exp (-(q * s / 16))) ≤ 16 / s * 1 :=
          mul_le_mul_of_nonneg_left ‹_› (by positivity)
      _ ≤ 16 := by linarith
  have e4 : (2 + q) * Real.exp (-(q * s / 8)) ≤ 18 * Real.exp (-(q * s / 16)) := by
    have : Real.exp (-(q * s / 8)) = Real.exp (-(q * s / 16)) * Real.exp (-(q * s / 16)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    have hp := Real.exp_pos (-(q * s / 16))
    have hle : Real.exp (-(q * s / 16)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ q * s / 16 := by positivity
      linarith)
    nlinarith
  have e5 : s ^ m * Real.exp (-(q * s / 16)) ≤ m.factorial / (ρ ^ 2 / 16) ^ m := by
    have h := Lib.Kernel.one_div_pow_mul_exp_le (δ := ρ ^ 2 / 16) (by positivity)
      (by positivity : 0 < 1 / s) m
    simp only [one_div, inv_inv] at h
    refine le_trans ?_ h
    have : Real.exp (-(q * s / 16)) ≤ Real.exp (-(ρ ^ 2 / 16 * s)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hP : 0 < Real.exp (-(q * s / 8)) := Real.exp_pos _
  calc s ^ m * (2 + q) * Real.exp (-(q * s / 4))
      = s ^ m * ((2 + q) * Real.exp (-(q * s / 8))) * Real.exp (-(q * s / 8)) := by rw [e1]; ring
    _ ≤ s ^ m * (18 * Real.exp (-(q * s / 16))) * Real.exp (-(q / 8)) := by
        gcongr
    _ = 18 * (s ^ m * Real.exp (-(q * s / 16))) * Real.exp (-(q / 8)) := by ring
    _ ≤ 18 * (m.factorial / (ρ ^ 2 / 16) ^ m) * Real.exp (-(q / 8)) := by gcongr

theorem gauss_small_bound (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ w : Eucl d, ρ ≤ ‖w‖ →
      gaussE d τ w ≤ K * Real.exp (-(‖w‖ ^ 2 / 8)) ∧
      ‖fderiv ℝ (gaussE d τ) w‖ ≤ K * Real.exp (-(‖w‖ ^ 2 / 8)) ∧
      ‖fderiv ℝ (fderiv ℝ (gaussE d τ)) w‖ ≤ K * Real.exp (-(‖w‖ ^ 2 / 8)) := by
  obtain ⟨K0, hK0, hK⟩ := key_ineq (d + 2) hρ
  refine ⟨(4 * Real.pi) ^ (-((d : ℝ) / 2)) * K0, by positivity, ?_⟩
  intro τ hτ hτ1 w hw
  set q := ‖w‖ ^ 2 with hq
  set s := 1 / τ with hsdef
  have hs1 : 1 ≤ s := by rw [hsdef, le_div_iff₀ hτ]; linarith
  have hs0 : 0 < s := by linarith
  have hτs : τ = 1 / s := by rw [hsdef]; field_simp
  have hqρ : ρ ^ 2 ≤ q := by
    rw [hq]; exact pow_le_pow_left₀ hρ.le hw 2
  have hq0 : 0 ≤ q := by positivity
  have hwn : ‖w‖ ≤ (1 + q) / 2 := by nlinarith [sq_nonneg (‖w‖ - 1)]
  -- the Gaussian itself
  have hγ : gaussE d τ w = (4 * Real.pi) ^ (-((d : ℝ) / 2)) * (s ^ ((d : ℝ) / 2) *
      Real.exp (-(q * s / 4))) := by
    unfold gaussE
    rw [Real.mul_rpow (by positivity) hτ.le]
    have h1 : τ ^ (-((d : ℝ) / 2)) = s ^ ((d : ℝ) / 2) := by
      rw [hsdef, one_div, Real.inv_rpow hτ.le, Real.rpow_neg hτ.le]
    have h2 : ‖w‖ ^ 2 / (4 * τ) = q * s / 4 := by
      rw [hq, hsdef]; field_simp
    rw [h1, h2, mul_assoc]
  have hsd : s ^ ((d : ℝ) / 2) ≤ s ^ d := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      linarith)
  have hF : 1 + ‖w‖ / (2 * τ) + q / (4 * τ ^ 2) + 1 / (2 * τ) ≤ s ^ 2 * (2 + q) := by
    have e1 : ‖w‖ / (2 * τ) = ‖w‖ * s / 2 := by rw [hτs]; field_simp
    have e2 : q / (4 * τ ^ 2) = q * s ^ 2 / 4 := by rw [hτs]; field_simp
    have e3 : 1 / (2 * τ) = s / 2 := by rw [hτs]; field_simp
    rw [e1, e2, e3]
    have h1 : ‖w‖ * s ≤ (1 + q) / 2 * s := mul_le_mul_of_nonneg_right hwn hs0.le
    have h2 : s ≤ s ^ 2 := by nlinarith
    have h3 : 1 ≤ s ^ 2 := by nlinarith
    have h4 : q * s ≤ q * s ^ 2 := mul_le_mul_of_nonneg_left h2 hq0
    nlinarith
  have hbound : gaussE d τ w * (1 + ‖w‖ / (2 * τ) + q / (4 * τ ^ 2) + 1 / (2 * τ)) ≤
      (4 * Real.pi) ^ (-((d : ℝ) / 2)) * K0 * Real.exp (-(q / 8)) := by
    have hg := gaussE_nonneg d hτ w
    calc gaussE d τ w * (1 + ‖w‖ / (2 * τ) + q / (4 * τ ^ 2) + 1 / (2 * τ))
        ≤ gaussE d τ w * (s ^ 2 * (2 + q)) := mul_le_mul_of_nonneg_left hF hg
      _ = (4 * Real.pi) ^ (-((d : ℝ) / 2)) * (s ^ ((d : ℝ) / 2) * s ^ 2 * (2 + q) *
            Real.exp (-(q * s / 4))) := by rw [hγ]; ring
      _ ≤ (4 * Real.pi) ^ (-((d : ℝ) / 2)) * (s ^ (d + 2) * (2 + q) * Real.exp (-(q * s / 4))) := by
          gcongr
          rw [pow_add]
          gcongr
      _ ≤ (4 * Real.pi) ^ (-((d : ℝ) / 2)) * (K0 * Real.exp (-(q / 8))) := by
          exact mul_le_mul_of_nonneg_left (hK s hs1 q hqρ) (by positivity)
      _ = _ := by ring
  have hg := gaussE_nonneg d hτ w
  have hFge : 1 ≤ 1 + ‖w‖ / (2 * τ) + q / (4 * τ ^ 2) + 1 / (2 * τ) := by
    have : 0 ≤ ‖w‖ / (2 * τ) + q / (4 * τ ^ 2) + 1 / (2 * τ) := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ hbound
    nlinarith
  · refine le_trans (norm_fderiv_gaussE d hτ w) (le_trans ?_ hbound)
    have : 0 ≤ ‖w‖ / (2 * τ) := by positivity
    have : 0 ≤ q / (4 * τ ^ 2) + 1 / (2 * τ) := by positivity
    nlinarith
  · refine le_trans (norm_fderiv2_gaussE d hτ w) (le_trans ?_ hbound)
    have : 0 ≤ ‖w‖ / (2 * τ) := by positivity
    have : 0 ≤ ‖w‖ ^ 2 / (4 * τ ^ 2) + 1 / (2 * τ) := by positivity
    nlinarith

theorem gauss_large_bound (d : ℕ) {τ : ℝ} (hτ : 1 ≤ τ) {w : Eucl d} (hw : ‖w‖ ≤ 1) :
    gaussE d τ w ≤ (4 * Real.pi) ^ (-((d : ℝ) / 2)) * τ ^ (-((d : ℝ) / 2)) ∧
    ‖fderiv ℝ (gaussE d τ) w‖ ≤ (4 * Real.pi) ^ (-((d : ℝ) / 2)) * τ ^ (-((d : ℝ) / 2)) ∧
    ‖fderiv ℝ (fderiv ℝ (gaussE d τ)) w‖ ≤
      (4 * Real.pi) ^ (-((d : ℝ) / 2)) * τ ^ (-((d : ℝ) / 2)) := by
  have hτ0 : 0 < τ := by linarith
  set B := (4 * Real.pi) ^ (-((d : ℝ) / 2)) * τ ^ (-((d : ℝ) / 2)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hg : gaussE d τ w ≤ B := by
    unfold gaussE
    rw [Real.mul_rpow (by positivity) hτ0.le]
    have : Real.exp (-(‖w‖ ^ 2 / (4 * τ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have : 0 ≤ ‖w‖ ^ 2 / (4 * τ) := by positivity
                                  linarith)
    calc _ ≤ (4 * Real.pi) ^ (-((d : ℝ) / 2)) * τ ^ (-((d : ℝ) / 2)) * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = B := by rw [hB]; ring
  have hg0 := gaussE_nonneg d hτ0 w
  refine ⟨hg, ?_, ?_⟩
  · refine (norm_fderiv_gaussE d hτ0 w).trans ?_
    have : ‖w‖ / (2 * τ) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [norm_nonneg w]
    calc gaussE d τ w * (‖w‖ / (2 * τ)) ≤ gaussE d τ w * 1 := mul_le_mul_of_nonneg_left this hg0
      _ ≤ B := by linarith
  · refine (norm_fderiv2_gaussE d hτ0 w).trans ?_
    have : ‖w‖ ^ 2 / (4 * τ ^ 2) + 1 / (2 * τ) ≤ 1 := by
      have h1 : ‖w‖ ^ 2 / (4 * τ ^ 2) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
        nlinarith
      have h2 : 1 / (2 * τ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    calc gaussE d τ w * (‖w‖ ^ 2 / (4 * τ ^ 2) + 1 / (2 * τ)) ≤ gaussE d τ w * 1 :=
          mul_le_mul_of_nonneg_left this hg0
      _ ≤ B := by linarith

end

end UniformLSI.Lib.Mobile
