module

public import Mathlib
public import UniformLSI.Lib.GroundState.Defs
public import UniformLSI.Lib.UpperLap.Cutoff
public import UniformLSI.Lib.UpperLap.Grad

/-!
# Pointwise estimates for the upper-Laplacian Poincaré bound

* the clipping-tail bound `w (g - clip g)² ≤ |ψ|^p / s^{p-2} + s² V / log R + s² ψ² / R`
  (with `ψ² = w g²`, `w ≥ e^{-V}`), which integrates to the source's eq:common-clipping-tail;
* the cutoff bounds `upCut(V/T)² ≤ e^{2T} e^{-V}`, `upCut'(V/T)² ≤ C² e² e^{-V/T}`,
  `(1 - upCut(V/T))² ≤ V/T`;
* the gradient bound for `F = upCut(V/T) · clip(g)`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace UniformLSI.Lib.UpperLap

open UniformLSI UniformLSI.Lib.GroundState

theorem tail_pointwise {w g v ψ R s p : ℝ} (hw : Real.exp (-v) ≤ w) (hψ : ψ ^ 2 = w * g ^ 2)
    (hR : 1 < R) (hs : 0 < s) (hp : 2 < p) (hv : 0 ≤ v) :
    w * (g - upClip R g) ^ 2 ≤
      |ψ| ^ p / s ^ (p - 2) + s ^ 2 * v / Real.log R + s ^ 2 * ψ ^ 2 / R := by
  have hw0 : 0 < w := (Real.exp_pos _).trans_le hw
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hR0 : 0 < R := by linarith
  have hsp : 0 < s ^ (p - 2) := Real.rpow_pos_of_pos hs _
  have h1 : 0 ≤ |ψ| ^ p / s ^ (p - 2) := div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hsp.le
  have h2 : 0 ≤ s ^ 2 * v / Real.log R := div_nonneg (mul_nonneg (sq_nonneg _) hv) hlogR.le
  have h3 : 0 ≤ s ^ 2 * ψ ^ 2 / R := div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hR0.le
  by_cases hg : g ^ 2 ≤ R ^ 2
  · rw [upClip_of_sq_le hR0 hg, sub_self]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    linarith
  push Not at hg
  have hle : w * (g - upClip R g) ^ 2 ≤ ψ ^ 2 := by
    rw [hψ]; exact mul_le_mul_of_nonneg_left (sub_upClip_sq_le R g) hw0.le
  by_cases hψs : s < |ψ|
  · have hψ0 : 0 < |ψ| := hs.trans hψs
    have hsplit : |ψ| ^ p = |ψ| ^ (p - 2) * ψ ^ 2 := by
      rw [← sq_abs ψ, ← Real.rpow_natCast, ← Real.rpow_add hψ0]
      norm_num
    have hmono : s ^ (p - 2) ≤ |ψ| ^ (p - 2) :=
      Real.rpow_le_rpow hs.le hψs.le (by linarith)
    have : ψ ^ 2 ≤ |ψ| ^ p / s ^ (p - 2) := by
      rw [le_div_iff₀ hsp, hsplit]
      exact mul_le_mul_of_nonneg_right hmono (sq_nonneg _) |>.trans_eq' (mul_comm _ _)
    linarith
  · push Not at hψs
    have hψ2 : ψ ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs ψ]; exact pow_le_pow_left₀ (abs_nonneg _) hψs 2
    by_cases hvR : Real.log R < v
    · have : s ^ 2 ≤ s ^ 2 * v / Real.log R := by
        rw [le_div_iff₀ hlogR]
        exact mul_le_mul_of_nonneg_left hvR.le (sq_nonneg _)
      linarith
    · push Not at hvR
      have hex : R⁻¹ ≤ Real.exp (-v) := by
        rw [← Real.exp_log hR0, ← Real.exp_neg]
        exact Real.exp_le_exp.2 (by linarith)
      have hRψ : R ≤ ψ ^ 2 := by
        rw [hψ]
        have h4 : R⁻¹ * R ^ 2 ≤ w * g ^ 2 :=
          mul_le_mul (hex.trans hw) hg.le (sq_nonneg _) hw0.le
        have h5 : R⁻¹ * R ^ 2 = R := by field_simp
        linarith
      have : s ^ 2 ≤ s ^ 2 * ψ ^ 2 / R := by
        rw [le_div_iff₀ hR0]
        exact mul_le_mul_of_nonneg_left hRψ (sq_nonneg _)
      linarith

theorem upCut_sq_le {T v : ℝ} (hT : 0 < T) :
    upCut (T⁻¹ * v) ^ 2 ≤ Real.exp (2 * T) * Real.exp (-v) := by
  by_cases h : 2 ≤ T⁻¹ * v
  · rw [upCut_of_two_le h, zero_pow two_ne_zero]; positivity
  · push Not at h
    have hv : v < 2 * T := by
      have := (inv_mul_lt_iff₀ hT).1 h
      linarith
    rw [← Real.exp_add]
    have h1 : 1 ≤ Real.exp (2 * T + -v) := Real.one_le_exp (by linarith)
    have h0 := upCut_nonneg (T⁻¹ * v)
    have h2 := upCut_le_one (T⁻¹ * v)
    nlinarith

theorem deriv_upCut_sq_le {C T v : ℝ} (hC : ∀ s, |deriv upCut s| ≤ C) :
    deriv upCut (T⁻¹ * v) ^ 2 ≤ C ^ 2 * Real.exp 2 * Real.exp (-(T⁻¹ * v)) := by
  by_cases h : 2 < T⁻¹ * v
  · rw [deriv_upCut_of_two_lt h]
    have : 0 ≤ C ^ 2 * Real.exp 2 * Real.exp (-(T⁻¹ * v)) := by positivity
    simpa using this
  · push Not at h
    have h1 : 1 ≤ Real.exp 2 * Real.exp (-(T⁻¹ * v)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have h2 : deriv upCut (T⁻¹ * v) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2
    have h3 : 0 ≤ C ^ 2 := sq_nonneg C
    nlinarith

theorem one_sub_upCut_sq_le {T v : ℝ} (hT : 0 < T) (hv : 0 ≤ v) :
    (1 - upCut (T⁻¹ * v)) ^ 2 ≤ T⁻¹ * v := by
  by_cases h : T⁻¹ * v ≤ 1
  · rw [upCut_of_le_one h]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    positivity
  · push Not at h
    have h0 := upCut_nonneg (T⁻¹ * v)
    have h2 := upCut_le_one (T⁻¹ * v)
    nlinarith

variable {d N : ℕ}

theorem isSmoothTest_cutClip {V g : Config d N → ℝ} (hV : IsSmoothTest V) (hg : IsSmoothTest g)
    (R T : ℝ) : IsSmoothTest (fun X => upCut (T⁻¹ * V X) * upClip R (g X)) := by
  unfold IsSmoothTest
  exact (contDiff_upCut.comp (contDiff_const.mul hV)).mul ((contDiff_upClip R).comp hg)

/-- Gradient bound for `F = upCut(V/T) · clip_R(g)`. -/
theorem norm_sq_labeledGradient_cutClip_le {V g : Config d N → ℝ} (hV : IsSmoothTest V)
    (hg : IsSmoothTest g) {R T C : ℝ} (hR : 0 < R) (hT : 0 < T) (hC0 : 0 ≤ C)
    (hC : ∀ s, |deriv upCut s| ≤ C) (X : Config d N) :
    ‖labeledGradient _ (isSmoothTest_cutClip hV hg R T) X‖ ^ 2 ≤
      2 * (1 + 4 * C) ^ 2 * Real.exp (2 * T) *
          (Real.exp (-V X) * ‖labeledGradient g hg X‖ ^ 2) +
        4 * R ^ 2 * C ^ 2 * Real.exp 2 / T ^ 2 *
          (Real.exp (-(T⁻¹ * V X)) * ‖covGrad V X‖ ^ 2) := by
  set v := V ∘ coverProj with hv
  set gg := g ∘ coverProj with hgg
  have hvd : Differentiable ℝ v := ContDiff.differentiable hV (by simp)
  have hgd : Differentiable ℝ gg := ContDiff.differentiable hg (by simp)
  set y := coverRep X with hy
  have hVX : V X = v y := by simp [hv, hy, Calculus.coverProj_coverRep]
  have hgX : g X = gg y := by simp [hgg, hy, Calculus.coverProj_coverRep]
  set a : Cover d N → ℝ := fun z => upCut (T⁻¹ * v z) with ha
  set b : Cover d N → ℝ := fun z => upClip R (gg z) with hb
  have hud : DifferentiableAt ℝ (fun z => T⁻¹ * v z) y := (hvd y).const_mul _
  have had : DifferentiableAt ℝ a y := (differentiable_upCut _).comp y hud
  have hbd : DifferentiableAt ℝ b y :=
    ((contDiff_upClip R).differentiable (by simp) _).comp y (hgd y)
  have hlg : labeledGradient _ (isSmoothTest_cutClip hV hg R T) X =
      gradient (fun z => a z * b z) y := rfl
  have h1 := norm_fderiv_mul_le had hbd
  have hb' : ‖fderiv ℝ b y‖ = |deriv (upClip R) (gg y)| * ‖fderiv ℝ gg y‖ :=
    norm_fderiv_comp_eq ((contDiff_upClip R).differentiable (by simp) _) (hgd y)
  have ha' : ‖fderiv ℝ a y‖ = |deriv upCut (T⁻¹ * v y)| * (T⁻¹ * ‖fderiv ℝ v y‖) := by
    rw [norm_fderiv_comp_eq (differentiable_upCut _) hud, fderiv_const_mul (hvd y), norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hT)]
  have hGg : ‖fderiv ℝ gg y‖ = ‖labeledGradient g hg X‖ := (norm_gradient_eq gg y).symm
  have hGv : ‖fderiv ℝ v y‖ = ‖covGrad V X‖ := (norm_gradient_eq v y).symm
  rw [hb', ha', hGg, hGv] at h1
  have hay : a y = upCut (T⁻¹ * V X) := by simp only [ha, hVX]
  have hby : b y = upClip R (g X) := by simp only [hb, hgX]
  rw [hay, hby, ← hgX, ← hVX] at h1
  rw [hlg, norm_gradient_eq]
  -- real-variable estimate
  set A := upCut (T⁻¹ * V X)
  set B := upClip R (g X)
  set G := ‖labeledGradient g hg X‖
  set W := ‖covGrad V X‖
  set D1 := deriv (upClip R) (g X)
  set S1 := deriv upCut (T⁻¹ * V X)
  have hA0 : 0 ≤ A := upCut_nonneg _
  have hA2 := upCut_sq_le (v := V X) hT
  have hS2 := deriv_upCut_sq_le (T := T) (v := V X) hC
  have hB2 := upClip_sq_le hR (g X)
  have hD1 := abs_deriv_upClip_le hC0 hC hR (g X)
  have hG0 : 0 ≤ G := norm_nonneg _
  have hW0 : 0 ≤ W := norm_nonneg _
  have hP0 : 0 ≤ ‖fderiv ℝ (fun z => a z * b z) y‖ := norm_nonneg _
  have hsq : ‖fderiv ℝ (fun z => a z * b z) y‖ ^ 2 ≤
      2 * (A * (|D1| * G)) ^ 2 + 2 * (|B| * (|S1| * (T⁻¹ * W))) ^ 2 := by
    have h1' : ‖fderiv ℝ (fun z => a z * b z) y‖ ≤ A * (|D1| * G) + |B| * (|S1| * (T⁻¹ * W)) := by
      simpa only [abs_of_nonneg hA0] using h1
    have hx : 0 ≤ A * (|D1| * G) + |B| * (|S1| * (T⁻¹ * W)) := hP0.trans h1'
    nlinarith [sq_nonneg (A * (|D1| * G) - |B| * (|S1| * (T⁻¹ * W)))]
  have hterm1 : (A * (|D1| * G)) ^ 2 ≤ (1 + 4 * C) ^ 2 * Real.exp (2 * T) *
      (Real.exp (-V X) * G ^ 2) := by
    have hD2 : |D1| ^ 2 ≤ (1 + 4 * C) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hD1 2
    calc (A * (|D1| * G)) ^ 2 = A ^ 2 * (|D1| ^ 2 * G ^ 2) := by ring
      _ ≤ (Real.exp (2 * T) * Real.exp (-V X)) * ((1 + 4 * C) ^ 2 * G ^ 2) :=
          mul_le_mul hA2 (mul_le_mul_of_nonneg_right hD2 (sq_nonneg _)) (by positivity)
            (by positivity)
      _ = _ := by ring
  have hterm2 : (|B| * (|S1| * (T⁻¹ * W))) ^ 2 ≤ 2 * R ^ 2 * C ^ 2 * Real.exp 2 / T ^ 2 *
      (Real.exp (-(T⁻¹ * V X)) * W ^ 2) := by
    calc (|B| * (|S1| * (T⁻¹ * W))) ^ 2 = B ^ 2 * (S1 ^ 2 * (T⁻¹ ^ 2 * W ^ 2)) := by
          rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
      _ ≤ (2 * R ^ 2) * ((C ^ 2 * Real.exp 2 * Real.exp (-(T⁻¹ * V X))) *
          (T⁻¹ ^ 2 * W ^ 2)) :=
          mul_le_mul hB2 (mul_le_mul_of_nonneg_right hS2 (by positivity)) (by positivity)
            (by positivity)
      _ = _ := by field_simp
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hterm1 (zero_le_two : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hterm2 (zero_le_two : (0 : ℝ) ≤ 2))
  refine hsq.trans (hsum.trans (le_of_eq ?_))
  ring

end UniformLSI.Lib.UpperLap

end
