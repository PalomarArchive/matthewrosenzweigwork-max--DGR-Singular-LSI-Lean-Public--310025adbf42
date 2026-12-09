module

public import Mathlib

/-!
# Smooth cutoffs for the upper-Laplacian Poincaré bound

The source uses the Lipschitz cutoffs `(1 - V/T)_+` and the clipping at `±R`, admitted "by smooth
approximation". We use smooth replacements directly:

* `upCut s = smoothTransition (2 - s)`: smooth, `[0,1]`-valued, `1` on `s ≤ 1`, `0` on `s ≥ 2`,
  with bounded derivative vanishing on `s > 2`;
* `upClip R t = t · upCut (t² / R²)`: smooth, equal to `t` for `t² ≤ R²`, `|upClip R t| ≤ |t|`,
  `upClip R t ^ 2 ≤ 2 R²`, with derivative bounded by a constant independent of `R`.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff

namespace UniformLSI.Lib.UpperLap

/-- The smooth cutoff `s ↦ smoothTransition (2 - s)`. -/
noncomputable def upCut (s : ℝ) : ℝ := Real.smoothTransition (2 - s)

theorem contDiff_upCut : ContDiff ℝ ∞ upCut :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id)

theorem differentiable_upCut : Differentiable ℝ upCut :=
  contDiff_upCut.differentiable (by simp)

theorem upCut_nonneg (s : ℝ) : 0 ≤ upCut s := Real.smoothTransition.nonneg _

theorem upCut_le_one (s : ℝ) : upCut s ≤ 1 := Real.smoothTransition.le_one _

theorem upCut_of_le_one {s : ℝ} (hs : s ≤ 1) : upCut s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem upCut_of_two_le {s : ℝ} (hs : 2 ≤ s) : upCut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem deriv_upCut_of_two_lt {s : ℝ} (hs : 2 < s) : deriv upCut s = 0 := by
  have h : upCut =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht => upCut_of_two_le (le_of_lt ht)
  rw [h.deriv_eq, deriv_const]

theorem deriv_upCut_of_lt_one {s : ℝ} (hs : s < 1) : deriv upCut s = 0 := by
  have h : upCut =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Iio.mem_nhds hs) fun t ht => upCut_of_le_one (le_of_lt ht)
  rw [h.deriv_eq, deriv_const]

theorem continuous_deriv_upCut : Continuous (deriv upCut) :=
  contDiff_upCut.continuous_deriv (by simp)

/-- A uniform bound on `|upCut'|`. -/
theorem exists_bound_deriv_upCut : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |deriv upCut s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    continuous_deriv_upCut.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  by_cases h1 : s < 1
  · rw [deriv_upCut_of_lt_one h1, abs_zero]; exact le_max_right _ _
  by_cases h2 : 2 < s
  · rw [deriv_upCut_of_two_lt h2, abs_zero]; exact le_max_right _ _
  push Not at h1 h2
  have := hC s ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- The smooth clipping `t ↦ t · upCut (t² / R²)`. -/
noncomputable def upClip (R t : ℝ) : ℝ := t * upCut (t ^ 2 / R ^ 2)

theorem contDiff_upClip (R : ℝ) : ContDiff ℝ ∞ (upClip R) :=
  contDiff_id.mul (contDiff_upCut.comp ((contDiff_id.pow 2).div_const _))

theorem hasDerivAt_upClip (R t : ℝ) :
    HasDerivAt (upClip R)
      (upCut (t ^ 2 / R ^ 2) + 2 * (t ^ 2 / R ^ 2) * deriv upCut (t ^ 2 / R ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / R ^ 2) (2 * t / R ^ 2) t := by
    have := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const (R ^ 2)
    have hf : (fun t : ℝ => t ^ 2 / R ^ 2) = fun t => t * t / R ^ 2 := by funext t; ring
    rw [hf]
    convert this using 1
    ring
  have h2 := (differentiable_upCut _).hasDerivAt.comp t h1
  have h : HasDerivAt (fun t => t * upCut (t ^ 2 / R ^ 2)) _ t := (hasDerivAt_id' t).mul h2
  unfold upClip
  convert h using 1
  ring

theorem upClip_of_sq_le {R t : ℝ} (hR : 0 < R) (h : t ^ 2 ≤ R ^ 2) : upClip R t = t := by
  unfold upClip
  rw [upCut_of_le_one ((div_le_one (by positivity)).2 h), mul_one]

theorem abs_upClip_le (R t : ℝ) : |upClip R t| ≤ |t| := by
  unfold upClip
  rw [abs_mul, abs_of_nonneg (upCut_nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (upCut_le_one _)

theorem upClip_sq_le {R : ℝ} (hR : 0 < R) (t : ℝ) : upClip R t ^ 2 ≤ 2 * R ^ 2 := by
  by_cases h : t ^ 2 ≤ 2 * R ^ 2
  · calc upClip R t ^ 2 = |upClip R t| ^ 2 := (sq_abs _).symm
      _ ≤ |t| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_upClip_le R t) 2
      _ = t ^ 2 := sq_abs _
      _ ≤ 2 * R ^ 2 := h
  · push Not at h
    have h2 : 2 ≤ t ^ 2 / R ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    unfold upClip
    rw [upCut_of_two_le h2]
    nlinarith [sq_nonneg R]

theorem sub_upClip_sq_le (R t : ℝ) : (t - upClip R t) ^ 2 ≤ t ^ 2 := by
  have h : t - upClip R t = t * (1 - upCut (t ^ 2 / R ^ 2)) := by unfold upClip; ring
  rw [h, mul_pow]
  have h0 := upCut_nonneg (t ^ 2 / R ^ 2)
  have h1 := upCut_le_one (t ^ 2 / R ^ 2)
  have : (1 - upCut (t ^ 2 / R ^ 2)) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg t]

/-- A uniform bound on `|upClip R'|`, independent of `R`. -/
theorem abs_deriv_upClip_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ s, |deriv upCut s| ≤ C)
    {R : ℝ} (hR : 0 < R) (t : ℝ) : |deriv (upClip R) t| ≤ 1 + 4 * C := by
  rw [(hasDerivAt_upClip R t).deriv]
  set u := t ^ 2 / R ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  by_cases h2 : 2 < u
  · rw [upCut_of_two_le h2.le, deriv_upCut_of_two_lt h2]; simp; linarith
  · push Not at h2
    calc |upCut u + 2 * u * deriv upCut u| ≤ |upCut u| + |2 * u * deriv upCut u| :=
          abs_add_le _ _
      _ ≤ 1 + 2 * 2 * C := by
          rw [abs_of_nonneg (upCut_nonneg u), abs_mul, abs_mul, abs_of_nonneg hu0]
          have := hC u
          have := upCut_le_one u
          have : |(2 : ℝ)| = 2 := by norm_num
          rw [this]
          nlinarith [abs_nonneg (deriv upCut u)]
      _ = 1 + 4 * C := by ring

end UniformLSI.Lib.UpperLap

end
