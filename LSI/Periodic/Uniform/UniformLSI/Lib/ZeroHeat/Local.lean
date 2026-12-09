module

public import Mathlib
public import UniformLSI.Lib.Kernel.Continuity

/-!
# Off-diagonal continuity of `g_ε` in `(ε, x)`

Part of `sec:common-positive-split#kernel-local-structure`: the kernel `g_ε(x)` is jointly continuous
in `(ε, x) ∈ ℝ≥0 × {x ≠ 0}`; in particular `g_ε → g_0` pointwise off the origin as `ε → 0`.
The domination of `Lib.Kernel.continuousAt_timeIntegral` is uniform in the heat time `ε`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace UniformLSI.Lib.ZeroHeat

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.Port

noncomputable section

theorem continuousAt_timeIntegral_prod (d : ℕ) {s : ℝ} (hsd : s < d) {p₀ : ℝ≥0 × Torus d}
    (hx₀ : p₀.2 ≠ 0) :
    ContinuousAt (fun p : ℝ≥0 × Torus d => ∫ u in Set.Ioi 0, integrand d s p.1 p.2 u) p₀ := by
  set c : ℝ := 4 * Real.pi ^ 2 with hc_def
  have hc : 0 < c := by positivity
  have hβ : -1 < ((d : ℝ) - s) / 2 - 1 := by linarith
  obtain ⟨i, hi⟩ : ∃ i, p₀.2 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx₀ (funext h)
  set δ₀ := ‖p₀.2 i‖ / 2 with hδ₀
  have hδ₀p : 0 < δ₀ := by have := norm_pos_iff.mpr hi; positivity
  obtain ⟨C, hC⟩ := abs_hk_sub_one_le_uniform d hδ₀p
  have hV : IsOpen {p : ℝ≥0 × Torus d | δ₀ < ‖p.2 i‖} :=
    isOpen_lt continuous_const (continuous_norm.comp ((continuous_apply i).comp continuous_snd))
  have hx₀V : p₀ ∈ {p : ℝ≥0 × Torus d | δ₀ < ‖p.2 i‖} := by
    show δ₀ < ‖p₀.2 i‖
    have := norm_pos_iff.mpr hi
    rw [hδ₀]; linarith
  refine continuousAt_of_dominated (bound := fun u => C * (u ^ (((d : ℝ) - s) / 2 - 1) *
    Real.exp (-(c * u)))) ?_ ?_ ((integrableOn_rpow_mul_exp hβ hc).const_mul C) ?_
  · exact Filter.Eventually.of_forall fun p => ContinuousOn.aestronglyMeasurable
      (fun u hu => (continuousAt_integrand s p.1 p.2 hu).continuousWithinAt) measurableSet_Ioi
  · filter_upwards [hV.mem_nhds hx₀V] with p hp
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    have hτ : 0 < u + p.1 := by have := p.1.2; positivity
    have hpos : 0 < u ^ (((d : ℝ) - s) / 2 - 1) := Real.rpow_pos_of_pos hu' _
    rw [integrand, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
    have h1 := hC p.2 i (le_of_lt hp) (u + p.1) hτ
    have h2 : Real.exp (-(c * (u + p.1))) ≤ Real.exp (-(c * u)) := by
      rw [Real.exp_le_exp]
      have := p.1.2
      nlinarith
    have hC0 : 0 ≤ C :=
      (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp (le_trans (abs_nonneg _) h1)
    calc u ^ (((d : ℝ) - s) / 2 - 1) * |hk d (u + p.1) p.2 - 1|
        ≤ u ^ (((d : ℝ) - s) / 2 - 1) * (C * Real.exp (-(c * u))) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
      _ = C * (u ^ (((d : ℝ) - s) / 2 - 1) * Real.exp (-(c * u))) := by ring
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    show ContinuousAt (fun p : ℝ≥0 × Torus d =>
      u ^ (((d : ℝ) - s) / 2 - 1) * (hk d (u + p.1) p.2 - 1)) p₀
    refine continuousAt_const.mul (ContinuousAt.sub ?_ continuousAt_const)
    have hτ : 0 < u + p₀.1 := by have := p₀.1.2; positivity
    exact (continuousAt_hk hτ p₀.2).comp (f := fun p : ℝ≥0 × Torus d => (u + (p.1 : ℝ), p.2))
      (by fun_prop : Continuous fun p : ℝ≥0 × Torus d => (u + (p.1 : ℝ), p.2)).continuousAt

/-- **Joint continuity of `g_ε(x)` in `(ε, x)` off the origin.** -/
theorem kernel_continuousOn_prod (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) :
    ContinuousOn (fun p : ℝ≥0 × Torus d => kernel d s a hd hs hsd ha p.1 p.2) {p | p.2 ≠ 0} := by
  intro p₀ hp₀
  have hx₀ : p₀.2 ≠ 0 := hp₀
  refine ContinuousAt.continuousWithinAt ?_
  have h := continuousAt_const (y := a / Real.Gamma (((d : ℝ) - s) / 2)) |>.mul
    (continuousAt_timeIntegral_prod d hsd hx₀)
  refine h.congr ?_
  filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hx₀] with p hp
  exact (kernel_eq_integral d s a hd hs hsd ha p.1 (fun h => hp h.2)).symm

/-- **Off-diagonal convergence** `g_ε(x) → g_0(x)` as `ε → 0`, for `x ≠ 0`. -/
theorem kernel_tendsto_offDiag (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (x : Torus d) (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ≥0 => kernel d s a hd hs hsd ha ε x) (𝓝 0)
      (𝓝 (kernel d s a hd hs hsd ha 0 x)) := by
  have h := (kernel_continuousOn_prod d s a hd hs hsd ha).continuousAt
    (x := ((0 : ℝ≥0), x)) (IsOpen.mem_nhds (isOpen_ne_fun continuous_snd continuous_const) hx)
  exact h.tendsto.comp (f := fun ε : ℝ≥0 => (ε, x))
    (by fun_prop : Continuous fun ε : ℝ≥0 => (ε, x)).continuousAt.tendsto

end

end UniformLSI.Lib.ZeroHeat

end
