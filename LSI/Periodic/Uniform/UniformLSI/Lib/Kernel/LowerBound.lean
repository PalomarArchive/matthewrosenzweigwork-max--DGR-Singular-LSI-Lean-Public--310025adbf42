module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.HeatKernel
public import UniformLSI.Frozen.Kernel
public import UniformLSI.Lib.Kernel.Fubini

/-!
# Measurability and the uniform lower bound of `g_ε`

* `measurable_kernel`: `g_ε` is (everywhere) measurable on `𝕋^d`.
* `kernel_lower_bound`: `g_ε ≥ -L` on all of `𝕋^d`, uniformly in `ε ≥ 0` (graph obligation
  `sec:common-positive-split#kernel-lower-bound`). Proof by subordination: since
  `p_τ ≥ 0`, `p_{t+ε}(x) - 1 ≥ -1` for `t ≤ 1`, and `|p_{t+ε}(x) - 1| ≤ C e^{-4π²t}` for `t ≥ 1`;
  hence the time integrand is `≥ -B t^{α/2-1} e^{-4π²t}`, whose integral is finite (Gamma).
  At the exceptional collision point the value is `0 ≥ -L`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace UniformLSI.Lib.Kernel

open UniformLSI

variable {d : ℕ}

/-! ### Measurability -/

theorem measurable_kernel (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) : Measurable (kernel d s a hd hs hsd ha ε) := by
  classical
  set F : Torus d × ℝ → ℝ :=
    (Set.univ ×ˢ Set.Ioi 0).piecewise (fun q => integrand d s ε q.1 q.2) 0 with hF_def
  have hF : Measurable F :=
    (continuousOn_integrand_prod s ε).measurable_piecewise continuousOn_const
      (MeasurableSet.univ.prod measurableSet_Ioi)
  have hΦ : Measurable fun x => ∫ u, F (x, u) ∂(volume.restrict (Set.Ioi (0 : ℝ))) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  have heq : kernel d s a hd hs hsd ha ε = fun x => if ε = 0 ∧ x = 0 then 0 else
      a / Real.Gamma (((d : ℝ) - s) / 2) *
        ∫ u, F (x, u) ∂(volume.restrict (Set.Ioi (0 : ℝ))) := by
    funext x
    by_cases hx : ε = 0 ∧ x = 0
    · rw [kernel, ite_eq_left hx, ite_eq_left hx]
    · rw [kernel_eq_integral d s a hd hs hsd ha ε hx, ite_eq_right hx]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      rw [hF_def, Set.piecewise_eq_of_mem _ _ _ (Set.mk_mem_prod (Set.mem_univ x) hu)]
  have hset : MeasurableSet {x : Torus d | ε = 0 ∧ x = 0} := by
    have : {x : Torus d | ε = 0 ∧ x = 0} = {_x : Torus d | ε = 0} ∩ {0} := by
      ext x; simp
    rw [this]
    exact (MeasurableSet.const _).inter (measurableSet_singleton 0)
  rw [heq]
  exact Measurable.ite hset measurable_const (measurable_const.mul hΦ)

/-! ### Lower bound -/

/-- The constant `B` of the lower bound for the time integrand. -/
noncomputable def lbConst (d : ℕ) : ℝ :=
  (1 + ∑' k, tailCoeff (d := d) 1 k) * Real.exp (4 * Real.pi ^ 2)

theorem lbConst_nonneg (d : ℕ) : 0 ≤ lbConst d := by
  have : 0 ≤ ∑' k, tailCoeff (d := d) 1 k := tsum_nonneg (tailCoeff_nonneg 1)
  unfold lbConst
  positivity

/-- `p_{u+ε}(x) - 1 ≥ -B e^{-4π²u}` for every `u > 0`, `ε ≥ 0`, `x`. -/
theorem hk_sub_one_ge (ε : ℝ≥0) (x : Torus d) {u : ℝ} (hu : 0 < u) :
    -(lbConst d * Real.exp (-(4 * Real.pi ^ 2 * u))) ≤ hk d (u + ε) x - 1 := by
  set c : ℝ := 4 * Real.pi ^ 2 with hc_def
  have hc : 0 < c := by positivity
  set T := ∑' k, tailCoeff (d := d) 1 k with hT_def
  have hT : 0 ≤ T := tsum_nonneg (tailCoeff_nonneg 1)
  have hτ : 0 < u + ε := by positivity
  have hB : lbConst d = (1 + T) * Real.exp c := rfl
  rw [hB]
  rcases le_or_gt u 1 with hu1 | hu1
  · have hpos := hk_pos hτ x
    have h1 : 1 ≤ Real.exp c * Real.exp (-(c * u)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have : 1 ≤ (1 + T) * Real.exp c * Real.exp (-(c * u)) := by
      calc (1 : ℝ) ≤ 1 * (Real.exp c * Real.exp (-(c * u))) := by rw [one_mul]; exact h1
        _ ≤ (1 + T) * (Real.exp c * Real.exp (-(c * u))) := by gcongr; linarith
        _ = _ := by ring
    linarith
  · have hτ1 : 1 ≤ u + ε := by have := ε.2; linarith
    have habs : |hk d (u + ε) x - 1| ≤ T * Real.exp c * Real.exp (-(c * u)) := by
      calc |hk d (u + ε) x - 1| ≤ ∑' k, tailCoeff (d := d) (u + ε) k := abs_hk_sub_one_le hτ x
        _ ≤ Real.exp (-(c * (u + ε - 1))) * T := tsum_tailCoeff_le one_pos hτ1
        _ ≤ Real.exp (-(c * (u - 1))) * T := by
            gcongr
            have := ε.2
            nlinarith
        _ = T * Real.exp c * Real.exp (-(c * u)) := by rw [exp_shift]; ring
    have h2 : T * Real.exp c * Real.exp (-(c * u)) ≤ (1 + T) * Real.exp c * Real.exp (-(c * u)) := by
      gcongr
      linarith
    have := neg_abs_le (hk d (u + ε) x - 1)
    linarith

/-- **Uniform lower bound** of `g_ε`: there is `L ≥ 0` with `g_ε(x) ≥ -L` for all `ε ≥ 0` and
all `x ∈ 𝕋^d` (at the exceptional collision point the value is `0`). -/
theorem kernel_lower_bound (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (ε : ℝ≥0) (x : Torus d), -L ≤ kernel d s a hd hs hsd ha ε x := by
  set c : ℝ := 4 * Real.pi ^ 2 with hc_def
  have hc : 0 < c := by positivity
  have hα : 0 < ((d : ℝ) - s) / 2 := by linarith
  have hβ : -1 < ((d : ℝ) - s) / 2 - 1 := by linarith
  have hΓ : 0 < Real.Gamma (((d : ℝ) - s) / 2) := Real.Gamma_pos_of_pos hα
  set B := lbConst d with hB_def
  have hB : 0 ≤ B := lbConst_nonneg d
  refine ⟨a * B * (1 / c) ^ (((d : ℝ) - s) / 2), by positivity, fun ε x => ?_⟩
  by_cases hx : ε = 0 ∧ x = 0
  · rw [kernel, ite_eq_left hx]
    have : 0 ≤ a * B * (1 / c) ^ (((d : ℝ) - s) / 2) := by positivity
    linarith
  · have hx' : ε ≠ 0 ∨ x ≠ 0 := by tauto
    rw [kernel_eq_integral d s a hd hs hsd ha ε hx]
    have hint := integrableOn_integrand d hsd ε x hx'
    have hmaj := ((integrableOn_rpow_mul_exp hβ hc).const_mul B).neg
    have hmono : ∫ u in Set.Ioi 0, -(B * (u ^ (((d : ℝ) - s) / 2 - 1) * Real.exp (-(c * u)))) ≤
        ∫ u in Set.Ioi 0, integrand d s ε x u := by
      refine setIntegral_mono_on hmaj hint measurableSet_Ioi fun u hu => ?_
      have hu' : 0 < u := hu
      have h := hk_sub_one_ge ε x hu'
      have hp : 0 ≤ u ^ (((d : ℝ) - s) / 2 - 1) := (Real.rpow_pos_of_pos hu' _).le
      have := mul_le_mul_of_nonneg_left h hp
      simp only [integrand]
      linarith
    rw [integral_neg, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hα hc] at hmono
    have hκ : 0 ≤ a / Real.Gamma (((d : ℝ) - s) / 2) := by positivity
    have := mul_le_mul_of_nonneg_left hmono hκ
    have e : a / Real.Gamma (((d : ℝ) - s) / 2) *
        -(B * ((1 / c) ^ (((d : ℝ) - s) / 2) * Real.Gamma (((d : ℝ) - s) / 2))) =
        -(a * B * (1 / c) ^ (((d : ℝ) - s) / 2)) := by
      field_simp
    linarith

end UniformLSI.Lib.Kernel
