module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.HeatKernel
public import UniformLSI.Frozen.Kernel
public import UniformLSI.Lib.Kernel.Fubini

/-!
# Continuity of `g_ε` off the origin

Part of the graph obligation `sec:common-positive-split#kernel-local-structure` consumed by the
smooth-core proposition: `g_ε` is continuous on `{x ≠ 0}` (every `ε ≥ 0`).

Proof: on `{x : ‖xᵢ‖ > δ₀}` the off-diagonal Jacobi bound gives `p_t(x) ≤ M(δ₀)` for `t ≤ 1`
uniformly, hence `|p_τ(x) - 1| ≤ C(δ₀) e^{-4π²τ}` for all `τ > 0`; dominated convergence in
the time integral (2.1) then gives continuity.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace UniformLSI.Lib.Kernel

open UniformLSI UniformLSI.Lib.Port

variable {d : ℕ}

/-- Uniform small-time bound of the heat kernel away from the origin. -/
theorem hk_le_uniform (d : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ M : ℝ, ∀ (x : Torus d) (i : Fin d), δ₀ ≤ ‖x i‖ →
      ∀ t : ℝ, 0 < t → t ≤ 1 → hk d t x ≤ M := by
  set S0 := ∑' n : ℤ, Real.exp (-(((0 : ℝ) - n) ^ 2 / 4)) with hS0
  set Bu := Real.sqrt (4 * Real.pi * 2) * ∑' n : ℤ, gW 2 n with hBu
  set δ := δ₀ ^ 2 / 8 with hδ
  have hδp : 0 < δ := by positivity
  have hS0p : 0 ≤ S0 := tsum_nonneg fun n => (Real.exp_pos _).le
  have hBup : 0 ≤ Bu := mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun n => (gW_pos 2 n).le)
  refine ⟨Bu * S0 ^ (d - 1) * (d.factorial / δ ^ d), fun x i hxi t ht ht1 => ?_⟩
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact i.elim0
  obtain ⟨r, hr, hr2⟩ := exists_lift (x i)
  have hnorm : ‖x i‖ = |r| := by
    rw [← hr]
    exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using hr2)
  have hr2' : δ₀ ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hδ₀, ← hnorm]; exact hxi)
  set B := ∑' n : ℤ, Real.exp (-((r - n) ^ 2 / 8)) with hB
  have hBle : B ≤ Bu := by
    have h1 := theta1R_eq (t := 2) two_pos r
    have h2 := theta1R_le (t := 2) two_pos (r : UnitAddCircle)
    have hs : 0 < Real.sqrt (4 * Real.pi * 2) := by positivity
    have e : ∑' n : ℤ, Real.exp (-((r - n) ^ 2 / (4 * 2))) = B := by norm_num [hB]
    rw [e] at h1
    have : B = Real.sqrt (4 * Real.pi * 2) * theta1R 2 r := by
      rw [h1]; field_simp
    rw [this, hBu]
    exact mul_le_mul_of_nonneg_left h2 hs.le
  have hBp : 0 ≤ B := tsum_nonneg fun n => (Real.exp_pos _).le
  set u := 1 / t with hu
  have hup : 0 < u := by positivity
  show heatKernel d ⟨t, ht⟩ x ≤ _
  rw [heatKernel_eq_prod ⟨t, ht⟩ x, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hθi : theta1R t (x i) ≤ u * (Real.exp (-(δ * u)) * Bu) := by
    have h := theta1R_le_offdiag ht ht1 hr2
    rw [hr] at h
    refine h.trans ?_
    rw [← hu]
    gcongr
    rw [hδ, hu]
    have : δ₀ ^ 2 / 8 * (1 / t) = δ₀ ^ 2 / (8 * t) := by field_simp
    rw [this]
    gcongr
  have hP : ∏ j ∈ Finset.univ.erase i, theta1R t (x j) ≤ (S0 * u) ^ (d - 1) := by
    have : ∏ j ∈ Finset.univ.erase i, theta1R t (x j) ≤
        ∏ j ∈ Finset.univ.erase i, (S0 * u) := by
      refine Finset.prod_le_prod₀ (fun j _ => (theta1R_pos ht _).le) fun j _ => ?_
      refine (theta1R_le ht _).trans ((tsum_gW_le ht ht1).trans (le_of_eq ?_))
      rw [hu, hS0]
      ring
    rwa [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin] at this
  have hpow : u ^ d = u ^ (d - 1) * u := by rw [← pow_succ, Nat.sub_add_cancel hd1]
  have hbd := one_div_pow_mul_exp_le hδp ht d
  rw [← hu] at hbd
  calc theta1R t (x i) * ∏ j ∈ Finset.univ.erase i, theta1R t (x j)
      ≤ u * (Real.exp (-(δ * u)) * Bu) * (S0 * u) ^ (d - 1) :=
        mul_le_mul hθi hP (Finset.prod_nonneg fun j _ => (theta1R_pos ht _).le) (by positivity)
    _ = Bu * S0 ^ (d - 1) * (u ^ d * Real.exp (-(δ * u))) := by rw [hpow]; ring
    _ ≤ Bu * S0 ^ (d - 1) * (d.factorial / δ ^ d) := by gcongr

/-- Uniform exponential bound `|p_τ(x) - 1| ≤ C e^{-4π²τ}` on `{‖xᵢ‖ ≥ δ₀}`, all `τ > 0`. -/
theorem abs_hk_sub_one_le_uniform (d : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ C : ℝ, ∀ (x : Torus d) (i : Fin d), δ₀ ≤ ‖x i‖ → ∀ τ : ℝ, 0 < τ →
      |hk d τ x - 1| ≤ C * Real.exp (-(4 * Real.pi ^ 2 * τ)) := by
  set c : ℝ := 4 * Real.pi ^ 2 with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨M, hM⟩ := hk_le_uniform d hδ₀
  set T := ∑' k, tailCoeff (d := d) 1 k
  have hT : 0 ≤ T := tsum_nonneg (tailCoeff_nonneg 1)
  refine ⟨(T + |M| + 1) * Real.exp c, fun x i hxi τ hτ => ?_⟩
  rcases le_or_gt τ 1 with hτ1 | hτ1
  · have hpos := hk_pos hτ x
    have hle := hM x i hxi τ hτ hτ1
    have h1 : 1 ≤ Real.exp c * Real.exp (-(c * τ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have habs : |hk d τ x - 1| ≤ |M| + 1 := by
      rw [abs_le]; constructor <;> linarith [le_abs_self M]
    calc |hk d τ x - 1| ≤ (|M| + 1) * 1 := by rw [mul_one]; exact habs
      _ ≤ (T + |M| + 1) * (Real.exp c * Real.exp (-(c * τ))) := by
          gcongr
          linarith
      _ = _ := by ring
  · calc |hk d τ x - 1| ≤ ∑' k, tailCoeff (d := d) τ k := abs_hk_sub_one_le hτ x
      _ ≤ Real.exp (-(c * (τ - 1))) * T := tsum_tailCoeff_le one_pos hτ1.le
      _ = T * Real.exp c * Real.exp (-(c * τ)) := by rw [exp_shift]; ring
      _ ≤ (T + |M| + 1) * Real.exp c * Real.exp (-(c * τ)) := by
          gcongr
          linarith [abs_nonneg M]
      _ = _ := by ring

/-- The time integral of (2.1) is continuous at every `x₀ ≠ 0`. -/
theorem continuousAt_timeIntegral (d : ℕ) {s : ℝ} (hsd : s < d) (ε : ℝ≥0) {x₀ : Torus d}
    (hx₀ : x₀ ≠ 0) :
    ContinuousAt (fun x => ∫ u in Set.Ioi 0, integrand d s ε x u) x₀ := by
  set c : ℝ := 4 * Real.pi ^ 2 with hc_def
  have hc : 0 < c := by positivity
  have hβ : -1 < ((d : ℝ) - s) / 2 - 1 := by linarith
  obtain ⟨i, hi⟩ : ∃ i, x₀ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx₀ (funext h)
  set δ₀ := ‖x₀ i‖ / 2 with hδ₀
  have hδ₀p : 0 < δ₀ := by have := norm_pos_iff.mpr hi; positivity
  obtain ⟨C, hC⟩ := abs_hk_sub_one_le_uniform d hδ₀p
  have hV : IsOpen {x : Torus d | δ₀ < ‖x i‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_apply i))
  have hx₀V : x₀ ∈ {x : Torus d | δ₀ < ‖x i‖} := by
    show δ₀ < ‖x₀ i‖
    have := norm_pos_iff.mpr hi
    rw [hδ₀]; linarith
  refine continuousAt_of_dominated (bound := fun u => C * (u ^ (((d : ℝ) - s) / 2 - 1) *
    Real.exp (-(c * u)))) ?_ ?_ ((integrableOn_rpow_mul_exp hβ hc).const_mul C) ?_
  · exact Filter.Eventually.of_forall fun x => ContinuousOn.aestronglyMeasurable
      (fun u hu => (continuousAt_integrand s ε x hu).continuousWithinAt) measurableSet_Ioi
  · filter_upwards [hV.mem_nhds hx₀V] with x hx
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    have hτ : 0 < u + ε := by positivity
    have hpos : 0 < u ^ (((d : ℝ) - s) / 2 - 1) := Real.rpow_pos_of_pos hu' _
    rw [integrand, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
    have h1 := hC x i (le_of_lt hx) (u + ε) hτ
    have h2 : Real.exp (-(c * (u + ε))) ≤ Real.exp (-(c * u)) := by
      rw [Real.exp_le_exp]
      have := ε.2
      nlinarith
    have hC0 : 0 ≤ C :=
      (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp (le_trans (abs_nonneg _) h1)
    calc u ^ (((d : ℝ) - s) / 2 - 1) * |hk d (u + ε) x - 1|
        ≤ u ^ (((d : ℝ) - s) / 2 - 1) * (C * Real.exp (-(c * u))) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
      _ = C * (u ^ (((d : ℝ) - s) / 2 - 1) * Real.exp (-(c * u))) := by ring
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    show ContinuousAt (fun x => u ^ (((d : ℝ) - s) / 2 - 1) * (hk d (u + ε) x - 1)) x₀
    exact continuousAt_const.mul
      ((continuous_hk (by positivity : 0 < u + ε)).continuousAt.sub continuousAt_const)

/-- **Continuity of `g_ε` off the origin** (fixed statement of the core brief). -/
theorem kernel_continuousOn_ne_zero (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) : ContinuousOn (kernel d s a hd hs hsd ha ε) {x | x ≠ 0} := by
  intro x₀ hx₀
  have hx₀' : x₀ ≠ 0 := hx₀
  refine ContinuousAt.continuousWithinAt ?_
  have h := continuousAt_const (y := a / Real.Gamma (((d : ℝ) - s) / 2)) |>.mul
    (continuousAt_timeIntegral d hsd ε hx₀')
  refine h.congr ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hx₀'] with x hx
  exact (kernel_eq_integral d s a hd hs hsd ha ε (fun h => hx h.2)).symm

end UniformLSI.Lib.Kernel
