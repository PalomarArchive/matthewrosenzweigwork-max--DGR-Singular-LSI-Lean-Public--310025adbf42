module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.FreqSq
public import UniformLSI.Frozen.HeatKernel
public import UniformLSI.Lib.Port.HeatKernel
public import UniformLSI.Lib.Kernel.ThetaBounds

/-!
# Heat-kernel bounds used by the kernel representation (2.1)

`hk d τ x` is the heat series of `heatKernel` with a real time argument (definitionally equal to
`heatKernel` at positive times). We prove: exponential convergence `|p_τ - 1| ≤ C e^{-4π²τ}`,
joint continuity on `(0, ∞) × 𝕋^d`, `∫ p_τ dm = 1`, `‖p_τ - 1‖₁ ≤ 2`, and the pointwise and
`L¹` time bounds `|p_{t+ε}(x) - 1| ≤ C e^{-4π²t}` (off the collision point) and
`‖p_{t+ε} - 1‖₁ ≤ C e^{-4π²t}`.
-/

@[expose] public section

open MeasureTheory Complex
open scoped NNReal

namespace UniformLSI.Lib.Kernel

open UniformLSI UniformLSI.Lib.Port

variable {d : ℕ}

/-- The heat series with a real time argument. -/
noncomputable def hk (d : ℕ) (τ : ℝ) (x : Torus d) : ℝ :=
  ∑' k : Fin d → ℤ, Real.exp (-(4 * Real.pi ^ 2 * freqSq k * τ)) * (UnitAddTorus.mFourier k x).re

theorem heatKernel_eq_hk (t : Set.Ioi (0 : ℝ)) (x : Torus d) :
    heatKernel d t x = hk d t x := rfl

theorem hk_pos {τ : ℝ} (hτ : 0 < τ) (x : Torus d) : 0 < hk d τ x :=
  heatKernel_pos ⟨τ, hτ⟩ x

/-! ### Frequencies -/

theorem freqSq_nonneg (k : Fin d → ℤ) : 0 ≤ freqSq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem freqSq_zero : freqSq (0 : Fin d → ℤ) = 0 := by simp [freqSq]

theorem one_le_freqSq {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ freqSq k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have h1 : (1 : ℝ) ≤ |((k i : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  calc (1 : ℝ) ≤ ((k i : ℤ) : ℝ) ^ 2 := (one_le_sq_iff_one_le_abs _).mpr h1
    _ ≤ freqSq k := Finset.single_le_sum (f := fun j => ((k j : ℤ) : ℝ) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem abs_re_mFourier_le (k : Fin d → ℤ) (x : Torus d) :
    |(UnitAddTorus.mFourier k x).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_mFourier_apply k x).le

/-! ### Exponential convergence to equilibrium -/

/-- The nonzero-frequency heat multipliers. -/
noncomputable def tailCoeff (τ : ℝ) (k : Fin d → ℤ) : ℝ := if k = 0 then 0 else heatCoeff τ k

theorem tailCoeff_nonneg (τ : ℝ) (k : Fin d → ℤ) : 0 ≤ tailCoeff τ k := by
  unfold tailCoeff
  split_ifs
  · exact le_rfl
  · exact (heatCoeff_pos _ _).le

theorem summable_tailCoeff {τ : ℝ} (hτ : 0 < τ) : Summable (tailCoeff (d := d) τ) := by
  refine Summable.of_nonneg_of_le (tailCoeff_nonneg τ) (fun k => ?_) (summable_heatCoeff hτ)
  unfold tailCoeff
  split_ifs
  · exact (heatCoeff_pos _ _).le
  · exact le_rfl

theorem hasSum_hk_sub_one {τ : ℝ} (hτ : 0 < τ) (x : Torus d) :
    HasSum (fun k => tailCoeff τ k * (UnitAddTorus.mFourier k x).re) (hk d τ x - 1) := by
  have h1 := (heatKernel_summable' d ⟨τ, hτ⟩ x).hasSum
  have h2 := hasSum_ite_eq (0 : Fin d → ℤ) (1 : ℝ)
  convert h1.sub h2 using 1
  · funext k
    by_cases hk : k = 0
    · subst hk
      simp [tailCoeff, freqSq_zero, UnitAddTorus.mFourier_zero]
    · simp [tailCoeff, hk, heatCoeff]
  · rfl

theorem abs_hk_sub_one_le {τ : ℝ} (hτ : 0 < τ) (x : Torus d) :
    |hk d τ x - 1| ≤ ∑' k, tailCoeff (d := d) τ k := by
  rw [← (hasSum_hk_sub_one hτ x).tsum_eq, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (summable_tailCoeff hτ).hasSum fun k => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tailCoeff_nonneg τ k)]
  calc tailCoeff τ k * |(UnitAddTorus.mFourier k x).re| ≤ tailCoeff τ k * 1 :=
        mul_le_mul_of_nonneg_left (abs_re_mFourier_le k x) (tailCoeff_nonneg τ k)
    _ = tailCoeff τ k := mul_one _

theorem tailCoeff_le {τ₀ τ : ℝ} (h : τ₀ ≤ τ) (k : Fin d → ℤ) :
    tailCoeff τ k ≤ Real.exp (-(4 * Real.pi ^ 2 * (τ - τ₀))) * tailCoeff τ₀ k := by
  unfold tailCoeff
  split_ifs with hk
  · simp
  · rw [heatCoeff, heatCoeff, ← Real.exp_add, Real.exp_le_exp]
    have hf := one_le_freqSq hk
    have hc : (0 : ℝ) ≤ 4 * Real.pi ^ 2 := by positivity
    have := mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hf)) (sub_nonneg.mpr h)
    nlinarith

theorem tsum_tailCoeff_le {τ₀ τ : ℝ} (hτ₀ : 0 < τ₀) (h : τ₀ ≤ τ) :
    ∑' k, tailCoeff (d := d) τ k ≤
      Real.exp (-(4 * Real.pi ^ 2 * (τ - τ₀))) * ∑' k, tailCoeff (d := d) τ₀ k := by
  rw [← tsum_mul_left]
  exact (summable_tailCoeff (hτ₀.trans_le h)).tsum_le_tsum (tailCoeff_le h)
    ((summable_tailCoeff hτ₀).mul_left _)

/-! ### Continuity -/

theorem continuousAt_hk {τ : ℝ} (hτ : 0 < τ) (x : Torus d) :
    ContinuousAt (fun p : ℝ × Torus d => hk d p.1 p.2) (τ, x) := by
  have hs : Set.Ioi (τ / 2) ×ˢ (Set.univ : Set (Torus d)) ∈ nhds (τ, x) :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨by simp only [Set.mem_Ioi]; linarith, trivial⟩
  refine (continuousOn_tsum (u := heatCoeff (d := d) (τ / 2)) (fun k => ?_)
    (summable_heatCoeff (by linarith)) (fun k p hp => ?_)).continuousAt hs
  · exact ((Real.continuous_exp.comp (by fun_prop)).mul (Complex.continuous_re.comp
      ((UnitAddTorus.mFourier k).continuous.comp continuous_snd))).continuousOn
  · have hp1 : τ / 2 < p.1 := hp.1
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h2 : Real.exp (-(4 * Real.pi ^ 2 * freqSq k * p.1)) ≤ heatCoeff (τ / 2) k := by
      rw [heatCoeff, Real.exp_le_exp, neg_le_neg_iff]
      have := freqSq_nonneg k
      have hc : (0 : ℝ) ≤ 4 * Real.pi ^ 2 := by positivity
      have := mul_nonneg (mul_nonneg hc this) (sub_nonneg.mpr hp1.le)
      nlinarith
    calc Real.exp (-(4 * Real.pi ^ 2 * freqSq k * p.1)) * |(UnitAddTorus.mFourier k p.2).re|
        ≤ heatCoeff (τ / 2) k * 1 :=
          mul_le_mul h2 (abs_re_mFourier_le k p.2) (abs_nonneg _) (heatCoeff_pos _ _).le
      _ = heatCoeff (τ / 2) k := mul_one _

theorem continuous_hk {τ : ℝ} (hτ : 0 < τ) : Continuous (hk d τ) :=
  continuous_iff_continuousAt.mpr fun x =>
    (continuousAt_hk hτ x).comp (f := fun y : Torus d => (τ, y))
      (by fun_prop : Continuous fun y : Torus d => (τ, y)).continuousAt

/-! ### Integrals over the torus -/

theorem abs_hk_le {τ : ℝ} (hτ : 0 < τ) (x : Torus d) :
    |hk d τ x| ≤ ∑' k, tailCoeff (d := d) τ k + 1 := by
  have := abs_hk_sub_one_le hτ x
  have h := abs_sub_abs_le_abs_sub (hk d τ x) 1
  rw [abs_one] at h
  linarith

theorem integrable_hk {τ : ℝ} (hτ : 0 < τ) : Integrable (hk d τ) (torusHaar d) :=
  Integrable.of_bound (continuous_hk hτ).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_hk_le hτ x)

theorem integral_hk {τ : ℝ} (hτ : 0 < τ) : ∫ x, hk d τ x ∂torusHaar d = 1 := by
  have h := heatKernel_fourierCoeff' d ⟨τ, hτ⟩ 0
  rw [mFourierCoeff_eq_integral_torusHaar] at h
  simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul,
    freqSq_zero, mul_zero, zero_mul, Real.exp_zero, Complex.ofReal_one] at h
  have h' : ((∫ x, hk d τ x ∂torusHaar d : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    exact h
  exact_mod_cast h'

theorem integral_abs_hk_sub_one_le_two {τ : ℝ} (hτ : 0 < τ) :
    ∫ x, |hk d τ x - 1| ∂torusHaar d ≤ 2 := by
  have hi := integrable_hk (d := d) hτ
  calc ∫ x, |hk d τ x - 1| ∂torusHaar d ≤ ∫ x, (hk d τ x + 1) ∂torusHaar d := by
        refine integral_mono (hi.sub (integrable_const 1)).abs (hi.add (integrable_const 1))
          fun x => ?_
        have := hk_pos hτ x
        rw [abs_le]
        constructor <;> linarith
    _ = 2 := by
        rw [integral_add hi (integrable_const 1), integral_hk hτ]
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
        norm_num

/-! ### Time bounds -/

theorem exp_shift (c t : ℝ) :
    Real.exp (-(c * (t - 1))) = Real.exp c * Real.exp (-(c * t)) := by
  rw [← Real.exp_add]
  ring_nf

/-- Pointwise exponential bound off the collision point. -/
theorem exists_abs_hk_sub_one_le (d : ℕ) (ε : ℝ≥0) (x : Torus d) (hx : ε ≠ 0 ∨ x ≠ 0) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t →
      |hk d (t + ε) x - 1| ≤ C * Real.exp (-(4 * Real.pi ^ 2 * t)) := by
  set c : ℝ := 4 * Real.pi ^ 2 with hc_def
  have hc : 0 < c := by positivity
  by_cases hε : ε = 0
  · have hx' : x ≠ 0 := hx.resolve_left (not_not.mpr hε)
    obtain ⟨M, hM⟩ := heatKernel_bdd_of_ne_zero hx'
    set T := ∑' k, tailCoeff (d := d) 1 k
    have hT : 0 ≤ T := tsum_nonneg (tailCoeff_nonneg 1)
    refine ⟨(T + |M| + 1) * Real.exp c, fun t ht => ?_⟩
    have he : ((ε : ℝ≥0) : ℝ) = 0 := by rw [hε]; rfl
    rw [he, add_zero]
    rcases le_or_gt t 1 with ht1 | ht1
    · have hpos := hk_pos ht x
      have hle : hk d t x ≤ M := hM ⟨t, ht⟩ ht1
      have h1 : 1 ≤ Real.exp c * Real.exp (-(c * t)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have habs : |hk d t x - 1| ≤ |M| + 1 := by
        rw [abs_le]; constructor <;> linarith [le_abs_self M]
      calc |hk d t x - 1| ≤ (|M| + 1) * 1 := by rw [mul_one]; exact habs
        _ ≤ (T + |M| + 1) * (Real.exp c * Real.exp (-(c * t))) := by
            gcongr
            linarith
        _ = _ := by ring
    · calc |hk d t x - 1| ≤ ∑' k, tailCoeff (d := d) t k := abs_hk_sub_one_le ht x
        _ ≤ Real.exp (-(c * (t - 1))) * T := tsum_tailCoeff_le one_pos ht1.le
        _ = T * Real.exp c * Real.exp (-(c * t)) := by rw [exp_shift]; ring
        _ ≤ (T + |M| + 1) * Real.exp c * Real.exp (-(c * t)) := by
            gcongr
            linarith [abs_nonneg M]
        _ = _ := by ring
  · have hεp : (0 : ℝ) < ε := lt_of_le_of_ne ε.2 (fun h => hε (by exact_mod_cast h.symm))
    refine ⟨∑' k, tailCoeff (d := d) ε k, fun t ht => ?_⟩
    calc |hk d (t + ε) x - 1| ≤ ∑' k, tailCoeff (d := d) (t + ε) k :=
          abs_hk_sub_one_le (by positivity) x
      _ ≤ Real.exp (-(c * (t + ε - ε))) * ∑' k, tailCoeff (d := d) ε k :=
          tsum_tailCoeff_le hεp (by linarith)
      _ = _ := by rw [add_sub_cancel_right, mul_comm]

/-- `L¹(m)` exponential bound, uniform in `ε`. -/
theorem exists_integral_abs_hk_sub_one_le (d : ℕ) :
    ∃ C : ℝ, ∀ (ε : ℝ≥0) (t : ℝ), 0 < t →
      ∫ x, |hk d (t + ε) x - 1| ∂torusHaar d ≤ C * Real.exp (-(4 * Real.pi ^ 2 * t)) := by
  set c : ℝ := 4 * Real.pi ^ 2 with hc_def
  have hc : 0 < c := by positivity
  set T := ∑' k, tailCoeff (d := d) 1 k
  have hT : 0 ≤ T := tsum_nonneg (tailCoeff_nonneg 1)
  refine ⟨(2 + T) * Real.exp c, fun ε t ht => ?_⟩
  have hτ : 0 < t + ε := by positivity
  rcases le_or_gt t 1 with ht1 | ht1
  · have h1 : 1 ≤ Real.exp c * Real.exp (-(c * t)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc ∫ x, |hk d (t + ε) x - 1| ∂torusHaar d ≤ 2 * 1 := by
          rw [mul_one]; exact integral_abs_hk_sub_one_le_two hτ
      _ ≤ (2 + T) * (Real.exp c * Real.exp (-(c * t))) := by
          gcongr
          linarith
      _ = _ := by ring
  · have hτ1 : 1 ≤ t + ε := by have := ε.2; linarith
    have hpt : ∀ x, |hk d (t + ε) x - 1| ≤ T * Real.exp c * Real.exp (-(c * t)) := by
      intro x
      calc |hk d (t + ε) x - 1| ≤ ∑' k, tailCoeff (d := d) (t + ε) k := abs_hk_sub_one_le hτ x
        _ ≤ Real.exp (-(c * (t + ε - 1))) * T := tsum_tailCoeff_le one_pos hτ1
        _ ≤ Real.exp (-(c * (t - 1))) * T := by
            gcongr
            have := ε.2
            nlinarith
        _ = T * Real.exp c * Real.exp (-(c * t)) := by rw [exp_shift]; ring
    have hi := integrable_hk (d := d) hτ
    calc ∫ x, |hk d (t + ε) x - 1| ∂torusHaar d
        ≤ ∫ _x, T * Real.exp c * Real.exp (-(c * t)) ∂torusHaar d :=
          integral_mono (hi.sub (integrable_const 1)).abs (integrable_const _) hpt
      _ = T * Real.exp c * Real.exp (-(c * t)) := by
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ (2 + T) * Real.exp c * Real.exp (-(c * t)) := by
          gcongr
          linarith
      _ = _ := by ring

/-- The Gamma-type majorant `t^β e^{-ct}` is integrable on `(0, ∞)` for `β > -1`, `c > 0`. -/
theorem integrableOn_rpow_mul_exp {β c : ℝ} (hβ : -1 < β) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ β * Real.exp (-(c * t))) (Set.Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow hβ one_pos hc).congr_fun
    (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

end UniformLSI.Lib.Kernel
