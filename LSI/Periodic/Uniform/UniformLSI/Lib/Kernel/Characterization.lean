module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.FreqSq
public import UniformLSI.Frozen.HeatKernel
public import UniformLSI.Frozen.Kernel
public import UniformLSI.Lib.Port.FourierUniqueness
public import UniformLSI.Lib.Kernel.Fubini

/-!
# Fourier characterization of `g_ε`

Fubini on `𝕋^d × (0, ∞)` and `∫₀^∞ t^{α/2-1} e^{-rt} dt = Γ(α/2) r^{-α/2}` give
`ĝ_ε(0) = 0`, `ĝ_ε(k) = a (2π|k|)^{s-d} e^{-4π²|k|²ε}`; `L¹` Fourier uniqueness gives the
uniqueness clause.
-/

@[expose] public section

open MeasureTheory Complex
open scoped NNReal

namespace UniformLSI.Lib.Kernel

open UniformLSI UniformLSI.Lib.Port

variable {d : ℕ}

theorem integrable_mFourier_smul {f : Torus d → ℝ} (hf : Integrable f (torusHaar d))
    (k : Fin d → ℤ) :
    Integrable (fun x => UnitAddTorus.mFourier (-k) x • (f x : ℂ)) (torusHaar d) :=
  hf.ofReal.bdd_mul (c := 1) (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (norm_mFourier_apply _ x).le)

theorem integrable_mFourier (k : Fin d → ℤ) :
    Integrable (fun x => UnitAddTorus.mFourier (-k) x) (torusHaar d) :=
  Integrable.of_bound (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => (norm_mFourier_apply _ x).le)

/-- Fourier coefficients of the time integrand at a fixed positive time. -/
theorem integral_mFourier_mul_integrand (s : ℝ) (ε : ℝ≥0) (k : Fin d → ℤ) {u : ℝ} (hu : 0 < u) :
    ∫ x, UnitAddTorus.mFourier (-k) x * (integrand d s ε x u : ℂ) ∂torusHaar d =
      ((u ^ (((d : ℝ) - s) / 2 - 1) : ℝ) : ℂ) *
        ((heatCoeff (u + ε) k : ℂ) - if k = 0 then 1 else 0) := by
  have hτ : 0 < u + ε := by positivity
  have hp : ∀ x, UnitAddTorus.mFourier (-k) x * (integrand d s ε x u : ℂ) =
      ((u ^ (((d : ℝ) - s) / 2 - 1) : ℝ) : ℂ) *
        (UnitAddTorus.mFourier (-k) x • (hk d (u + ε) x : ℂ) - UnitAddTorus.mFourier (-k) x) := by
    intro x
    simp only [integrand, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, smul_eq_mul]
    ring
  simp_rw [hp]
  rw [integral_const_mul, integral_sub (integrable_mFourier_smul (integrable_hk hτ) k)
    (integrable_mFourier k), integral_mFourier]
  have hc : ∫ x, UnitAddTorus.mFourier (-k) x • (hk d (u + ε) x : ℂ) ∂torusHaar d =
      UnitAddTorus.mFourierCoeff (fun x => (heatKernel d ⟨u + ε, hτ⟩ x : ℂ)) k := rfl
  rw [hc, heatKernel_fourierCoeff']
  simp only [neg_eq_zero]
  rfl

/-- The Gamma integral with a time shift. -/
theorem integral_rpow_mul_exp_shift {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (ε : ℝ) :
    ∫ u in Set.Ioi 0, u ^ (β - 1) * Real.exp (-(r * (u + ε))) =
      Real.exp (-(r * ε)) * ((1 / r) ^ β * Real.Gamma β) := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hr, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [mul_add, neg_add, Real.exp_add]
  ring

theorem one_div_rpow_eq {d : ℕ} {s : ℝ} {f : ℝ} (hf : 0 < f) :
    (1 / (4 * Real.pi ^ 2 * f)) ^ (((d : ℝ) - s) / 2) =
      (2 * Real.pi * Real.sqrt f) ^ (s - d) := by
  have hx : 0 ≤ 2 * Real.pi * Real.sqrt f := by positivity
  have hr : 0 < 4 * Real.pi ^ 2 * f := by positivity
  rw [show s - (d : ℝ) = 2 * ((s - d) / 2) by ring, Real.rpow_mul hx,
    show (2 * Real.pi * Real.sqrt f) ^ (2 : ℝ) = 4 * Real.pi ^ 2 * f by
      rw [Real.rpow_two, mul_pow, Real.sq_sqrt hf.le]; ring,
    one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
  congr 1
  ring

/-- Fourier coefficients of `g_ε`. -/
theorem kernel_fourierCoeff (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => (kernel d s a hd hs hsd ha ε x : ℂ)) k =
      if k = 0 then 0 else
        ((a * (2 * Real.pi * Real.sqrt (freqSq k)) ^ (s - d) *
          Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (ε : ℝ))) : ℝ) : ℂ) := by
  set κ : ℝ := a / Real.Gamma (((d : ℝ) - s) / 2) with hκ
  have hα : 0 < ((d : ℝ) - s) / 2 := by linarith
  -- Fubini integrand
  set H : Torus d → ℝ → ℂ :=
    fun x u => UnitAddTorus.mFourier (-k) x * (integrand d s ε x u : ℂ) with hH_def
  have hHi : Integrable (Function.uncurry H) ((torusHaar d).prod (volume.restrict (Set.Ioi 0))) := by
    have hG := integrable_integrand_prod d hsd ε
    refine hG.norm.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
    · exact ((UnitAddTorus.mFourier (-k)).continuous.comp continuous_fst).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (aestronglyMeasurable_integrand_prod s ε))
    · simp only [Function.uncurry, H, norm_mul, norm_mFourier_apply, one_mul, Complex.norm_real]
      rfl
  -- step 1: replace the kernel by its time integral
  have step1 : UnitAddTorus.mFourierCoeff (fun x => (kernel d s a hd hs hsd ha ε x : ℂ)) k =
      (κ : ℂ) * ∫ x, (∫ u in Set.Ioi 0, H x u) ∂torusHaar d := by
    rw [mFourierCoeff_eq_integral_torusHaar, ← integral_const_mul]
    refine integral_congr_ae ((kernel_ae_eq d s a hd hs hsd ha ε).mono fun x hx => ?_)
    simp only [hH_def]
    rw [hx, integral_const_mul, integral_complex_ofReal, smul_eq_mul, Complex.ofReal_mul]
    ring
  -- step 2: Fubini and the inner Fourier coefficients
  have step2 : ∫ x, (∫ u in Set.Ioi 0, H x u) ∂torusHaar d =
      ∫ u in Set.Ioi 0, ((u ^ (((d : ℝ) - s) / 2 - 1) : ℝ) : ℂ) *
        ((heatCoeff (u + ε) k : ℂ) - if k = 0 then 1 else 0) := by
    rw [integral_integral_swap hHi]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu =>
      integral_mFourier_mul_integrand s ε k hu
  rw [step1, step2]
  split_ifs with hk
  · subst hk
    simp [heatCoeff, freqSq_zero]
  · have hf : 0 < freqSq k := lt_of_lt_of_le one_pos (one_le_freqSq hk)
    set r : ℝ := 4 * Real.pi ^ 2 * freqSq k with hr_def
    have hr : 0 < r := by positivity
    have hint : ∀ u : ℝ, ((u ^ (((d : ℝ) - s) / 2 - 1) : ℝ) : ℂ) *
        ((heatCoeff (u + ε) k : ℂ) - 0) =
        ((u ^ (((d : ℝ) - s) / 2 - 1) * Real.exp (-(r * (u + ε))) : ℝ) : ℂ) := by
      intro u
      rw [sub_zero, heatCoeff, Complex.ofReal_mul]
    simp_rw [hint]
    rw [integral_complex_ofReal, integral_rpow_mul_exp_shift hα hr, ← Complex.ofReal_mul]
    congr 1
    rw [hr_def, one_div_rpow_eq (d := d) (s := s) hf, hκ]
    have hΓ : Real.Gamma (((d : ℝ) - s) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    field_simp

/-- The uniqueness clause. -/
theorem kernel_unique (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) (h : Torus d → ℝ) (hi : Integrable h (torusHaar d))
    (hc : ∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff (fun x => (h x : ℂ)) k =
      UnitAddTorus.mFourierCoeff (fun x => (kernel d s a hd hs hsd ha ε x : ℂ)) k) :
    h =ᵐ[torusHaar d] kernel d s a hd hs hsd ha ε := by
  have hK := integrable_kernel d s a hd hs hsd ha ε
  have hdiff : ∀ k, UnitAddTorus.mFourierCoeff
      (fun x => ((h x - kernel d s a hd hs hsd ha ε x : ℝ) : ℂ)) k = 0 := by
    intro k
    have e : UnitAddTorus.mFourierCoeff
        (fun x => ((h x - kernel d s a hd hs hsd ha ε x : ℝ) : ℂ)) k =
        UnitAddTorus.mFourierCoeff (fun x => (h x : ℂ)) k -
          UnitAddTorus.mFourierCoeff (fun x => (kernel d s a hd hs hsd ha ε x : ℂ)) k := by
      simp only [mFourierCoeff_eq_integral_torusHaar]
      rw [← integral_sub (integrable_mFourier_smul hi k) (integrable_mFourier_smul hK k)]
      congr 1
      funext x
      rw [Complex.ofReal_sub, smul_sub]
    rw [e, hc k, sub_self]
  have h0 := ae_eq_zero_of_mFourierCoeff_eq_zero
    (fun x => h x - kernel d s a hd hs hsd ha ε x) (hi.sub hK) hdiff
  filter_upwards [h0] with x hx
  exact sub_eq_zero.mp hx

/-- The full characterization (frozen form). -/
theorem kernel_characterization' (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) :
    Integrable (kernel d s a hd hs hsd ha ε) (torusHaar d) ∧
    (∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (fun x => (kernel d s a hd hs hsd ha ε x : ℂ)) k =
        if k = 0 then 0 else
          ((a * (2 * Real.pi * Real.sqrt (freqSq k)) ^ (s - d) *
            Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (ε : ℝ))) : ℝ) : ℂ)) ∧
    (∀ h : Torus d → ℝ, Integrable h (torusHaar d) →
      (∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff (fun x => (h x : ℂ)) k =
        UnitAddTorus.mFourierCoeff (fun x => (kernel d s a hd hs hsd ha ε x : ℂ)) k) →
      h =ᵐ[torusHaar d] kernel d s a hd hs hsd ha ε) :=
  ⟨integrable_kernel d s a hd hs hsd ha ε, kernel_fourierCoeff d s a hd hs hsd ha ε,
    kernel_unique d s a hd hs hsd ha ε⟩

end UniformLSI.Lib.Kernel
