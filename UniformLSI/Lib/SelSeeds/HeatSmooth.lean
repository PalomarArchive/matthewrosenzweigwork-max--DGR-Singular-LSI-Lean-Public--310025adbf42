module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.Defs
public import UniformLSI.Lib.Seeds.Heat
public import UniformLSI.Lib.CondPI.Trig
public import UniformLSI.Lib.CondPI.Approx
public import UniformLSI.Lib.PosSplit.LongSmooth

/-!
# Heat smoothing produces smooth functions

For an integrable `G` and `ε > 0`, `e^{εΔ} G (z) = ∑_k e^{-4π²|k|²ε} Re(e_k(z) Ĝ(-k))`, a series
whose termwise derivatives of every order are summable.  Hence `z ↦ e^{εΔ}G(z)` is a smooth test
on the one-particle configuration space (`isSmoothTest_heatSmooth`); in particular the positive
core `S_{R,ε}` is smooth (`isSmoothTest_shortKernel`).
-/

@[expose] public section

open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.Port UniformLSI.Lib.CondPI
  UniformLSI.Lib.PosSplit

noncomputable section

variable {d : ℕ}

theorem deriv_wave_eq (c : ℂ) : deriv (wave c) = wave (c * I) := by
  rw [deriv_wave]
  funext θ
  simp [wave, Complex.mul_re, Complex.mul_im]
  ring

theorem iteratedDeriv_wave (n : ℕ) (c : ℂ) : iteratedDeriv n (wave c) = wave (c * I ^ n) := by
  induction n generalizing c with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, deriv_wave_eq, pow_succ, mul_assoc]

theorem abs_wave_le (c : ℂ) (θ : ℝ) : |wave c θ| ≤ ‖c‖ := by
  rw [wave_eq]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem norm_phase_le (k : Fin d → ℤ) : ‖phase k‖ ≤ 2 * Real.pi * lone k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold lone; positivity) fun y => ?_
  rw [phase_apply, Real.norm_eq_abs]
  calc |∑ j, 2 * Real.pi * ((k j : ℤ) : ℝ) * y (0, j)|
      ≤ ∑ j, |2 * Real.pi * ((k j : ℤ) : ℝ) * y (0, j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, 2 * Real.pi * |((k j : ℤ) : ℝ)| * ‖y‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := PiLp.norm_apply_le y ((0 : Fin 1), j)
        rwa [Real.norm_eq_abs] at this
    _ = 2 * Real.pi * lone k * ‖y‖ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, lone]

theorem norm_iteratedFDeriv_wave_phase (c : ℂ) (k : Fin d → ℤ) (n : ℕ) (y : Cover d 1) :
    ‖iteratedFDeriv ℝ n (fun y : Cover d 1 => wave c (phase k y)) y‖ ≤
      ‖c‖ * (2 * Real.pi * lone k) ^ n := by
  have h1 : (fun y : Cover d 1 => wave c (phase k y)) = wave c ∘ (phase k) := rfl
  rw [h1, (phase k).iteratedFDeriv_comp_right ((contDiff_wave c).of_le (by exact_mod_cast le_top)) y
    le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h2 : ‖iteratedFDeriv ℝ n (wave c) (phase k y)‖ ≤ ‖c‖ := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, iteratedDeriv_wave]
    refine (abs_wave_le _ _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
  have h3 : ∏ _i : Fin n, ‖phase k‖ ≤ (2 * Real.pi * lone k) ^ n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_phase_le k) n
  exact mul_le_mul h2 h3 (by positivity) (norm_nonneg _)

theorem heatCoeff_nonneg (t : ℝ) (k : Fin d → ℤ) : 0 ≤ heatCoeff t k :=
  (Real.exp_pos _).le

theorem lone_le_freqSq (k : Fin d → ℤ) : lone k ≤ freqSq k := by
  unfold lone freqSq
  refine Finset.sum_le_sum fun j _ => ?_
  rcases eq_or_ne (k j) 0 with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ |((k j : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h
    rw [← sq_abs]
    nlinarith

theorem summable_heatCoeff_lone_pow {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    Summable fun k : Fin d → ℤ => heatCoeff ε k * lone k ^ n := by
  set a : ℝ := 4 * Real.pi ^ 2 * ε with ha
  have ha0 : 0 < a := by positivity
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (lone_nonneg k) n)) (fun k => ?_)
    ((summable_prod_exp_neg (d := d) (a := a / 2) (by positivity)).mul_left
      ((2 / a) ^ n * n.factorial))
  have hl := lone_nonneg k
  have h1 : heatCoeff ε k ≤ Real.exp (-(a * lone k)) := by
    unfold heatCoeff
    rw [Real.exp_le_exp]
    have := lone_le_freqSq k
    have : a * lone k ≤ a * freqSq k := mul_le_mul_of_nonneg_left this ha0.le
    rw [ha] at this ⊢
    linarith
  have h2 : lone k ^ n ≤ (2 / a) ^ n * n.factorial * Real.exp (a / 2 * lone k) := by
    have h := Real.pow_div_factorial_le_exp (x := a / 2 * lone k) (by positivity) n
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    rw [div_le_iff₀ hf] at h
    have e : lone k ^ n = (2 / a) ^ n * (a / 2 * lone k) ^ n := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e]
    calc (2 / a) ^ n * (a / 2 * lone k) ^ n
        ≤ (2 / a) ^ n * (Real.exp (a / 2 * lone k) * n.factorial) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  calc heatCoeff ε k * lone k ^ n
      ≤ Real.exp (-(a * lone k)) * ((2 / a) ^ n * n.factorial * Real.exp (a / 2 * lone k)) :=
        mul_le_mul h1 h2 (pow_nonneg hl n) (Real.exp_pos _).le
    _ = (2 / a) ^ n * n.factorial * Real.exp (-(a / 2 * lone k)) := by
        rw [mul_comm, mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- The Fourier series of a heat-smoothed integrable function. -/
theorem hasSum_heatSmooth {G : Torus d → ℝ} (hGi : Integrable G (torusHaar d)) {ε : ℝ≥0}
    (hε : 0 < (ε : ℝ)) (z : Torus d) :
    HasSum (fun k => heatCoeff (ε : ℝ) k * (UnitAddTorus.mFourier k z * fc G (-k)).re)
      (heatSmooth G ε z) := by
  set F : (Fin d → ℤ) → Torus d → ℝ := fun k w =>
    heatCoeff (ε : ℝ) k * (UnitAddTorus.mFourier k (z - w)).re * G w with hF
  have hFi : ∀ k, Integrable (F k) (torusHaar d) := fun k =>
    hGi.bdd_mul (c := heatCoeff (ε : ℝ) k)
      ((continuous_const.mul (Complex.continuous_re.comp ((UnitAddTorus.mFourier k).continuous.comp
        (continuous_const.sub continuous_id)))).aestronglyMeasurable)
      (Eventually.of_forall fun w => by
        rw [norm_mul, Real.norm_of_nonneg (heatCoeff_nonneg _ _), Real.norm_eq_abs]
        calc heatCoeff (ε : ℝ) k * |(UnitAddTorus.mFourier k (z - w)).re|
            ≤ heatCoeff (ε : ℝ) k * 1 :=
              mul_le_mul_of_nonneg_left (abs_re_mFourier_le k _) (heatCoeff_nonneg _ _)
          _ = _ := mul_one _)
  have hnorm : ∀ k, ∫ w, ‖F k w‖ ∂torusHaar d ≤ heatCoeff (ε : ℝ) k * ∫ w, |G w| ∂torusHaar d := by
    intro k
    rw [← integral_const_mul]
    refine integral_mono (hFi k).norm (hGi.abs.const_mul _) fun w => ?_
    simp only [hF, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), heatCoeff]
    have := abs_re_mFourier_le k (z - w)
    have h0 := abs_nonneg (G w)
    calc Real.exp _ * |(UnitAddTorus.mFourier k (z - w)).re| * |G w|
        ≤ Real.exp _ * 1 * |G w| := by gcongr
      _ = _ := by ring
  have hsum : Summable fun k => ∫ w, ‖F k w‖ ∂torusHaar d :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun w => norm_nonneg _) hnorm
      ((summable_heatCoeff (d := d) hε).mul_right _)
  have h := hasSum_integral_of_summable_integral_norm hFi hsum
  have htsum : ∫ w, ∑' k, F k w ∂torusHaar d = heatSmooth G ε z := by
    rw [heatSmooth_of_pos G hε]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [hF]
    rw [tsum_mul_right]
    rfl
  rw [htsum] at h
  convert h using 1
  funext k
  simp only [hF, mul_assoc]
  rw [integral_const_mul]
  congr 1
  have hc : Integrable (fun w => UnitAddTorus.mFourier k (z - w) * (G w : ℂ)) (torusHaar d) :=
    hGi.ofReal.bdd_mul ((UnitAddTorus.mFourier k).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun w => (norm_mFourier_apply k _).le)
  have e1 : ∫ w, (UnitAddTorus.mFourier k (z - w)).re * G w ∂torusHaar d =
      (∫ w, UnitAddTorus.mFourier k (z - w) * (G w : ℂ) ∂torusHaar d).re := by
    have h1 := integral_re hc
    simp only [RCLike.re_to_complex] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp
  rw [e1, fc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [mFourier_sub_apply]
  ring

/-- **Heat smoothing gives a smooth test.** -/
theorem isSmoothTest_heatSmooth {G : Torus d → ℝ} (hGi : Integrable G (torusHaar d))
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) :
    IsSmoothTest (fun Y : Config d 1 => heatSmooth G ε (Y 0)) := by
  unfold IsSmoothTest
  set c : (Fin d → ℤ) → ℂ := fun k => fc G (-k) with hc
  have hser : ((fun Y : Config d 1 => heatSmooth G ε (Y 0)) ∘ coverProj) =
      fun y => ∑' k, heatCoeff (ε : ℝ) k * wave (c k) (phase k y) := by
    funext y
    have h := hasSum_heatSmooth hGi hε (coverProj y 0)
    rw [Function.comp_apply, ← h.tsum_eq]
    congr 1
    funext k
    rw [mFourier_coverProj, wave_eq, hc, mul_comm (Complex.exp _)]
  rw [hser]
  have hcb : ∀ k, ‖c k‖ ≤ ∫ w, |G w| ∂torusHaar d := fun k => by
    simp only [hc, fc]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext w
    rw [norm_mul, norm_mFourier_apply, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine contDiff_tsum (N := ⊤)
    (v := fun n k => heatCoeff (ε : ℝ) k * ((∫ w, |G w| ∂torusHaar d) * (2 * Real.pi) ^ n *
      lone k ^ n)) ?_ ?_ ?_
  · intro k
    exact contDiff_const.mul ((contDiff_wave _).comp (phase k).contDiff)
  · intro n _
    have := (summable_heatCoeff_lone_pow (d := d) hε n).mul_left
      ((∫ w, |G w| ∂torusHaar d) * (2 * Real.pi) ^ n)
    refine this.congr fun k => ?_
    ring
  · intro n k y _
    have hcd : ContDiffAt ℝ n (fun y : Cover d 1 => wave (c k) (phase k y)) y :=
      ((contDiff_wave _).comp (phase k).contDiff).contDiffAt.of_le (by exact_mod_cast le_top)
    have e : (fun y : Cover d 1 => heatCoeff (ε : ℝ) k * wave (c k) (phase k y)) =
        fun y => heatCoeff (ε : ℝ) k • wave (c k) (phase k y) := rfl
    rw [e, iteratedFDeriv_const_smul_apply' hcd, norm_smul,
      Real.norm_of_nonneg (heatCoeff_nonneg _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (heatCoeff_nonneg _ _)
    refine (norm_iteratedFDeriv_wave_phase (c k) k n y).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcb k) (by positivity))
      (pow_nonneg (lone_nonneg k) n)

/-- **The positive core is smooth.** -/
theorem isSmoothTest_shortKernel {s a : ℝ} (hd : 1 ≤ d) (hsd : s < d) {p : ℕ}
    (hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) :
    IsSmoothTest (fun Y : Config d 1 => shortKernel d s a p R ε (Y 0)) := by
  have h : (fun Y : Config d 1 => shortKernel d s a p R ε (Y 0)) =
      fun Y => heatSmooth (shortKernel d s a p R 0) ε (Y 0) :=
    funext fun Y => Seeds.shortKernel_eq_heatSmooth hd hsd hp hR hε _
  rw [h]
  exact isSmoothTest_heatSmooth (integrable_integral_shortKernel hd hsd hp hR 0).1 hε

end

end UniformLSI.Lib.SelSeeds

end
