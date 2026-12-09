module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.Fourier
public import UniformLSI.Lib.ReplGap.Heat
public import UniformLSI.Lib.PosSplit.Main
public import UniformLSI.Lib.GlobalPI.KernelLap

/-!
# Heat-smoothed kernels: the hypotheses of smooth transfer

For an integrable `G` and `ε > 0`, `G_ε = p_ε * G` is continuous, bounded by
`sup |p_ε| · ‖G‖₁`, and has Fourier coefficients `e^{-4π²|k|²ε} Ĝ(k)`.  Applied to the kernel
`g_ε` and to the smooth remainder `K_{R,ε} = e^{εΔ} K_R`, this gives continuity, evenness,
Fourier positivity, the summability hypothesis of `smooth_transfer`, and the monotone bounds
`D_{K'} ≤ D_K`, `L_{K'} ≤ L_K` when `0 ≤ K̂' ≤ K̂`.  Namespace `UniformLSI.Lib.Completion`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal ComplexOrder

namespace UniformLSI.Lib.Completion

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.CondPI UniformLSI.Lib.SmoothTransfer
  UniformLSI.Lib.PosSplit

variable {d : ℕ}

/-! ### Generic heat smoothing -/

theorem hk_abs_le_of_le {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h : τ₀ ≤ τ) (x : Torus d) :
    |hk d τ x| ≤ ∑' k, tailCoeff (d := d) τ₀ k + 1 := by
  have h1 := abs_hk_le (h0.trans_le h) x
  have h2 := tsum_tailCoeff_le (d := d) h0 h
  have h3 : Real.exp (-(4 * Real.pi ^ 2 * (τ - τ₀))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have h4 : 0 ≤ ∑' k, tailCoeff (d := d) τ₀ k := tsum_nonneg fun k => tailCoeff_nonneg τ₀ k
  nlinarith

theorem integrable_hk_mul {G : Torus d → ℝ} (hGi : Integrable G (torusHaar d)) {τ : ℝ}
    (hτ : 0 < τ) :
    Integrable (fun q : Torus d × Torus d => hk d τ (q.1 - q.2) * G q.2)
      ((torusHaar d).prod (torusHaar d)) := by
  obtain ⟨C, _, hC⟩ := exists_bound_hk (d := d) hτ
  refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod (hGi.norm.const_mul C)) ?_
    (Eventually.of_forall fun q => ?_)
  · exact ((continuous_hk hτ).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      hGi.1.comp_snd
  · rw [norm_mul, Real.norm_eq_abs, one_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

theorem integrable_hk_sub_mul {G : Torus d → ℝ} (hGi : Integrable G (torusHaar d)) {τ : ℝ}
    (hτ : 0 < τ) (x : Torus d) :
    Integrable (fun w => hk d τ (x - w) * G w) (torusHaar d) := by
  obtain ⟨C, _, hC⟩ := exists_bound_hk (d := d) hτ
  exact hGi.bdd_mul ((continuous_hk hτ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hC _)

theorem continuous_heatSmooth {G : Torus d → ℝ} (hGi : Integrable G (torusHaar d)) {ε : ℝ≥0}
    (hε : 0 < (ε : ℝ)) : Continuous (heatSmooth G ε) := by
  rw [heatSmooth_of_pos G hε]
  obtain ⟨C, _, hC⟩ := exists_bound_hk (d := d) hε
  refine continuous_of_dominated (bound := fun w => C * ‖G w‖) (fun x => ?_) (fun x => ?_)
    (hGi.norm.const_mul C) (Eventually.of_forall fun w => ?_)
  · exact ((continuous_hk hε).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hGi.1
  · refine Eventually.of_forall fun w => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · exact ((continuous_hk hε).comp (continuous_id.sub continuous_const)).mul continuous_const

theorem abs_heatSmooth_le {G : Torus d → ℝ} (hGi : Integrable G (torusHaar d)) {ε : ℝ≥0}
    (hε : 0 < (ε : ℝ)) {C : ℝ} (hC : ∀ v, |hk d ε v| ≤ C) (x : Torus d) :
    |heatSmooth G ε x| ≤ C * ∫ w, |G w| ∂torusHaar d := by
  rw [heatSmooth_of_pos G hε]
  calc |∫ w, hk d ε (x - w) * G w ∂torusHaar d|
      ≤ ∫ w, |hk d ε (x - w) * G w| ∂torusHaar d := abs_integral_le_integral_abs
    _ ≤ ∫ w, C * |G w| ∂torusHaar d := by
        refine integral_mono (integrable_hk_sub_mul hGi hε x).abs (hGi.abs.const_mul C)
          fun w => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
    _ = C * ∫ w, |G w| ∂torusHaar d := integral_const_mul _ _

theorem mFourierCoeff_heatSmooth {G : Torus d → ℝ} (hGi : Integrable G (torusHaar d))
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => (heatSmooth G ε x : ℂ)) k =
      (Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (ε : ℝ))) : ℂ) *
        UnitAddTorus.mFourierCoeff (fun x => (G x : ℂ)) k := by
  have h := ReplGap.mFourierCoeff_conv (k := hk d ε) (F := G) (integrable_hk_mul hGi hε) k
  have hk' : UnitAddTorus.mFourierCoeff (fun x => (hk d ε x : ℂ)) k =
      (Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (ε : ℝ))) : ℂ) :=
    Port.heatKernel_fourierCoeff' d ⟨ε, hε⟩ k
  rw [hk'] at h
  rw [heatSmooth_of_pos G hε]
  exact h

/-! ### Generic Fourier bounds -/

theorem sqrt_freqSq_le_lone (k : Fin d → ℤ) : Real.sqrt (freqSq k) ≤ lone k := by
  have h : freqSq k ≤ lone k ^ 2 := by
    unfold freqSq lone
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin d)))
      (f := fun j => |((k j : ℤ) : ℝ)|) (fun j _ => abs_nonneg _)
    simpa [sq_abs] using this
  calc Real.sqrt (freqSq k) ≤ Real.sqrt (lone k ^ 2) := Real.sqrt_le_sqrt h
    _ = lone k := Real.sqrt_sq (lone_nonneg k)

theorem summable_of_exp_bound {K : Torus d → ℝ} {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (h : ∀ k, fcoef K k ≤ C * Real.exp (-(b * lone k))) :
    Summable fun k : Fin d → ℤ => (1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_prod_exp_neg (d := d) (a := b / 4) (by positivity)).mul_left
      (Real.sqrt C * (1 + 4 / b)))
  have hl := lone_nonneg k
  have hs : Real.sqrt (fcoef K k) ≤ Real.sqrt C * Real.exp (-(b / 2 * lone k)) := by
    calc Real.sqrt (fcoef K k) ≤ Real.sqrt (C * Real.exp (-(b * lone k))) := Real.sqrt_le_sqrt (h k)
      _ = Real.sqrt C * Real.exp (-(b / 2 * lone k)) := by
        rw [Real.sqrt_mul hC]
        congr 1
        have : Real.exp (-(b * lone k)) = Real.exp (-(b / 2 * lone k)) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [this, Real.sqrt_sq (Real.exp_pos _).le]
  have ht : lone k ≤ 4 / b * Real.exp (b / 4 * lone k) := by
    have := Real.add_one_le_exp (b / 4 * lone k)
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    nlinarith [Real.exp_pos (b / 4 * lone k)]
  have he : Real.exp (b / 4 * lone k) * Real.exp (-(b / 2 * lone k)) =
      Real.exp (-(b / 4 * lone k)) := by rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-(b / 2 * lone k)) ≤ Real.exp (-(b / 4 * lone k)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hsq := Real.sqrt_nonneg C
  calc (1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k)
      ≤ (1 + lone k) * (Real.sqrt C * Real.exp (-(b / 2 * lone k))) :=
        mul_le_mul (by linarith [sqrt_freqSq_le_lone k]) hs (Real.sqrt_nonneg _) (by positivity)
    _ = Real.sqrt C * (Real.exp (-(b / 2 * lone k)) + lone k * Real.exp (-(b / 2 * lone k))) := by
        ring
    _ ≤ Real.sqrt C * (Real.exp (-(b / 4 * lone k)) +
          4 / b * Real.exp (-(b / 4 * lone k))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add he2 ?_) hsq
        calc lone k * Real.exp (-(b / 2 * lone k))
            ≤ 4 / b * Real.exp (b / 4 * lone k) * Real.exp (-(b / 2 * lone k)) :=
              mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
          _ = 4 / b * Real.exp (-(b / 4 * lone k)) := by rw [mul_assoc, he]
    _ = Real.sqrt C * (1 + 4 / b) * Real.exp (-(b / 4 * lone k)) := by ring

theorem fourier_mono {K K' : Torus d → ℝ}
    (hKF : ∀ k, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k)
    (hKs : Summable fun k : Fin d → ℤ => (1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K k))
    (h0 : ∀ k, 0 ≤ fcoef K' k) (hle : ∀ k, fcoef K' k ≤ fcoef K k) :
    (Summable fun k : Fin d → ℤ => (1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K' k)) ∧
      fourierDefect K' ≤ fourierDefect K ∧ fourierLip K' ≤ fourierLip K := by
  have hKs' : Summable fun k : Fin d → ℤ =>
      (1 + Real.sqrt (freqSq k)) * Real.sqrt (fcoef K' k) :=
    Summable.of_nonneg_of_le (fun k => by positivity)
      (fun k => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hle k)) (by positivity)) hKs
  refine ⟨hKs', ?_, ?_⟩
  · unfold fourierDefect
    refine Summable.tsum_le_tsum (fun k => ?_) (summable_defect_terms hKs')
      (summable_defect_terms hKs)
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hle k)) (by positivity)
  · have hL0 : 0 ≤ fourierLip K := Real.iSup_nonneg fun v => Real.sqrt_nonneg _
    have : Nonempty {v : EuclideanSpace ℝ (Fin d) // ‖v‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
    unfold fourierLip
    refine ciSup_le fun v => ?_
    set w : Fin d → ℝ := fun j => v.1 j with hw
    have hsK := summable_lip_terms hKF hKs w
    have hsK' : Summable fun k : Fin d → ℤ =>
        4 * Real.pi ^ 2 * fcoef K' k * (∑ j, (k j : ℝ) * w j) ^ 2 :=
      Summable.of_nonneg_of_le (fun k => by have := h0 k; positivity)
        (fun k => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hle k) (by positivity)) (sq_nonneg _)) hsK
    have h1 : ∑' k : Fin d → ℤ, 4 * Real.pi ^ 2 * fcoef K' k * (∑ j, (k j : ℝ) * w j) ^ 2 ≤
        ∑' k : Fin d → ℤ, 4 * Real.pi ^ 2 * fcoef K k * (∑ j, (k j : ℝ) * w j) ^ 2 :=
      Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hle k) (by positivity)) (sq_nonneg _)) hsK' hsK
    have h2 := tsum_lip_le hKF hKs w
    have h3 : ∑ j, w j ^ 2 ≤ 1 := by
      have hn := EuclideanSpace.norm_eq v.1
      have hv := v.2
      have hsum : ∑ j, w j ^ 2 = ‖v.1‖ ^ 2 := by
        rw [hn, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [hsum]
      nlinarith [norm_nonneg v.1]
    have h4 : fourierLip K ^ 2 * ∑ j, w j ^ 2 ≤ fourierLip K ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) h3
    calc Real.sqrt (∑' k : Fin d → ℤ, 4 * Real.pi ^ 2 * fcoef K' k * (∑ j, (k j : ℝ) * v.1 j) ^ 2)
        ≤ Real.sqrt (fourierLip K ^ 2) := Real.sqrt_le_sqrt ((h1.trans h2).trans h4)
      _ = fourierLip K := Real.sqrt_sq hL0

/-! ### The kernel `g_ε` at positive heat -/

section KernelHeat

variable (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)

theorem kernel_eq_heatSmooth (ε : ℝ≥0) :
    kernel d s a hd hs hsd ha ε = heatSmooth (kernel d s a hd hs hsd ha 0) ε := by
  funext x
  have h := kernel_add_const_eq_heatSmooth d s a hd hs hsd ha 0 ε x
  simp only [add_zero] at h
  exact h

theorem continuous_kernel {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) :
    Continuous (kernel d s a hd hs hsd ha ε) := by
  rw [kernel_eq_heatSmooth s a hd hs hsd ha ε]
  exact continuous_heatSmooth (integrable_kernel d s a hd hs hsd ha 0) hε

/-- uniform sup bound of `g_ε` for `ε ≥ τ > 0`. -/
theorem abs_kernel_le {τ : ℝ} (hτ : 0 < τ) {ε : ℝ≥0} (hτε : τ ≤ ε) (x : Torus d) :
    |kernel d s a hd hs hsd ha ε x| ≤ (∑' k, tailCoeff (d := d) τ k + 1) *
      ∫ w, |kernel d s a hd hs hsd ha 0 w| ∂torusHaar d := by
  rw [kernel_eq_heatSmooth s a hd hs hsd ha ε]
  exact abs_heatSmooth_le (integrable_kernel d s a hd hs hsd ha 0) (hτ.trans_le hτε)
    (fun v => hk_abs_le_of_le hτ hτε v) x

theorem fcoef_kernel (ε : ℝ≥0) (k : Fin d → ℤ) :
    fcoef (kernel d s a hd hs hsd ha ε) k = if k = 0 then 0 else
      a * (2 * Real.pi * Real.sqrt (freqSq k)) ^ (s - d) *
        Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (ε : ℝ))) := by
  unfold fcoef
  rw [kernel_fourierCoeff d s a hd hs hsd ha ε k]
  split_ifs
  · simp
  · exact Complex.ofReal_re _

theorem kernel_fourierNonneg (ε : ℝ≥0) (k : Fin d → ℤ) (_hk : k ≠ 0) :
    0 ≤ UnitAddTorus.mFourierCoeff (fun x => (kernel d s a hd hs hsd ha ε x : ℂ)) k := by
  rw [kernel_fourierCoeff d s a hd hs hsd ha ε k]
  split_ifs
  · exact le_rfl
  · refine Complex.zero_le_real.2 ?_
    have : 0 ≤ (2 * Real.pi * Real.sqrt (freqSq k)) ^ (s - d) :=
      Real.rpow_nonneg (by positivity) _
    have := Real.exp_pos (-(4 * Real.pi ^ 2 * freqSq k * (ε : ℝ)))
    positivity

theorem fcoef_kernel_nonneg (ε : ℝ≥0) (k : Fin d → ℤ) :
    0 ≤ fcoef (kernel d s a hd hs hsd ha ε) k := by
  rw [fcoef_kernel s a hd hs hsd ha ε k]
  split_ifs
  · exact le_rfl
  · have : 0 ≤ (2 * Real.pi * Real.sqrt (freqSq k)) ^ (s - d) :=
      Real.rpow_nonneg (by positivity) _
    have := Real.exp_pos (-(4 * Real.pi ^ 2 * freqSq k * (ε : ℝ)))
    positivity

theorem fcoef_kernel_anti {τ ε : ℝ≥0} (h : τ ≤ ε) (k : Fin d → ℤ) :
    fcoef (kernel d s a hd hs hsd ha ε) k ≤ fcoef (kernel d s a hd hs hsd ha τ) k := by
  rw [fcoef_kernel s a hd hs hsd ha ε k, fcoef_kernel s a hd hs hsd ha τ k]
  split_ifs
  · exact le_rfl
  · have : 0 ≤ (2 * Real.pi * Real.sqrt (freqSq k)) ^ (s - d) :=
      Real.rpow_nonneg (by positivity) _
    have hf := freqSq_nonneg k
    have hτε : (τ : ℝ) ≤ ε := h
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : 0 ≤ 4 * Real.pi ^ 2 * freqSq k := by positivity
    nlinarith

theorem summable_kernel {τ : ℝ≥0} (hτ : 0 < (τ : ℝ)) :
    Summable fun k : Fin d → ℤ => (1 + Real.sqrt (freqSq k)) *
      Real.sqrt (fcoef (kernel d s a hd hs hsd ha τ) k) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  refine summable_of_exp_bound (b := 4 * Real.pi ^ 2 * τ / d) (C := a) (by positivity) ha.le
    fun k => ?_
  rw [fcoef_kernel s a hd hs hsd ha τ k]
  split_ifs with hk
  · subst hk; simpa [lone] using ha.le
  · have hf1 := one_le_freqSq hk
    have h1 : (2 * Real.pi * Real.sqrt (freqSq k)) ^ (s - d) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
      have : 1 ≤ Real.sqrt (freqSq k) := Real.one_le_sqrt.2 hf1
      nlinarith [Real.pi_gt_three]
    have h0 : 0 ≤ (2 * Real.pi * Real.sqrt (freqSq k)) ^ (s - d) :=
      Real.rpow_nonneg (by positivity) _
    -- `|k|² ≥ lone/d`
    have hl : lone k / d ≤ freqSq k := by
      have hsq := lone_sq_le k
      have hl1 : 1 ≤ lone k := by
        have := sqrt_freqSq_le_lone k
        have : 1 ≤ Real.sqrt (freqSq k) := Real.one_le_sqrt.2 hf1
        linarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have he : Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (τ : ℝ))) ≤
        Real.exp (-(4 * Real.pi ^ 2 * τ / d * lone k)) := by
      refine Real.exp_le_exp.2 ?_
      have hτ0 : 0 ≤ 4 * Real.pi ^ 2 * (τ : ℝ) := by positivity
      have : 4 * Real.pi ^ 2 * τ / d * lone k = 4 * Real.pi ^ 2 * τ * (lone k / d) := by ring
      rw [this]
      nlinarith
    calc a * (2 * Real.pi * Real.sqrt (freqSq k)) ^ (s - d) *
          Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (τ : ℝ)))
        ≤ a * 1 * Real.exp (-(4 * Real.pi ^ 2 * τ / d * lone k)) := by gcongr
      _ = a * Real.exp (-(4 * Real.pi ^ 2 * τ / d * lone k)) := by ring

end KernelHeat

/-! ### The smooth remainder `K_R` and `K_{R,ε}` -/

section Long

variable {s a : ℝ} (ha : 0 < a) (hsd : s < d) (p : ℕ) {R : ℝ} (hR : 0 < R) (hd : 1 ≤ d)

include hsd in
theorem fcoef_longKernel (k : Fin d → ℤ) :
    fcoef (longKernel d s a p R) k = if k = 0 then 0 else longCoeff d s a p R k := by
  unfold fcoef
  rw [longKernel_fourierCoeff s a hsd p R k]
  split_ifs
  · simp
  · exact Complex.ofReal_re _

include ha hsd in
theorem longKernel_fourierNonneg (k : Fin d → ℤ) (_hk : k ≠ 0) :
    0 ≤ UnitAddTorus.mFourierCoeff (fun x => (longKernel d s a p R x : ℂ)) k := by
  rw [longKernel_fourierCoeff s a hsd p R k]
  split_ifs
  · exact le_rfl
  · exact Complex.zero_le_real.2 (longCoeff_nonneg ha hsd p R k)

include ha hsd in
theorem fcoef_longKernel_nonneg (k : Fin d → ℤ) : 0 ≤ fcoef (longKernel d s a p R) k := by
  rw [fcoef_longKernel hsd p k]
  split_ifs
  · exact le_rfl
  · exact longCoeff_nonneg ha hsd p R k

include ha hsd hR hd in
theorem summable_longKernel :
    Summable fun k : Fin d → ℤ => (1 + Real.sqrt (freqSq k)) *
      Real.sqrt (fcoef (longKernel d s a p R) k) := by
  obtain ⟨C, hC0, hC⟩ := longI_le_exp hsd p hR hd
  have hdr : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine summable_of_exp_bound (b := R * (2 * Real.pi / d)) (C := kappa d s a * C)
    (by positivity) (mul_nonneg (kappa_nonneg ha hsd) hC0) fun k => ?_
  rw [fcoef_longKernel hsd p k]
  split_ifs with hk
  · exact mul_nonneg (mul_nonneg (kappa_nonneg ha hsd) hC0) (Real.exp_pos _).le
  · rw [longCoeff_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC k hk) (kappa_nonneg ha hsd)

include hsd hR hd in
theorem continuous_longKernel : Continuous (longKernel d s a p R) := by
  have he : longKernel d s a p R = fun x => ∑' k : Fin d → ℤ,
      kappa d s a * longC d s p R k * (UnitAddTorus.mFourier k x).re :=
    funext fun x => (hasSum_longKernel a hsd p hR hd x).tsum_eq.symm
  rw [he]
  have hsum := (summable_lone_pow_mul hsd p hR hd 0).mul_left |kappa d s a|
  refine continuous_tsum (u := fun k => |kappa d s a| * (lone k ^ 0 * longC d s p R k))
    (fun k => continuous_const.mul (Complex.continuous_re.comp (UnitAddTorus.mFourier k).continuous))
    hsum fun k x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, pow_zero, one_mul, abs_of_nonneg (longC_nonneg p R k)]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (longC_nonneg p R k))
    (abs_re_mFourier_le k x)

theorem longKernel_neg (x : Torus d) : longKernel d s a p R (-x) = longKernel d s a p R x := by
  unfold longKernel
  congr 2
  funext t
  rw [show heatKernel d t (-x) = hk d t (-x) from rfl, hk_neg]
  rfl

include hsd in
/-- `K_{R,ε}`: Fourier coefficients, positivity, comparison with `K_R`. -/
theorem fcoef_longHeat {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (k : Fin d → ℤ) :
    fcoef (heatSmooth (longKernel d s a p R) ε) k =
      Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (ε : ℝ))) * fcoef (longKernel d s a p R) k := by
  unfold fcoef
  rw [mFourierCoeff_heatSmooth (integrable_longKernel a hsd p R) hε k, Complex.re_ofReal_mul]

include ha hsd in
theorem longHeat_fourierNonneg {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (k : Fin d → ℤ) (hk : k ≠ 0) :
    0 ≤ UnitAddTorus.mFourierCoeff
      (fun x => (heatSmooth (longKernel d s a p R) ε x : ℂ)) k := by
  rw [mFourierCoeff_heatSmooth (integrable_longKernel a hsd p R) hε k]
  exact mul_nonneg (Complex.zero_le_real.2 (Real.exp_pos _).le)
    (longKernel_fourierNonneg ha hsd p k hk)

include ha hsd in
theorem fcoef_longHeat_bounds {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (k : Fin d → ℤ) :
    0 ≤ fcoef (heatSmooth (longKernel d s a p R) ε) k ∧
      fcoef (heatSmooth (longKernel d s a p R) ε) k ≤ fcoef (longKernel d s a p R) k := by
  rw [fcoef_longHeat hsd p hε k]
  have h0 := fcoef_longKernel_nonneg ha hsd p (R := R) k
  have h1 : Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (ε : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by
      have := freqSq_nonneg k
      have : 0 ≤ 4 * Real.pi ^ 2 * freqSq k * (ε : ℝ) := by positivity
      linarith)
  exact ⟨mul_nonneg (Real.exp_pos _).le h0, mul_le_of_le_one_left h0 h1⟩

theorem longHeat_neg (ε : ℝ≥0) (x : Torus d) :
    heatSmooth (longKernel d s a p R) ε (-x) = heatSmooth (longKernel d s a p R) ε x :=
  ReplGap.heatSmooth_even (longKernel_neg p) ε x

end Long

end UniformLSI.Lib.Completion

end
