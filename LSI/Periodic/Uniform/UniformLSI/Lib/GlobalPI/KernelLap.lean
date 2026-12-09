module

public import Mathlib
public import UniformLSI.Lib.CondPI.Bridge
public import UniformLSI.Lib.Kernel.Characterization
public import UniformLSI.Lib.ReplGap.Defs
public import UniformLSI.Lib.UpperLap.Lift

/-!
# Kernel obligations for the global Poincaré inequality

For the frozen kernel `g = g_{d,s}` at heat time `0`:

* `kernel_neg`: `g_ε` is even;
* `fourierNonneg_kernel_add_const`: `g + c` has nonnegative Fourier coefficients for `c ≥ 0`;
* `kernel_lap_le`: `Δ(g + c) ≤ M` distributionally against nonnegative smooth tests, for
  `0 ≤ s ≤ d - 2`.

The Laplacian bound is first checked on nonnegative trigonometric polynomials through the Fourier
coefficients `ĝ(k) = a(2π|k|)^{s-d}`: for `s < d - 2` the pairing is `-∫ g_{d,s+2} φ`, bounded by
the lower bound of `g_{d,s+2}`; for `s = d - 2` it is `-a(φ(0) - ∫ φ) ≤ a ∫ φ`. It then passes to
smooth tests through the Fejér means of the kernel (`covLap_le_of_distLapTrig`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ComplexOrder ContDiff

namespace UniformLSI.Lib.GlobalPI

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.Kernel
  UniformLSI.Lib.ReplGap UniformLSI.Lib.UpperLap

/-! ### Symmetry and Fourier positivity -/

theorem kernel_neg (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (ε : ℝ≥0) (x : Torus d) :
    kernel d s a hd hs hsd ha ε (-x) = kernel d s a hd hs hsd ha ε x := by
  unfold kernel
  simp only [neg_eq_zero, heatKernel_eq_hk, hk_neg_apply]

section Fourier

variable {d : ℕ}

theorem fc_eq_mFourierCoeff (U : Torus d → ℝ) (k : Fin d → ℤ) :
    fc U k = UnitAddTorus.mFourierCoeff (fun x => (U x : ℂ)) (-k) := by
  rw [Port.mFourierCoeff_eq_integral_torusHaar, neg_neg]
  unfold fc
  simp only [smul_eq_mul]

theorem fc_one (k : Fin d → ℤ) : fc (fun _ : Torus d => (1 : ℝ)) k = if k = 0 then 1 else 0 := by
  unfold fc
  simp only [Complex.ofReal_one, mul_one]
  exact Port.integral_mFourier k

/-- Pairing of an integrable function with a trigonometric polynomial. -/
theorem integral_mul_rep {U : Torus d → ℝ} (hUi : Integrable U (torusHaar d))
    {ι : Type*} [Fintype ι] {κ : ι → Fin d → ℤ} {c : ι → ℂ} {φ : Torus d → ℝ}
    (hφ : ∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) :
    ∫ z, U z * φ z ∂torusHaar d = (∑ i, c i * fc U (κ i)).re := by
  have hpt : ∀ z, U z * φ z =
      RCLike.re (∑ i, c i * (UnitAddTorus.mFourier (κ i) z * (U z : ℂ))) := by
    intro z
    have h1 : (U z * φ z : ℝ) = ((U z : ℂ) * (φ z : ℂ)).re := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h1, hφ, Finset.mul_sum]
    show Complex.re _ = Complex.re _
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hpt]
  have hint : ∀ i, Integrable (fun z => c i * (UnitAddTorus.mFourier (κ i) z * (U z : ℂ)))
      (torusHaar d) := fun i => (integrable_mFourier_mul_ofReal hUi (κ i)).const_mul _
  rw [integral_re (integrable_finsetSum _ fun i _ => hint i),
    integral_finsetSum _ fun i _ => hint i]
  show Complex.re _ = Complex.re _
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  rfl

end Fourier

theorem fc_kernel (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (k : Fin d → ℤ) :
    fc (kernel d s a hd hs hsd ha 0) k =
      if k = 0 then 0 else ((a * (2 * Real.pi * Real.sqrt (freqSq k)) ^ (s - d) : ℝ) : ℂ) := by
  rw [fc_eq_mFourierCoeff, kernel_fourierCoeff, freqSq_neg]
  simp only [neg_eq_zero, NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]

theorem fourierNonneg_kernel_add_const (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s)
    (hsd : s < d) (ha : 0 < a) {c : ℝ} (hc : 0 ≤ c) :
    FourierNonneg (fun z => kernel d s a hd hs hsd ha 0 z + c) := by
  intro k
  show 0 ≤ UnitAddTorus.mFourierCoeff (fun x => ((kernel d s a hd hs hsd ha 0 x + c : ℝ) : ℂ)) k
  have hgi := integrable_kernel d s a hd hs hsd ha 0
  have h1 : Integrable (fun x => UnitAddTorus.mFourier (-k) x •
      ((kernel d s a hd hs hsd ha 0 x : ℝ) : ℂ)) (torusHaar d) := by
    simpa only [smul_eq_mul] using integrable_mFourier_mul_ofReal hgi (-k)
  have h2 : Integrable (fun x => UnitAddTorus.mFourier (-k) x • ((c : ℝ) : ℂ)) (torusHaar d) := by
    simpa only [smul_eq_mul] using
      integrable_mFourier_mul_ofReal (integrable_const c : Integrable (fun _ : Torus d => c)
        (torusHaar d)) (-k)
  have e : UnitAddTorus.mFourierCoeff (fun x => ((kernel d s a hd hs hsd ha 0 x + c : ℝ) : ℂ)) k =
      UnitAddTorus.mFourierCoeff (fun x => (kernel d s a hd hs hsd ha 0 x : ℂ)) k +
        (c : ℂ) * (if -k = 0 then 1 else 0) := by
    rw [Port.mFourierCoeff_eq_integral_torusHaar, Port.mFourierCoeff_eq_integral_torusHaar,
      ← Port.integral_mFourier (-k)]
    simp_rw [Complex.ofReal_add, smul_add]
    rw [integral_add h1 h2, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    ring
  rw [e, kernel_fourierCoeff]
  by_cases hk : k = 0
  · simp only [hk, neg_zero, ↓reduceIte, mul_one, zero_add]
    exact Complex.zero_le_real.2 hc
  · have hk' : -k ≠ 0 := neg_ne_zero.2 hk
    simp only [hk, hk', ↓reduceIte, mul_zero, add_zero]
    refine Complex.zero_le_real.2 (mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg ?_ _))
      (Real.exp_pos _).le)
    positivity

/-! ### The Laplacian bound against trigonometric tests -/

theorem distLapTrig_kernel (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s)
    (hsd : s ≤ (d : ℝ) - 2) (ha : 0 < a) :
    ∃ M : ℝ, DistLapTrig (kernel d s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha 0) M := by
  have hsd' : s < d := hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)
  have hgi := integrable_kernel d s a hd hs hsd' ha 0
  rcases hsd.lt_or_eq with hlt | heq
  · -- `s + 2 < d`: the pairing is `-∫ g_{d,s+2} φ`
    have hs2 : 0 ≤ s + 2 := by linarith
    have hsd2 : s + 2 < d := by linarith
    obtain ⟨c, hc0, hc⟩ := exists_kernel_lower d (s + 2) a hd hs2 hsd2 ha
    refine ⟨c, fun ι _ κ cc φ hφ hφ0 => ?_⟩
    have hterm : ∀ i, cc i * ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ) *
        fc (kernel d s a hd hs hsd' ha 0) (κ i) =
          -(cc i * fc (kernel d (s + 2) a hd hs2 hsd2 ha 0) (κ i)) := by
      intro i
      rw [fc_kernel, fc_kernel]
      by_cases hk : κ i = 0
      · simp only [hk, ↓reduceIte, mul_zero, neg_zero]
      · simp only [hk, ↓reduceIte]
        have hf : 1 ≤ freqSq (κ i) := one_le_freqSq hk
        have hr : 0 < 2 * Real.pi * Real.sqrt (freqSq (κ i)) := by positivity
        have e : (2 * Real.pi * Real.sqrt (freqSq (κ i))) ^ (s + 2 - (d : ℝ)) =
            (2 * Real.pi * Real.sqrt (freqSq (κ i))) ^ (s - (d : ℝ)) *
              (4 * Real.pi ^ 2 * freqSq (κ i)) := by
          rw [show s + 2 - (d : ℝ) = (s - d) + 2 by ring, Real.rpow_add hr, Real.rpow_two,
            mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
          ring
        rw [e]
        simp only [Complex.ofReal_mul, Complex.ofReal_neg]
        ring
    rw [integral_mul_trigLap hgi κ cc, Finset.sum_congr rfl fun i _ => hterm i,
      Finset.sum_neg_distrib, Complex.neg_re,
      ← integral_mul_rep (integrable_kernel d (s + 2) a hd hs2 hsd2 ha 0) hφ]
    obtain ⟨C, _, hC⟩ := exists_bound_of_rep hφ
    have hφc := continuous_of_rep hφ
    have hφi : Integrable φ (torusHaar d) :=
      Integrable.of_bound hφc.aestronglyMeasurable C
        (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hC z))
    have hi2 : Integrable (fun z => kernel d (s + 2) a hd hs2 hsd2 ha 0 z * φ z) (torusHaar d) :=
      (integrable_kernel d (s + 2) a hd hs2 hsd2 ha 0).mul_bdd hφc.aestronglyMeasurable
        (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hC z))
    have h1 : ∫ z, -c * φ z ∂torusHaar d ≤
        ∫ z, kernel d (s + 2) a hd hs2 hsd2 ha 0 z * φ z ∂torusHaar d :=
      integral_mono (hφi.const_mul _) hi2 fun z => mul_le_mul_of_nonneg_right (hc 0 z) (hφ0 z)
    rw [integral_const_mul] at h1
    linarith
  · -- `s = d - 2`: the pairing is `-a (φ(0) - ∫ φ)`
    refine ⟨a, fun ι _ κ cc φ hφ hφ0 => ?_⟩
    have hterm : ∀ i, cc i * ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ) *
        fc (kernel d s a hd hs hsd' ha 0) (κ i) =
          (a : ℂ) * (cc i * fc (fun _ => (1 : ℝ)) (κ i)) - (a : ℂ) * cc i := by
      intro i
      rw [fc_kernel, fc_one]
      by_cases hk : κ i = 0
      · simp only [hk, ↓reduceIte, mul_zero, mul_one, sub_self]
      · simp only [hk, ↓reduceIte, mul_zero, zero_sub]
        have hf : 1 ≤ freqSq (κ i) := one_le_freqSq hk
        have hr : 0 < 2 * Real.pi * Real.sqrt (freqSq (κ i)) := by positivity
        have e : (2 * Real.pi * Real.sqrt (freqSq (κ i))) ^ (s - (d : ℝ)) *
            (4 * Real.pi ^ 2 * freqSq (κ i)) = 1 := by
          rw [show s - (d : ℝ) = -2 by linarith, Real.rpow_neg hr.le, Real.rpow_two, mul_pow,
            mul_pow, Real.sq_sqrt (by linarith)]
          have : 0 < freqSq (κ i) := by linarith
          field_simp
          norm_num
        have e2 : (-(4 * Real.pi ^ 2 * freqSq (κ i))) *
            (a * (2 * Real.pi * Real.sqrt (freqSq (κ i))) ^ (s - (d : ℝ))) = -a := by
          linear_combination (-a) * e
        calc cc i * ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ) *
              ((a * (2 * Real.pi * Real.sqrt (freqSq (κ i))) ^ (s - (d : ℝ)) : ℝ) : ℂ)
            = cc i * (((-(4 * Real.pi ^ 2 * freqSq (κ i))) *
              (a * (2 * Real.pi * Real.sqrt (freqSq (κ i))) ^ (s - (d : ℝ))) : ℝ) : ℂ) := by
              simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring
          _ = -((a : ℂ) * cc i) := by rw [e2, Complex.ofReal_neg]; ring
    rw [integral_mul_trigLap hgi κ cc, Finset.sum_congr rfl fun i _ => hterm i,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      ← integral_mul_rep (integrable_const (1 : ℝ)) hφ]
    have h0 : (∑ i, cc i).re = φ 0 := by
      have h := hφ 0
      simp only [mFourier_apply_zero, mul_one] at h
      rw [← h, Complex.ofReal_re]
    rw [h0]
    simp only [one_mul]
    linarith [mul_nonneg ha.le (hφ0 0)]

/-! ### From trigonometric to smooth tests -/

section Smooth

variable {d : ℕ}

theorem integrable_comp_zero {F : Torus d → ℝ} (hF : Integrable F (torusHaar d)) :
    Integrable (fun X : Config d 1 => F (X 0)) (configHaar d 1) := by
  have hmp := measurePreserving_funUnique (torusHaar d) (Fin 1)
  show Integrable (fun X => F (X 0)) (Measure.pi fun _ : Fin 1 => torusHaar d)
  exact (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF

theorem integral_covLap_eq_zero {φ : Config d 1 → ℝ} (hφ : IsSmoothTest φ) :
    ∫ X, covLap φ X ∂configHaar d 1 = 0 := by
  have h1 : IsSmoothTest (fun _ : Config d 1 => (1 : ℝ)) := by
    show ContDiff ℝ ∞ (fun _ : Cover d 1 => (1 : ℝ))
    exact contDiff_const
  have e := integral_mul_covLap h1 hφ
  simp only [one_mul] at e
  rw [e]
  have : ((fun _ : Config d 1 => (1 : ℝ)) ∘ coverProj) = fun _ => 1 := rfl
  simp [this]

/-- A trigonometric Laplacian bound gives the distributional bound against smooth tests. -/
theorem covLap_le_of_distLapTrig {G : Torus d → ℝ} (hGm : Measurable G)
    (hGi : Integrable G (torusHaar d)) {M : ℝ} (hG : DistLapTrig G M) (φ : Config d 1 → ℝ)
    (hφ : IsSmoothTest φ) (hφ0 : ∀ X, 0 ≤ φ X) :
    ∫ X, G (X 0) * covLap φ X ∂configHaar d 1 ≤ M * ∫ X, φ X ∂configHaar d 1 := by
  obtain ⟨h, hhc, hh⟩ := liftCont_covLap hφ
  obtain ⟨C, hC⟩ := Poincare.exists_bound_comp_coverRep h hhc
  have hLb : ∀ X, |covLap φ X| ≤ C := fun X => by
    rw [hh X, ← Real.norm_eq_abs]; exact hC X
  have hLm : Measurable (covLap φ) := by
    have : covLap φ = h ∘ coverRep := funext hh
    rw [this]
    exact hhc.measurable.comp Calculus.measurable_coverRep
  -- each Fejér mean satisfies the bound, by symmetry of the periodic Dirichlet form
  have hstep : ∀ n, ∫ X, moll n G (X 0) * covLap φ X ∂configHaar d 1 ≤
      M * ∫ X, φ X ∂configHaar d 1 := by
    intro n
    have hs := isSmoothTest_moll hGi n
    have e1 := integral_mul_covLap hs hφ
    have e2 := integral_mul_covLap hφ hs
    beta_reduce at e1 e2
    have e : ∫ X, moll n G (X 0) * covLap φ X ∂configHaar d 1 =
        ∫ X, φ X * covLap (fun X : Config d 1 => moll n G (X 0)) X ∂configHaar d 1 := by
      rw [e1, e2]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun X => ?_)
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [e, ← integral_const_mul]
    refine integral_mono ((liftCont_of_isSmoothTest hφ).mul (liftCont_covLap hs)).integrable
      ((liftCont_of_isSmoothTest hφ).integrable.const_mul M) fun X => ?_
    have := covLap_moll_le hGi hG n X
    nlinarith [hφ0 X]
  -- the Fejér means converge in `L¹`
  have hint : ∀ F : Torus d → ℝ, Integrable F (torusHaar d) →
      Integrable (fun X : Config d 1 => F (X 0) * covLap φ X) (configHaar d 1) := fun F hF =>
    (integrable_comp_zero hF).mul_bdd hLm.aestronglyMeasurable
      (Eventually.of_forall fun X => (Real.norm_eq_abs _).trans_le (hLb X))
  have hmi : ∀ n, Integrable (moll n G) (torusHaar d) := integrable_moll hGm hGi
  have h0 : Tendsto (fun n => C * ∫ x, |moll n G x - G x| ∂torusHaar d) atTop (𝓝 0) := by
    simpa using (tendsto_integral_abs_moll_sub hGm hGi).const_mul C
  have hlim : Tendsto (fun n => ∫ X, moll n G (X 0) * covLap φ X ∂configHaar d 1) atTop
      (𝓝 (∫ X, G (X 0) * covLap φ X ∂configHaar d 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    rw [← integral_sub (hint _ (hmi n)) (hint _ hGi)]
    have hb : Integrable (fun X : Config d 1 => |moll n G (X 0) - G (X 0)| * C) (configHaar d 1) :=
      (integrable_comp_zero (F := fun z => |moll n G z - G z|) ((hmi n).sub hGi).abs).mul_const C
    calc ‖∫ X, (moll n G (X 0) * covLap φ X - G (X 0) * covLap φ X) ∂configHaar d 1‖
        ≤ ∫ X, |moll n G (X 0) - G (X 0)| * C ∂configHaar d 1 := by
          refine norm_integral_le_of_norm_le hb (Eventually.of_forall fun X => ?_)
          rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hLb X) (abs_nonneg _)
      _ = C * ∫ x, |moll n G x - G x| ∂torusHaar d := by
          rw [integral_mul_const, mul_comm, integral_config_one (fun z => |moll n G z - G z|)]
  exact le_of_tendsto' hlim hstep

end Smooth

/-- `Δ(g + c) ≤ M` distributionally for `0 ≤ s ≤ d - 2`. -/
theorem kernel_lap_le (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2)
    (ha : 0 < a) (c : ℝ) :
    ∃ M : ℝ, ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
      ∫ X, (kernel d s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha 0 (X 0) + c) *
          covLap φ X ∂configHaar d 1 ≤ M * ∫ X, φ X ∂configHaar d 1 := by
  have hsd' : s < d := hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)
  obtain ⟨M, hM⟩ := distLapTrig_kernel d s a hd hs hsd ha
  refine ⟨M, fun φ hφ hφ0 => ?_⟩
  have hgm := measurable_kernel d s a hd hs hsd' ha 0
  have hgi := integrable_kernel d s a hd hs hsd' ha 0
  have h1 := covLap_le_of_distLapTrig hgm hgi hM φ hφ hφ0
  obtain ⟨h, hhc, hh⟩ := liftCont_covLap hφ
  have hLi : Integrable (covLap φ) (configHaar d 1) := (liftCont_covLap hφ).integrable
  obtain ⟨C, hC⟩ := Poincare.exists_bound_comp_coverRep h hhc
  have hi1 : Integrable (fun X : Config d 1 => kernel d s a hd hs hsd' ha 0 (X 0) * covLap φ X)
      (configHaar d 1) :=
    (integrable_comp_zero hgi).mul_bdd hLi.aestronglyMeasurable
      (Eventually.of_forall fun X => by rw [hh X]; exact hC X)
  simp_rw [add_mul]
  rw [integral_add hi1 (hLi.const_mul c), integral_const_mul, integral_covLap_eq_zero hφ,
    mul_zero, add_zero]
  exact h1

end UniformLSI.Lib.GlobalPI
