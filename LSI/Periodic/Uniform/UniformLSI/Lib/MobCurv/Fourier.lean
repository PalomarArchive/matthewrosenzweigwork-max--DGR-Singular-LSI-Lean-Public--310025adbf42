module

public import Mathlib
public import UniformLSI.Lib.MobCurv.Defs
public import UniformLSI.Lib.Mobile.IntC2
public import UniformLSI.Lib.Mobile.Poisson
public import UniformLSI.Lib.Mobile.ChartCmp
public import UniformLSI.Lib.Mobile.SmallGauss
public import UniformLSI.Frozen.HeatKernelSummable

/-!
# Fourier series of the heat-smoothed Coulomb kernel

For `ε > 0` the kernel `g_ε = gKernel ε` is the absolutely convergent cosine series
`a ∑_{k ≠ 0} e^{-4π²|k|²ε}/(4π²|k|²) cos(2π k·x)`.  This gives `C²` regularity, evenness and the
pointwise Laplacian identity `Δ g_ε = -a (p_ε - 1)` on the cover.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

/-- The phase `2π ⟨k, z⟩` of the `k`-th Fourier mode on the cover. -/
def phase {d : ℕ} (k : Fin d → ℤ) (z : Eucl d) : ℝ := 2 * Real.pi * ⟪nE k, z⟫

theorem mFourier_liftE_re {d : ℕ} (k : Fin d → ℤ) (z : Eucl d) :
    (UnitAddTorus.mFourier k (liftE d z)).re = Real.cos (phase k z) := by
  have h : UnitAddTorus.mFourier k (liftE d z) = Complex.exp ((phase k z : ℝ) * Complex.I) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, liftE, liftTorus, fourier_coe_apply]
    rw [← Complex.exp_sum]
    congr 1
    simp [phase, PiLp.inner_apply, nE, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, Complex.exp_ofReal_mul_I_re]

theorem summable_heat (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Summable fun k : Fin d → ℤ => Real.exp (-(4 * Real.pi ^ 2 * freqSq k * τ)) := by
  have h := heatKernel_summable d ⟨τ, hτ⟩ 0
  refine h.congr fun k => ?_
  have : UnitAddTorus.mFourier k (0 : Torus d) = 1 := by
    simp [UnitAddTorus.mFourier]
  simp [this]

theorem hk_liftE_cos {d : ℕ} (τ : ℝ) (z : Eucl d) :
    hk d τ (liftE d z) =
      ∑' k : Fin d → ℤ, Real.exp (-(4 * Real.pi ^ 2 * freqSq k * τ)) * Real.cos (phase k z) := by
  unfold hk
  refine tsum_congr fun k => ?_
  rw [mFourier_liftE_re]

theorem one_le_freqSq {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ freqSq k := by
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  unfold freqSq
  have h1 : (1 : ℝ) ≤ ((k j : ℤ) : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ (k j) ^ 2 := by
      have := sq_pos_of_ne_zero hj
      omega
    exact_mod_cast this
  calc (1 : ℝ) ≤ ((k j : ℤ) : ℝ) ^ 2 := h1
    _ ≤ ∑ i, ((k i : ℤ) : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun i => ((k i : ℤ) : ℝ) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)

/-- the coefficient of the `k`-th cosine mode of `g_ε` -/
def Aco (d : ℕ) (a ε : ℝ) (k : Fin d → ℤ) : ℝ :=
  if k = 0 then 0 else a / (4 * Real.pi ^ 2 * freqSq k) * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * ε))

def gterm (d : ℕ) (a ε : ℝ) (k : Fin d → ℤ) (z : Eucl d) : ℝ := Aco d a ε k * Real.cos (phase k z)

theorem Aco_nonneg {d : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ) (k : Fin d → ℤ) : 0 ≤ Aco d a ε k := by
  unfold Aco
  split_ifs with h
  · exact le_rfl
  · have := one_le_freqSq h
    positivity

theorem Aco_mul_freq {d : ℕ} {a : ℝ} (ε : ℝ) {k : Fin d → ℤ} (h : k ≠ 0) :
    Aco d a ε k * (4 * Real.pi ^ 2 * freqSq k) = a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * ε)) := by
  unfold Aco
  simp only [h, ite_false]
  have h1 := one_le_freqSq h
  have : 0 < 4 * Real.pi ^ 2 * freqSq k := by positivity
  field_simp

theorem Aco_le {d : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ) (k : Fin d → ℤ) :
    Aco d a ε k ≤ a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * ε)) := by
  by_cases h : k = 0
  · subst h
    simp [Aco]
    positivity
  · have h1 := one_le_freqSq h
    have e := Aco_mul_freq (a := a) ε h
    have h4 : 1 ≤ 4 * Real.pi ^ 2 * freqSq k := by nlinarith [Real.pi_gt_three]
    have h0 := Aco_nonneg ha ε k
    nlinarith

/-- integrand of the time integral, mode `k` -/
def Fi (d : ℕ) (k : Fin d → ℤ) (z : Eucl d) (τ : ℝ) : ℝ :=
  if k = 0 then 0 else Real.exp (-(4 * Real.pi ^ 2 * freqSq k * τ)) * Real.cos (phase k z)

theorem hk_sub_one {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (z : Eucl d) :
    hk d τ (liftE d z) - 1 = ∑' k, Fi d k z τ := by
  have hs : Summable fun k : Fin d → ℤ => Real.exp (-(4 * Real.pi ^ 2 * freqSq k * τ)) * Real.cos (phase k z) :=
    Summable.of_norm_bounded (summable_heat d hτ) fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  rw [hk_liftE_cos, hs.tsum_eq_add_tsum_ite 0]
  have h0 : Real.exp (-(4 * Real.pi ^ 2 * freqSq (0 : Fin d → ℤ) * τ)) * Real.cos (phase (0 : Fin d → ℤ) z) = 1 := by
    simp [freqSq, phase, nE_zero]
  rw [h0]
  simp only [add_sub_cancel_left]
  refine tsum_congr fun k => ?_
  by_cases hk : k = 0
  · simp [hk, Fi]
  · simp [hk, Fi]

theorem integrableOn_Fi {d : ℕ} (k : Fin d → ℤ) (z : Eucl d) (e : ℝ) :
    IntegrableOn (fun τ => Fi d k z τ) (Ioi e) := by
  by_cases hk : k = 0
  · simp [Fi, hk]
  · have h1 := one_le_freqSq hk
    have hc : -(4 * Real.pi ^ 2 * freqSq k) < 0 := by
      have : 0 < 4 * Real.pi ^ 2 * freqSq k := by positivity
      linarith
    have := (integrableOn_exp_mul_Ioi hc e).mul_const (Real.cos (phase k z))
    refine Integrable.congr this (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ => ?_)
    simp [Fi, hk, mul_comm]

theorem integral_Fi {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) (z : Eucl d) {e : ℝ} :
    ∫ τ in Ioi e, Fi d k z τ =
      Real.cos (phase k z) * (Real.exp (-(4 * Real.pi ^ 2 * freqSq k * e)) / (4 * Real.pi ^ 2 * freqSq k)) := by
  have h1 := one_le_freqSq hk
  have hc : -(4 * Real.pi ^ 2 * freqSq k) < 0 := by
    have : 0 < 4 * Real.pi ^ 2 * freqSq k := by positivity
    linarith
  have hp : 0 < 4 * Real.pi ^ 2 * freqSq k := by positivity
  have : ∀ τ, Fi d k z τ = Real.cos (phase k z) * Real.exp ((-(4 * Real.pi ^ 2 * freqSq k)) * τ) := by
    intro τ; simp [Fi, hk, mul_comm]
  simp_rw [this]
  rw [integral_const_mul, integral_exp_mul_Ioi hc]
  congr 1
  rw [neg_mul, div_neg, neg_div, neg_neg]

theorem gKernel_liftE_eq (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (z : Eucl d) :
    gKernel d hd a ha ε (liftE d z) = ∑' k : Fin d → ℤ, Aco d a ε k * Real.cos (phase k z) := by
  obtain ⟨_, hrep⟩ := gKernel_rep d hd a ha ε (x := liftE d z) (Or.inl (NNReal.coe_pos.mp hε).ne')
  rw [hrep]
  have h1 : ∫ τ in Ioi (ε : ℝ), (hk d τ (liftE d z) - 1) = ∫ τ in Ioi (ε : ℝ), ∑' k, Fi d k z τ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    exact hk_sub_one (lt_trans hε hτ) z
  rw [h1]
  have hF := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (ε : ℝ)))
    (F := fun k τ => Fi d k z τ) (fun k => integrableOn_Fi k z _) (by
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun τ => norm_nonneg _) (fun k => ?_)
        (summable_heat d hε)
      by_cases hk : k = 0
      · simp [Fi, hk]
        exact (Real.exp_pos _).le
      · have h1 := one_le_freqSq hk
        have hc : -(4 * Real.pi ^ 2 * freqSq k) < 0 := by
          have : 0 < 4 * Real.pi ^ 2 * freqSq k := by positivity
          linarith
        have hp : 1 ≤ 4 * Real.pi ^ 2 * freqSq k := by nlinarith [Real.pi_gt_three]
        have hint := (integrableOn_exp_mul_Ioi hc (ε : ℝ))
        calc ∫ τ in Ioi (ε : ℝ), ‖Fi d k z τ‖ ≤ ∫ τ in Ioi (ε : ℝ), Real.exp ((-(4 * Real.pi ^ 2 * freqSq k)) * τ) := by
              refine integral_mono (integrableOn_Fi k z _).norm hint fun τ => ?_
              simp only [Fi, hk, ite_false, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul]
              exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
          _ = Real.exp (-(4 * Real.pi ^ 2 * freqSq k * ε)) / (4 * Real.pi ^ 2 * freqSq k) := by
              rw [integral_exp_mul_Ioi hc, neg_mul, div_neg, neg_div, neg_neg]
          _ ≤ Real.exp (-(4 * Real.pi ^ 2 * freqSq k * ε)) := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith [Real.exp_pos (-(4 * Real.pi ^ 2 * freqSq k * (ε : ℝ)))])
  rw [← hF.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  by_cases hk : k = 0
  · simp [hk, Fi, Aco]
  · rw [integral_Fi hk z]
    simp only [Aco, hk, ite_false]
    ring

theorem hasFDerivAt_phase {d : ℕ} (k : Fin d → ℤ) (z : Eucl d) :
    HasFDerivAt (phase k) ((2 * Real.pi) • innerSL ℝ (nE k)) z := by
  have h := ((innerSL ℝ (nE k)).hasFDerivAt (x := z)).const_mul (2 * Real.pi)
  refine h.congr_fderiv (by ext v; simp) |>.congr_of_eventuallyEq ?_ 
  exact Filter.Eventually.of_forall fun x => by simp [phase]

def g1 (d : ℕ) (a ε : ℝ) (k : Fin d → ℤ) (z : Eucl d) : Eucl d →L[ℝ] ℝ :=
  (-(Aco d a ε k * (2 * Real.pi) * Real.sin (phase k z))) • innerSL ℝ (nE k)

def g2 (d : ℕ) (a ε : ℝ) (k : Fin d → ℤ) (z : Eucl d) : Eucl d →L[ℝ] Eucl d →L[ℝ] ℝ :=
  (innerSL ℝ (nE k)).smulRight
    ((-(Aco d a ε k * (2 * Real.pi) ^ 2 * Real.cos (phase k z))) • innerSL ℝ (nE k))

theorem hasFDerivAt_gterm (d : ℕ) (a ε : ℝ) (k : Fin d → ℤ) (z : Eucl d) :
    HasFDerivAt (gterm d a ε k) (g1 d a ε k z) z := by
  have h := ((hasFDerivAt_phase k z).cos).const_mul (Aco d a ε k)
  refine h.congr_fderiv ?_
  ext v
  simp [g1]
  ring

theorem hasFDerivAt_g1 (d : ℕ) (a ε : ℝ) (k : Fin d → ℤ) (z : Eucl d) :
    HasFDerivAt (g1 d a ε k) (g2 d a ε k z) z := by
  have h := ((((hasFDerivAt_phase k z).sin).const_mul (Aco d a ε k * (2 * Real.pi))).neg).smul_const
    (innerSL ℝ (nE k))
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  simp [g2]
  ring

theorem norm_nE_le {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : ‖nE k‖ ≤ freqSq k := by
  have h1 := one_le_norm_nE hk
  have h2 : ‖nE k‖ ^ 2 = freqSq k := norm_sq_nE k
  nlinarith

theorem norm_g1_le {d : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ) (k : Fin d → ℤ) (z : Eucl d) :
    ‖g1 d a ε k z‖ ≤ a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * ε)) := by
  by_cases hk : k = 0
  · subst hk
    simp only [g1, Aco, ite_true, zero_mul, neg_zero, zero_smul, norm_zero]
    positivity
  · have h0 := Aco_nonneg ha ε k
    have e := Aco_mul_freq (a := a) ε hk
    have hn := norm_nE_le hk
    calc ‖g1 d a ε k z‖ = |Aco d a ε k * (2 * Real.pi) * Real.sin (phase k z)| * ‖nE k‖ := by
          simp only [g1, norm_smul, Real.norm_eq_abs, abs_neg, innerSL_apply_norm]
      _ ≤ (Aco d a ε k * (2 * Real.pi) * 1) * freqSq k := by
          refine mul_le_mul ?_ hn (norm_nonneg _) (by positivity)
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ ≤ Aco d a ε k * (4 * Real.pi ^ 2 * freqSq k) := by
          have h1 := one_le_freqSq hk
          have h2 : 2 * Real.pi ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          have hf : 0 ≤ Aco d a ε k * freqSq k := mul_nonneg h0 (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left h2 hf]
      _ = _ := e

theorem norm_g2_le {d : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ) (k : Fin d → ℤ) (z : Eucl d) :
    ‖g2 d a ε k z‖ ≤ a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * ε)) := by
  have hnorm : ‖g2 d a ε k z‖ = ‖nE k‖ * (|Aco d a ε k * (2 * Real.pi) ^ 2 * Real.cos (phase k z)| *
      ‖nE k‖) := by
    simp only [g2, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_smul,
      Real.norm_eq_abs, abs_neg]
  rw [hnorm]
  by_cases hk : k = 0
  · subst hk
    simp [nE_zero]
    positivity
  · have h0 := Aco_nonneg ha ε k
    have e := Aco_mul_freq (a := a) ε hk
    have h2 : ‖nE k‖ ^ 2 = freqSq k := norm_sq_nE k
    calc ‖nE k‖ * (|Aco d a ε k * (2 * Real.pi) ^ 2 * Real.cos (phase k z)| * ‖nE k‖)
        ≤ ‖nE k‖ * ((Aco d a ε k * (2 * Real.pi) ^ 2 * 1) * ‖nE k‖) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            (norm_nonneg _)
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = Aco d a ε k * (4 * Real.pi ^ 2 * freqSq k) := by rw [← h2]; ring
      _ = _ := e

theorem summable_u (d : ℕ) {a ε : ℝ} (hε : 0 < ε) :
    Summable fun k : Fin d → ℤ => a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * ε)) :=
  (summable_heat d hε).mul_left a

/-- `g_ε` on the cover -/
def gt (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) (z : Eucl d) : ℝ :=
  gKernel d hd a ha ε (liftE d z)

theorem gt_hasFDerivAt2 (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) (hε : 0 < (ε : ℝ))
    (z : Eucl d) :
    HasFDerivAt (gt d hd a ha ε) (∑' k, g1 d a ε k z) z ∧
      HasFDerivAt (fun z => ∑' k, g1 d a ε k z) (∑' k, g2 d a ε k z) z := by
  have hs := summable_u d (a := a) hε
  have key := hasFDerivAt_tsum_c2 (U := univ) isOpen_univ isPreconnected_univ
    (fun k z => gterm d a ε k z) (g1 d a ε) (g2 d a ε)
    (fun k => a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * ε)))
    (fun k => a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * ε)))
    (fun k => a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * ε))) hs hs hs
    (fun k z _ => hasFDerivAt_gterm d a ε k z) (fun k z _ => hasFDerivAt_g1 d a ε k z)
    (fun k z _ => by
      rw [Real.norm_eq_abs, gterm, abs_mul]
      calc |Aco d a ε k| * |Real.cos (phase k z)| ≤ |Aco d a ε k| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ ≤ _ := by rw [mul_one, abs_of_nonneg (Aco_nonneg ha ε k)]; exact Aco_le ha ε k)
    (fun k z _ => norm_g1_le ha ε k z) (fun k z _ => norm_g2_le ha ε k z) (mem_univ 0) z (mem_univ z)
  have e : gt d hd a ha ε = fun z => ∑' k, gterm d a ε k z :=
    funext fun z => gKernel_liftE_eq d hd a ha ε hε z
  rw [e]
  exact key

theorem gt_fderiv (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) :
    fderiv ℝ (gt d hd a ha ε) = fun z => ∑' k, g1 d a ε k z :=
  funext fun z => (gt_hasFDerivAt2 d hd a ha ε hε z).1.fderiv

theorem gt_fderiv2 (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) (hε : 0 < (ε : ℝ))
    (z : Eucl d) : fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) z = ∑' k, g2 d a ε k z := by
  rw [gt_fderiv d hd a ha ε hε]
  exact (gt_hasFDerivAt2 d hd a ha ε hε z).2.fderiv

theorem gt_differentiable (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0)
    (hε : 0 < (ε : ℝ)) : Differentiable ℝ (gt d hd a ha ε) :=
  fun z => (gt_hasFDerivAt2 d hd a ha ε hε z).1.differentiableAt

theorem gt_differentiable2 (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0)
    (hε : 0 < (ε : ℝ)) : Differentiable ℝ (fderiv ℝ (gt d hd a ha ε)) := by
  rw [gt_fderiv d hd a ha ε hε]
  exact fun z => (gt_hasFDerivAt2 d hd a ha ε hε z).2.differentiableAt

theorem tsum_apply2 {d : ℕ} {ι : Type*} (f : ι → Eucl d →L[ℝ] Eucl d →L[ℝ] ℝ) (hs : Summable f)
    (u v : Eucl d) : (∑' k, f k) u v = ∑' k, f k u v := by
  have h1 := hs.hasSum
  have h2 := (ContinuousLinearMap.apply ℝ (Eucl d →L[ℝ] ℝ) u).hasSum h1
  have h3 := (ContinuousLinearMap.apply ℝ ℝ v).hasSum h2
  exact h3.tsum_eq.symm

theorem g2_apply {d : ℕ} (a ε : ℝ) (k : Fin d → ℤ) (z u v : Eucl d) :
    g2 d a ε k z u v = -(Aco d a ε k * (2 * Real.pi) ^ 2 * Real.cos (phase k z)) *
        (⟪nE k, u⟫ * ⟪nE k, v⟫) := by
  simp [g2]
  ring

theorem gt_hess_apply (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) (hε : 0 < (ε : ℝ))
    (z u v : Eucl d) :
    fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) z u v =
      ∑' k : Fin d → ℤ, -(Aco d a ε k * (2 * Real.pi) ^ 2 * Real.cos (phase k z)) *
        (⟪nE k, u⟫ * ⟪nE k, v⟫) := by
  have hs : Summable fun k => g2 d a ε k z :=
    Summable.of_norm_bounded (E := Eucl d →L[ℝ] Eucl d →L[ℝ] ℝ) (summable_u d (a := a) hε)
      fun k => norm_g2_le ha ε k z
  have e := congrArg (fun T : Eucl d →L[ℝ] Eucl d →L[ℝ] ℝ => T u v) (gt_fderiv2 d hd a ha ε hε z)
  refine e.trans ((tsum_apply2 (fun k => g2 d a ε k z) hs u v).trans ?_)
  exact tsum_congr fun k => g2_apply a ε k z u v

theorem abs_term_le {d : ℕ} {a : ℝ} (ha : 0 < a) (ε : ℝ) (k : Fin d → ℤ) (z u v : Eucl d) :
    |-(Aco d a ε k * (2 * Real.pi) ^ 2 * Real.cos (phase k z)) * (⟪nE k, u⟫ * ⟪nE k, v⟫)| ≤
      a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * ε)) * (‖u‖ * ‖v‖) := by
  by_cases hk : k = 0
  · subst hk
    simp [Aco, nE_zero]
    positivity
  · have h0 := Aco_nonneg ha ε k
    have e := Aco_mul_freq (a := a) ε hk
    have h2 : ‖nE k‖ ^ 2 = freqSq k := norm_sq_nE k
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Aco d a ε k),
      abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ 2)]
    have h3 : |⟪nE k, u⟫| ≤ ‖nE k‖ * ‖u‖ := abs_real_inner_le_norm _ _
    have h4 : |⟪nE k, v⟫| ≤ ‖nE k‖ * ‖v‖ := abs_real_inner_le_norm _ _
    have h5 : |⟪nE k, u⟫| * |⟪nE k, v⟫| ≤ (‖nE k‖ * ‖u‖) * (‖nE k‖ * ‖v‖) :=
      mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
    have hc := Real.abs_cos_le_one (phase k z)
    calc Aco d a ε k * (2 * Real.pi) ^ 2 * |Real.cos (phase k z)| * (|⟪nE k, u⟫| * |⟪nE k, v⟫|)
        ≤ Aco d a ε k * (2 * Real.pi) ^ 2 * 1 * ((‖nE k‖ * ‖u‖) * (‖nE k‖ * ‖v‖)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) h5
            (by positivity) (by positivity)
      _ = (Aco d a ε k * (4 * Real.pi ^ 2 * freqSq k)) * (‖u‖ * ‖v‖) := by
          rw [← h2]; ring
      _ = _ := by rw [e]

theorem continuous_gt_hess (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0)
    (hε : 0 < (ε : ℝ)) (u v : Eucl d) :
    Continuous fun z => fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) z u v := by
  have e : (fun z => fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) z u v) = fun z =>
      ∑' k : Fin d → ℤ, -(Aco d a ε k * (2 * Real.pi) ^ 2 * Real.cos (phase k z)) *
        (⟪nE k, u⟫ * ⟪nE k, v⟫) := funext fun z => gt_hess_apply d hd a ha ε hε z u v
  rw [e]
  refine continuous_tsum (u := fun k => a * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * ε)) *
    (‖u‖ * ‖v‖)) (fun k => ?_) ((summable_u d (a := a) hε).mul_right _)
    (fun k z => by rw [Real.norm_eq_abs]; exact abs_term_le ha ε k z u v)
  have : Continuous fun z : Eucl d => phase k z := by
    unfold phase; fun_prop
  fun_prop

theorem gt_lap (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (z : Eucl d) :
    ∑ p, fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) z (EuclideanSpace.single p 1)
        (EuclideanSpace.single p 1) = -a * (hk d (ε : ℝ) (liftE d z) - 1) := by
  simp_rw [gt_hess_apply d hd a ha ε hε z]
  have hsum : ∀ p ∈ (Finset.univ : Finset (Fin d)), Summable fun k : Fin d → ℤ =>
      -(Aco d a ε k * (2 * Real.pi) ^ 2 * Real.cos (phase k z)) *
        (⟪nE k, EuclideanSpace.single p (1 : ℝ)⟫ * ⟪nE k, EuclideanSpace.single p (1 : ℝ)⟫) :=
    fun p _ => Summable.of_norm_bounded ((summable_u d (a := a) hε).mul_right
      (‖(EuclideanSpace.single p (1 : ℝ) : Eucl d)‖ * ‖(EuclideanSpace.single p (1 : ℝ) : Eucl d)‖))
      fun k => by rw [Real.norm_eq_abs]; exact abs_term_le ha ε k z _ _
  rw [← Summable.tsum_finsetSum hsum, hk_sub_one hε z, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  by_cases hk : k = 0
  · subst hk
    simp [Aco, Fi, nE_zero]
  · have e := Aco_mul_freq (a := a) ε hk
    have hsq : ∑ i : Fin d, (⟪nE k, (EuclideanSpace.single i (1 : ℝ) : Eucl d)⟫ *
        ⟪nE k, (EuclideanSpace.single i (1 : ℝ) : Eucl d)⟫) = freqSq k := by
      unfold freqSq
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [nE, PiLp.inner_apply]
      ring
    simp only [Fi, hk, ite_false]
    rw [← Finset.mul_sum, hsq]
    have : -(Aco d a (ε : ℝ) k * (2 * Real.pi) ^ 2 * Real.cos (phase k z)) * freqSq k =
        -(Real.cos (phase k z) * (Aco d a ε k * (4 * Real.pi ^ 2 * freqSq k))) := by ring
    rw [this, e]
    ring

theorem phase_neg {d : ℕ} (k : Fin d → ℤ) (z : Eucl d) : phase k (-z) = -phase k z := by
  unfold phase
  rw [inner_neg_right]
  ring

theorem gt_neg (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) (hε : 0 < (ε : ℝ))
    (z : Eucl d) : gt d hd a ha ε (-z) = gt d hd a ha ε z := by
  unfold gt
  rw [gKernel_liftE_eq d hd a ha ε hε, gKernel_liftE_eq d hd a ha ε hε]
  refine tsum_congr fun k => ?_
  rw [phase_neg, Real.cos_neg]

theorem gt_hess_neg (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) (hε : 0 < (ε : ℝ))
    (z u v : Eucl d) :
    fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) (-z) u v = fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) z u v := by
  rw [gt_hess_apply d hd a ha ε hε, gt_hess_apply d hd a ha ε hε]
  refine tsum_congr fun k => ?_
  rw [phase_neg, Real.cos_neg]

theorem gt_periodic (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) {n : Eucl d}
    (hn : liftE d n = 0) (z : Eucl d) : gt d hd a ha ε (z + n) = gt d hd a ha ε z := by
  unfold gt
  rw [liftE_add, hn, add_zero]

theorem gt_hess_periodic (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (ε : ℝ≥0) {n : Eucl d}
    (hn : liftE d n = 0) (z : Eucl d) :
    fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) (z + n) = fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) z :=
  fderiv_periodic (fderiv_periodic (fun x => gt_periodic d hd a ha ε hn x)) z

end

end UniformLSI.Lib.MobCurv
