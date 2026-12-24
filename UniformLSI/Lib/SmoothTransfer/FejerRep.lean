module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.FejerK

/-!
# Fourier representation of `K_n` and the smeared reference

`K_n = Σ_{m ∈ box} w_n(m) K̂(m) e_m`, hence
`K_n(x - x') = w_n(0) K̂(0) + Σ_{m ∈ M_n} λ_m cas_m(x) cas_m(x')`; and `K_n * r = K * r'` with
`r' = ρ m`, `ρ(u) = ∫ F_n(u - y) r(dy)`, a probability measure.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal ComplexOrder

namespace UniformLSI.Lib.SmoothTransfer

open UniformLSI UniformLSI.Lib.CondPI

variable {d : ℕ} {K : Torus d → ℝ}

/-! ### Fourier representation -/

theorem integral_mFourier_mul_sub
    (hKF : ∀ k, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k)
    (m : Fin d → ℤ) (z : Torus d) :
    ∫ u, UnitAddTorus.mFourier m u * (K (z - u) : ℂ) ∂torusHaar d =
      UnitAddTorus.mFourier m z * (fcoef K m : ℂ) := by
  have : (torusHaar d).IsAddHaarMeasure := by unfold torusHaar; infer_instance
  have : (torusHaar d).Regular := inferInstance
  have : (torusHaar d).IsNegInvariant := inferInstance
  have h := integral_sub_left_eq_self
    (fun u => UnitAddTorus.mFourier m u * (K (z - u) : ℂ)) (torusHaar d) z
  simp only [sub_sub_cancel] at h
  rw [← h]
  simp_rw [mFourier_sub_apply, mul_assoc]
  rw [integral_const_mul, ← mFourierCoeff_eq_fcoef hKF m]
  rfl

theorem kfej_ofReal_eq (hKc : Continuous K)
    (hKF : ∀ k, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k)
    (n : ℕ) (z : Torus d) :
    (kfej n K z : ℂ) = ∑ m ∈ mbox n, ((fw n m * fcoef K m : ℝ) : ℂ) *
      UnitAddTorus.mFourier m z := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_continuous hKc
  have hint : ∀ m : Fin d → ℤ, Integrable (fun u => UnitAddTorus.mFourier m u *
      (K (z - u) : ℂ)) (torusHaar d) := fun m => by
    refine Integrable.of_bound (((UnitAddTorus.mFourier m).continuous).mul
      (Complex.continuous_ofReal.comp (hKc.comp (continuous_const.sub continuous_id)))
      ).aestronglyMeasurable M (Eventually.of_forall fun u => ?_)
    rw [norm_mul, Port.norm_mFourier_apply, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hM _
  unfold kfej
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul, fejer_eq_sum, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun x _ => (hint (fdiff x)).const_mul _]
  simp_rw [integral_const_mul, integral_mFourier_mul_sub hKF]
  rw [← Finset.sum_fiberwise_of_maps_to' (fun x hx => fdiff_mem_mbox hx)
    (fun m => (((1 / (n + 1 : ℝ)) ^ d : ℝ) : ℂ) *
      (UnitAddTorus.mFourier m z * (fcoef K m : ℂ)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold fw
  push_cast
  ring

theorem kfej_eq_sum (hKc : Continuous K)
    (hKF : ∀ k, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k)
    (n : ℕ) (z : Torus d) :
    kfej n K z = ∑ m ∈ mbox n, fw n m * fcoef K m * (UnitAddTorus.mFourier m z).re := by
  have h := congrArg Complex.re (kfej_ofReal_eq hKc hKF n z)
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul] using h

theorem cas_zero (x : Torus d) : cas 0 x = 1 := by
  simp [cas, UnitAddTorus.mFourier_zero]

theorem re_mFourier_sub (m : Fin d → ℤ) (x x' : Torus d) :
    (UnitAddTorus.mFourier m (x - x')).re =
      cas m x * cas m x' - (UnitAddTorus.mFourier m (x + x')).im := by
  rw [mFourier_sub_apply, Poincare.mFourier_add_apply, UnitAddTorus.mFourier_neg]
  simp only [cas, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem mem_mbox_zero (n : ℕ) : (0 : Fin d → ℤ) ∈ mbox n := by
  simp only [mbox, Fintype.mem_piFinset, Pi.zero_apply, Finset.mem_Icc]
  intro j; omega

/-- **Feature representation of `K_n`.** -/
theorem kfej_sub_eq (hKc : Continuous K)
    (hKF : ∀ k, k ≠ 0 → 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (K x : ℂ)) k)
    (n : ℕ) (x x' : Torus d) :
    kfej n K (x - x') = fw n (0 : Fin d → ℤ) * fcoef K 0 +
      ∑ m ∈ fset n K, fw n m * fcoef K m * cas m x * cas m x' := by
  rw [kfej_eq_sum hKc hKF]
  simp_rw [re_mFourier_sub, mul_sub, Finset.sum_sub_distrib]
  have hodd : ∑ m ∈ mbox n, fw n m * fcoef K m * (UnitAddTorus.mFourier m (x + x')).im = 0 := by
    refine sum_odd_eq_zero _ (fun m hm => neg_mem_mbox hm) _ fun m => ?_
    rw [lam_neg, UnitAddTorus.mFourier_neg, Complex.conj_im]
    ring
  rw [hodd, sub_zero, ← Finset.sum_filter_add_sum_filter_not (mbox n)
    (fun m => m ≠ 0 ∧ 0 < fw n m * fcoef K m)]
  have hrest : ∑ m ∈ (mbox n).filter (fun m => ¬(m ≠ 0 ∧ 0 < fw n m * fcoef K m)),
      fw n m * fcoef K m * (cas m x * cas m x') = fw n (0 : Fin d → ℤ) * fcoef K 0 := by
    rw [Finset.sum_eq_single_of_mem (0 : Fin d → ℤ)
      (Finset.mem_filter.2 ⟨mem_mbox_zero n, fun h => h.1 rfl⟩) (fun m hm hm0 => ?_)]
    · rw [cas_zero, cas_zero, mul_one, mul_one]
    · have h0 := (Finset.mem_filter.1 hm).2
      have h1 : fw n m * fcoef K m ≤ 0 := not_lt.1 fun h => h0 ⟨hm0, h⟩
      have h2 : 0 ≤ fw n m * fcoef K m := mul_nonneg (fw_nonneg n m) (fcoef_nonneg hKF hm0)
      have h3 : fw n m * fcoef K m = 0 := le_antisymm h1 h2
      rw [h3]; ring
  rw [hrest, add_comm]
  unfold fset
  congr 1
  exact Finset.sum_congr rfl fun m _ => by ring

/-! ### The smeared reference measure -/

/-- `ρ(u) = ∫ F_n(u - y) r(dy)`. -/
noncomputable def rdens (n : ℕ) (r : Measure (Torus d)) (u : Torus d) : ℝ :=
  ∫ y, fejer n (u - y) ∂r

/-- `r' = ρ m`. -/
noncomputable def rprime (n : ℕ) (r : Measure (Torus d)) : Measure (Torus d) :=
  (torusHaar d).withDensity fun u => ENNReal.ofReal (rdens n r u)

section Smear

variable (n : ℕ) (r : Measure (Torus d)) [IsProbabilityMeasure r]

omit [IsProbabilityMeasure r] in
theorem rdens_nonneg (u : Torus d) : 0 ≤ rdens n r u :=
  integral_nonneg fun _ => fejer_nonneg n _

theorem continuous_rdens : Continuous (rdens n r) := by
  obtain ⟨C, -, hC⟩ := exists_bound_fejer (d := d) n
  refine continuous_of_dominated (bound := fun _ => C)
    (fun u => ((continuous_fejer n).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun u => Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC _)
    (integrable_const _)
    (Eventually.of_forall fun y => (continuous_fejer n).comp (continuous_id.sub continuous_const))

theorem integrable_fejer_sub_prod {E : Type*} [NormedAddCommGroup E] {g : Torus d → Torus d → E}
    (hg : Continuous fun p : Torus d × Torus d => g p.1 p.2) (μ ν : Measure (Torus d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (Function.uncurry g) (μ.prod ν) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall fun p => hC p (Set.mem_univ _))

theorem integral_rdens : ∫ u, rdens n r u ∂torusHaar d = 1 := by
  unfold rdens
  rw [integral_integral_swap (integrable_fejer_sub_prod
    ((continuous_fejer n).comp (continuous_fst.sub continuous_snd)) _ _)]
  have : ∀ y : Torus d, ∫ u, fejer n (u - y) ∂torusHaar d = 1 := fun y => by
    rw [integral_sub_right_eq_self (fun u => fejer n u) y, integral_fejer]
  simp [this]

theorem isProbabilityMeasure_rprime : IsProbabilityMeasure (rprime n r) := by
  constructor
  unfold rprime
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ (rdens_nonneg n r)), integral_rdens,
    ENNReal.ofReal_one]
  obtain ⟨C, -, hC⟩ := exists_bound_fejer (d := d) n
  refine Integrable.of_bound (continuous_rdens n r).aestronglyMeasurable C
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rdens_nonneg n r u)]
  calc rdens n r u ≤ ∫ _y, C ∂r :=
        integral_mono ((continuous_fejer n).comp (continuous_const.sub continuous_id)
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) fun y => (le_abs_self _).trans (hC _)
    _ = C := by simp

/-- **`K_n * r = K * r'`.** -/
theorem convMeas_kfej (hKc : Continuous K) (x : Torus d) :
    convMeas (kfej n K) r x = convMeas K (rprime n r) x := by
  unfold convMeas
  have h1 : ∀ y, kfej n K (x - y) = ∫ u, fejer n (u - y) * K (x - u) ∂torusHaar d := fun y => by
    unfold kfej
    rw [← integral_add_right_eq_self (fun u => fejer n (u - y) * K (x - u)) y]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [add_sub_cancel_right]
    congr 2
    abel
  simp_rw [h1]
  rw [integral_integral_swap (integrable_fejer_sub_prod
    (((continuous_fejer n).comp (continuous_snd.sub continuous_fst)).mul
      (hKc.comp (continuous_const.sub continuous_snd))) _ _)]
  unfold rprime
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_rdens n r).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  beta_reduce
  rw [integral_mul_const, ENNReal.toReal_ofReal (rdens_nonneg n r u), smul_eq_mul]
  rfl

end Smear

end UniformLSI.Lib.SmoothTransfer
