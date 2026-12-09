module

public import Mathlib
public import UniformLSI.Lib.PosSplit.LongDecay

/-!
# Smoothness of `K_R`

`K_R(x) = ∑_k κ I_k Re e_k(x)` with exponentially decaying `I_k`; `contDiff_tsum` gives `C^∞`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.PosSplit

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.Port

noncomputable section

variable {d : ℕ}

/-- the multiplier with the zero mode removed. -/
def longC (d : ℕ) (s : ℝ) (p : ℕ) (R : ℝ) (k : Fin d → ℤ) : ℝ :=
  if k = 0 then 0 else longI d s p R k

theorem longC_nonneg {s : ℝ} (p : ℕ) (R : ℝ) (k : Fin d → ℤ) : 0 ≤ longC d s p R k := by
  unfold longC; split_ifs
  · exact le_rfl
  · exact longI_nonneg p R k

/-- one-dimensional summability of `e^{-a|m|}`. -/
theorem summable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Summable (fun m : ℤ => Real.exp (-(a * |(m : ℝ)|))) := by
  have hg : Summable (fun n : ℕ => Real.exp (-a) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have h1 : Summable (fun n : ℕ => Real.exp (-(a * |((n : ℤ) : ℝ)|))) := by
    refine hg.congr fun n => ?_
    simp only [Int.cast_natCast, Nat.abs_cast]
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Summable (fun n : ℕ => Real.exp (-(a * |((-((n : ℤ) + 1) : ℤ) : ℝ)|))) := by
    refine (hg.mul_left (Real.exp (-a))).congr fun n => ?_
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg]
    rw [abs_of_nonneg (by positivity), ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  exact Summable.of_nat_of_neg_add_one h1 h2

theorem summable_prod_exp_neg {a : ℝ} (ha : 0 < a) :
    Summable (fun k : Fin d → ℤ => Real.exp (-(a * lone k))) := by
  have h := hasSum_pi_prod (n := d) (fun _ m => Real.exp (-(a * |(m : ℝ)|)))
    (fun _ _ => (Real.exp_pos _).le) (fun _ => summable_exp_neg_abs ha)
  refine h.summable.congr fun k => ?_
  simp only [lone, Finset.mul_sum, ← Real.exp_sum, Finset.sum_neg_distrib]

/-- polynomial moments of the multiplier are summable. -/
theorem summable_lone_pow_mul {s : ℝ} (hsd : s < d) (p : ℕ) {R : ℝ} (hR : 0 < R) (hd : 1 ≤ d)
    (n : ℕ) : Summable (fun k : Fin d → ℤ => lone k ^ n * longC d s p R k) := by
  obtain ⟨C, hC0, hC⟩ := longI_le_exp hsd p hR hd
  set b : ℝ := R * (2 * Real.pi / d) with hb
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hbpos : 0 < b := by rw [hb]; positivity
  have hs := (summable_prod_exp_neg (d := d) (a := b / 2) (by positivity)).mul_left
    (C * (n.factorial * (2 / b) ^ n))
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (lone_nonneg k) n)
    (longC_nonneg p R k)) (fun k => ?_) hs
  unfold longC
  split_ifs with hk
  · subst hk
    simp only [mul_zero]
    positivity
  · have h1 := hC k hk
    have hl := lone_nonneg k
    have h2 : lone k ^ n ≤ n.factorial * (2 / b) ^ n * Real.exp (b / 2 * lone k) := by
      have := Real.pow_div_factorial_le_exp (x := b / 2 * lone k) (by positivity) n
      rw [div_le_iff₀ (by positivity), mul_pow] at this
      have hn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
      calc lone k ^ n = (2 / b) ^ n * ((b / 2) ^ n * lone k ^ n) := by
            rw [← mul_assoc, ← mul_pow]; field_simp; simp
        _ ≤ (2 / b) ^ n * (Real.exp (b / 2 * lone k) * n.factorial) := by gcongr
        _ = _ := by ring
    calc lone k ^ n * longI d s p R k ≤ lone k ^ n * (C * Real.exp (-(b * lone k))) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hl n)
      _ ≤ (n.factorial * (2 / b) ^ n * Real.exp (b / 2 * lone k)) *
            (C * Real.exp (-(b * lone k))) := by gcongr
      _ = C * (n.factorial * (2 / b) ^ n) * Real.exp (-(b / 2 * lone k)) := by
          have : Real.exp (b / 2 * lone k) * Real.exp (-(b * lone k)) =
              Real.exp (-(b / 2 * lone k)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (n.factorial * (2 / b) ^ n * Real.exp (b / 2 * lone k)) *
              (C * Real.exp (-(b * lone k)))
              = C * (n.factorial * (2 / b) ^ n) *
                (Real.exp (b / 2 * lone k) * Real.exp (-(b * lone k))) := by ring
            _ = _ := by rw [this]

theorem measurable_longWeight (d : ℕ) (s : ℝ) (p : ℕ) (R : ℝ) :
    Measurable (longWeight d s p R) := by
  unfold longWeight
  exact (measurable_id.pow_const _).mul (measurable_const.sub measurable_wR)

theorem integrableOn_weight_exp {s : ℝ} (hsd : s < d) (p : ℕ) (R : ℝ) {k : Fin d → ℤ}
    (hk : k ≠ 0) :
    IntegrableOn (fun u : ℝ => longWeight d s p R u *
      Real.exp (-(4 * Real.pi ^ 2 * freqSq k * u))) (Set.Ioi 0) := by
  have hβ := beta_gt (d := d) hsd
  have hf : 1 ≤ freqSq k := one_le_freqSq hk
  have h0 : 0 < freqSq k := by linarith
  set θ := Real.sqrt (4 * Real.pi ^ 2 * freqSq k) with hθ
  have hθ2 : θ ^ 2 = 4 * Real.pi ^ 2 * freqSq k := Real.sq_sqrt (by positivity)
  have hr : 0 < 3 / 4 * θ ^ 2 := by rw [hθ2]; positivity
  have hint : IntegrableOn (fun u : ℝ => u ^ (((d : ℝ) - s) / 2 - 1) *
      Real.exp (-((3 / 4 * θ ^ 2) * u))) (Set.Ioi 0) := integrableOn_rpow_mul_exp hβ hr
  refine (hint.const_mul (p * Real.exp (-(R * θ)))).mono' ?_ ?_
  · exact ((measurable_longWeight d s p R).mul (by fun_prop)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have h := longWeight_mul_exp_le (d := d) (s := s) (p := p) (R := R) (θ := θ) hu
    have e : 4 * Real.pi ^ 2 * freqSq k * u = θ ^ 2 * u := by rw [hθ2]
    rw [e, Real.norm_of_nonneg (mul_nonneg (longWeight_nonneg hu) (Real.exp_pos _).le)]
    exact h

/-- the pointwise Fourier series of `K_R`. -/
theorem hasSum_longKernel {s : ℝ} (a : ℝ) (hsd : s < d) (p : ℕ) {R : ℝ} (hR : 0 < R)
    (hd : 1 ≤ d) (x : Torus d) :
    HasSum (fun k : Fin d → ℤ =>
      kappa d s a * longC d s p R k * (UnitAddTorus.mFourier k x).re) (longKernel d s a p R x) := by
  set F : (Fin d → ℤ) → ℝ → ℝ := fun k u =>
    longWeight d s p R u * (tailCoeff (d := d) u k * (UnitAddTorus.mFourier k x).re) with hF
  have hFk : ∀ k : Fin d → ℤ, k ≠ 0 → ∀ u : ℝ, F k u =
      (UnitAddTorus.mFourier k x).re *
        (longWeight d s p R u * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * u))) := by
    intro k hk u
    simp only [hF, tailCoeff, hk, ↓reduceIte, heatCoeff]
    ring
  have hF0 : ∀ u : ℝ, F 0 u = 0 := by intro u; simp [hF, tailCoeff]
  have hFint : ∀ k, Integrable (F k) (volume.restrict (Set.Ioi 0)) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have : F 0 = fun _ => 0 := funext hF0
      rw [this]; exact integrable_zero _ _ _
    · have : F k = fun u => (UnitAddTorus.mFourier k x).re *
          (longWeight d s p R u * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * u))) :=
        funext (hFk k hk)
      rw [this]
      exact (integrableOn_weight_exp hsd p R hk).const_mul _
  have hnorm : ∀ k, ∫ u in Set.Ioi (0 : ℝ), ‖F k u‖ ≤ longC d s p R k := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hF0, longC]
    · rw [show longC d s p R k = longI d s p R k by simp [longC, hk]]
      refine integral_mono_of_nonneg (ae_of_all _ fun u => norm_nonneg _)
        (integrableOn_weight_exp hsd p R hk) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
      beta_reduce
      rw [hFk k hk, norm_mul, Real.norm_of_nonneg (mul_nonneg (longWeight_nonneg hu)
        (Real.exp_pos _).le)]
      calc ‖(UnitAddTorus.mFourier k x).re‖ * (longWeight d s p R u *
            Real.exp (-(4 * Real.pi ^ 2 * freqSq k * u)))
          ≤ 1 * (longWeight d s p R u * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * u))) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (longWeight_nonneg hu)
              (Real.exp_pos _).le)
            rw [Real.norm_eq_abs]; exact abs_re_mFourier_le k x
        _ = _ := one_mul _
  have hsum : Summable (fun k => ∫ u in Set.Ioi (0 : ℝ), ‖F k u‖) := by
    have := summable_lone_pow_mul hsd p hR hd 0
    simp only [pow_zero, one_mul] at this
    exact Summable.of_nonneg_of_le (fun k => integral_nonneg fun u => norm_nonneg _) hnorm this
  have h := hasSum_integral_of_summable_integral_norm hFint hsum
  have hint_k : ∀ k, ∫ u in Set.Ioi (0 : ℝ), F k u =
      longC d s p R k * (UnitAddTorus.mFourier k x).re := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hF0, longC]
    · have : F k = fun u => (UnitAddTorus.mFourier k x).re *
          (longWeight d s p R u * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * u))) :=
        funext (hFk k hk)
      rw [this, integral_const_mul]
      simp only [longC, hk, ↓reduceIte, longI]
      rw [mul_comm]
  have htsum : ∫ u in Set.Ioi (0 : ℝ), ∑' k, F k u =
      ∫ u in Set.Ioi (0 : ℝ), (1 - wR p R u) * integrand d s 0 x u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    have := ((hasSum_hk_sub_one (d := d) hu' x).mul_left (longWeight d s p R u)).tsum_eq
    simp only [hF]
    rw [this]
    simp only [longWeight, integrand, NNReal.coe_zero, add_zero]
    ring
  rw [htsum] at h
  have h2 := h.mul_left (kappa d s a)
  rw [← longKernel_eq_integral] at h2
  convert h2 using 1
  funext k
  show _ = kappa d s a * ∫ u in Set.Ioi (0 : ℝ), F k u
  rw [hint_k]; ring

/-! ### derivative bounds and `C^∞` -/

/-- the real linear functional `y ↦ 2π ∑ k_j y_j`. -/
def ellK (k : Fin d → ℤ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ j, (2 * Real.pi * ((k j : ℤ) : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j

theorem ellK_apply (k : Fin d → ℤ) (y : Fin d → ℝ) :
    ellK k y = 2 * Real.pi * ∑ j, ((k j : ℤ) : ℝ) * y j := by
  simp [ellK, Finset.mul_sum, mul_assoc]

theorem norm_ellK_le (k : Fin d → ℤ) : ‖ellK k‖ ≤ 2 * Real.pi * lone k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold lone; positivity) fun y => ?_
  rw [ellK_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have : |∑ j, ((k j : ℤ) : ℝ) * y j| ≤ lone k * ‖y‖ := by
    calc |∑ j, ((k j : ℤ) : ℝ) * y j| ≤ ∑ j, |((k j : ℤ) : ℝ) * y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |((k j : ℤ) : ℝ)| * ‖y‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm y j) (abs_nonneg _)
      _ = lone k * ‖y‖ := by rw [lone, Finset.sum_mul]
  calc 2 * Real.pi * |∑ j, ((k j : ℤ) : ℝ) * y j| ≤ 2 * Real.pi * (lone k * ‖y‖) := by gcongr
    _ = _ := by ring

theorem re_mFourier_lift (k : Fin d → ℤ) (y : Fin d → ℝ) :
    (UnitAddTorus.mFourier k (liftTorus y)).re = Real.cos (ellK k y) := by
  have h : UnitAddTorus.mFourier k (liftTorus y) =
      Complex.exp (((ellK k y : ℝ) : ℂ) * Complex.I) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, liftTorus, fourier_coe_apply,
      ← Complex.exp_sum, ellK_apply]
    congr 1
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

theorem norm_iteratedFDeriv_cos_ellK (k : Fin d → ℤ) (n : ℕ) (y : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ n (fun y : Fin d → ℝ => Real.cos (ellK k y)) y‖ ≤
      (2 * Real.pi * lone k) ^ n := by
  have h1 : (fun y : Fin d → ℝ => Real.cos (ellK k y)) = Real.cos ∘ (ellK k) := rfl
  rw [h1, (ellK k).iteratedFDeriv_comp_right (Real.contDiff_cos (n := n)) y le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h2 : ‖iteratedFDeriv ℝ n Real.cos (ellK k y)‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_cos_le_one n _
  have h3 : ∏ _i : Fin n, ‖ellK k‖ ≤ (2 * Real.pi * lone k) ^ n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_ellK_le k) n
  calc ‖iteratedFDeriv ℝ n Real.cos (ellK k y)‖ * ∏ _i : Fin n, ‖ellK k‖
      ≤ 1 * (2 * Real.pi * lone k) ^ n := mul_le_mul h2 h3 (by positivity) zero_le_one
    _ = _ := one_mul _

theorem isSmooth_longKernel {s : ℝ} (a : ℝ) (ha : 0 < a) (hsd : s < d) (p : ℕ) {R : ℝ}
    (hR : 0 < R) (hd : 1 ≤ d) : IsSmoothTorus (longKernel d s a p R) := by
  unfold IsSmoothTorus
  set c : (Fin d → ℤ) → ℝ := fun k => kappa d s a * longC d s p R k with hc
  have hc0 : ∀ k, 0 ≤ c k := fun k => mul_nonneg (kappa_nonneg ha hsd) (longC_nonneg p R k)
  have hser : (longKernel d s a p R ∘ liftTorus) =
      fun y => ∑' k, c k * Real.cos (ellK k y) := by
    funext y
    have h := hasSum_longKernel (d := d) a hsd p hR hd (liftTorus y)
    simp only [re_mFourier_lift] at h
    exact h.tsum_eq.symm
  rw [hser]
  refine contDiff_tsum (N := ⊤) (v := fun n k => c k * (2 * Real.pi * lone k) ^ n) ?_ ?_ ?_
  · intro k
    exact contDiff_const.mul (Real.contDiff_cos.comp (ellK k).contDiff)
  · intro n _
    have := summable_lone_pow_mul hsd p hR hd n
    have h2 := this.mul_left (kappa d s a * (2 * Real.pi) ^ n)
    refine h2.congr fun k => ?_
    simp only [hc, mul_pow]
    ring
  · intro n k y _
    have hcd : ContDiffAt ℝ n (fun y : Fin d → ℝ => Real.cos (ellK k y)) y :=
      (Real.contDiff_cos.comp (ellK k).contDiff).contDiffAt
    have e : (fun y : Fin d → ℝ => c k * Real.cos (ellK k y)) =
        fun y => c k • Real.cos (ellK k y) := rfl
    rw [e, iteratedFDeriv_const_smul_apply' hcd, norm_smul, Real.norm_of_nonneg (hc0 k)]
    exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_cos_ellK k n y) (hc0 k)

end

end UniformLSI.Lib.PosSplit
