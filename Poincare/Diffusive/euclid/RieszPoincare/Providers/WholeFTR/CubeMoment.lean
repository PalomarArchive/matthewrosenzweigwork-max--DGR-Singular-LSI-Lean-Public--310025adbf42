import RieszPoincare.Providers.WholeFTR.RefBounds
import RieszPoincare.Providers.WholeFTR.Symmetrize

set_option autoImplicit false

/-!
# The cube moment bound `eq:eu-cube-moment` (source L2276–L2293)

For a nonnegative `C¹` function `φ` and the cube `Q = (-R,R)^d`, which is star-shaped about the
origin with `x·n = R > 0` on every face, `∫_Q (dφ + x·∇φ) ≥ 0` (L2276–L2282).  We prove it
without boundary integrals: `F(t) = ∫_Q t^d φ(tx) dx = ∫_{tQ} φ` is nondecreasing in `t > 0`,
and differentiation under the integral sign gives `F'(1) = ∫_Q (dφ + x·∇φ)`.

With `φ = u² e^{-V}` and `x·∇V ≥ λ|x|² − C₀` this yields (L2283–L2293)
`∫_Q |x|² u² e^{-V} ≤ C' ∫_Q (u² + |∇u|²) e^{-V}` with `C'` independent of `R`.
-/

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.WholeFTR

open RieszPoincare.Providers.EuclidBulk

variable {d : ℕ}

theorem norm_le_of_mem_openCube {R : ℝ} (hR : 0 ≤ R) {y : OneParticle d}
    (hy : y ∈ openCube d R) : ‖y‖ ≤ R * Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  have h : ∑ i, ‖y i‖ ^ 2 ≤ (d : ℝ) * R ^ 2 := by
    calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin d, R ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy i).le 2
      _ = (d : ℝ) * R ^ 2 := by simp
  calc Real.sqrt (∑ i, ‖y i‖ ^ 2) ≤ Real.sqrt ((d : ℝ) * R ^ 2) := Real.sqrt_le_sqrt h
    _ = R * Real.sqrt d := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hR, mul_comm]

theorem openCube_subset_closedBall {R : ℝ} (hR : 0 ≤ R) :
    openCube d R ⊆ closedBall (0 : OneParticle d) (R * Real.sqrt d) := fun y hy => by
  rw [mem_closedBall, dist_zero_right]; exact norm_le_of_mem_openCube hR hy

theorem integrableOn_openCube {f : OneParticle d → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn f (openCube d R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (openCube_subset_closedBall hR)

theorem openCube_mono {R R' : ℝ} (h : R ≤ R') : openCube d R ⊆ openCube d R' :=
  fun _ hx k => (hx k).trans_le h

theorem mem_openCube_smul {R t : ℝ} (ht : 0 < t) (y : OneParticle d) :
    t • y ∈ openCube d (t * R) ↔ y ∈ openCube d R := by
  simp only [openCube, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
  exact forall_congr' fun k => mul_lt_mul_iff_right₀ ht

/-- `∫_Q t^d φ(t y) dy = ∫_{tQ} φ`. -/
theorem integral_scale_openCube (φ : OneParticle d → ℝ) {R t : ℝ} (ht : 0 < t) :
    ∫ y in openCube d R, t ^ d * φ (t • y) = ∫ x in openCube d (t * R), φ x := by
  rw [integral_const_mul, ← integral_indicator (measurableSet_openCube R),
    ← integral_indicator (measurableSet_openCube (t * R))]
  have e : (openCube d R).indicator (fun y => φ (t • y)) =
      fun y => (openCube d (t * R)).indicator φ (t • y) := by
    funext y
    by_cases hy : y ∈ openCube d R
    · rw [indicator_of_mem hy, indicator_of_mem ((mem_openCube_smul ht y).2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy ((mem_openCube_smul ht y).1 h))]
  rw [e, Measure.integral_comp_smul, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
    abs_inv, abs_of_pos (pow_pos ht d), ← mul_assoc, mul_inv_cancel₀ (pow_pos ht d).ne', one_mul]

/-- **Star-shaped divergence inequality**: `∫_Q (dφ + Dφ(y)y) dy ≥ 0` for `φ ≥ 0` of class `C¹`. -/
theorem integral_euler_nonneg {φ : OneParticle d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {R : ℝ} (hR : 0 < R) :
    0 ≤ ∫ y in openCube d R, ((d : ℝ) * φ y + fderiv ℝ φ y y) := by
  set Q := openCube d R
  set ρ := R * Real.sqrt d
  have hρ : 0 ≤ ρ := by positivity
  set F : ℝ → ℝ := fun t => ∫ y in Q, t ^ d * φ (t • y)
  -- monotonicity on `t > 0`
  have hmono : MonotoneOn F (Ioi 0) := by
    intro t ht t' ht' htt'
    have ht0 : 0 < t := ht
    have ht0' : 0 < t' := ht'
    simp only [F]
    rw [integral_scale_openCube φ ht0, integral_scale_openCube φ ht0']
    refine setIntegral_mono_set (integrableOn_openCube hφ.continuous (by positivity))
      (ae_of_all _ fun x => hφ0 x) (Eventually.of_forall ?_)
    exact openCube_mono (mul_le_mul_of_nonneg_right htt' hR.le)
  -- bounds on the compact ball of radius `2ρ`
  have hcφ : Continuous φ := hφ.continuous
  have hcφ' : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : OneParticle d) (2 * ρ)).exists_bound_of_continuousOn
    hcφ.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : OneParticle d) (2 * ρ)).exists_bound_of_continuousOn
    hcφ'.continuousOn
  have hM00 : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0 (by simp; positivity))
  have hM10 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 (by simp; positivity))
  have hQfin : volume Q < ⊤ :=
    (measure_mono (openCube_subset_closedBall hR.le)).trans_lt measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQfin.ne
  set s : Set ℝ := Ioo (1 / 2) 2
  have hs : s ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  set F' : ℝ → OneParticle d → ℝ := fun t y =>
    ((d : ℝ) * t ^ (d - 1)) * φ (t • y) + t ^ d * fderiv ℝ φ (t • y) y
  have hdiff : ∀ y, ∀ t, HasDerivAt (fun t => t ^ d * φ (t • y)) (F' t y) t := by
    intro y t
    have h1 : HasDerivAt (fun t : ℝ => t • y) y t := by
      simpa using (hasDerivAt_id t).smul_const y
    have h2 : HasDerivAt (fun t : ℝ => φ (t • y)) (fderiv ℝ φ (t • y) y) t :=
      ((hφ.differentiable (by norm_num) (t • y)).hasFDerivAt).comp_hasDerivAt t h1
    have h3 := (hasDerivAt_pow d t).mul h2
    exact h3
  have hmemball : ∀ y ∈ Q, ∀ t ∈ s, t • y ∈ closedBall (0 : OneParticle d) (2 * ρ) := by
    intro y hy t ht
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by
      linarith [ht.1])]
    have := norm_le_of_mem_openCube hR.le hy
    nlinarith [ht.2, norm_nonneg y]
  set B : ℝ := (d : ℝ) * 2 ^ d * M0 + 2 ^ d * M1 * ρ
  have hbound : ∀ y ∈ Q, ∀ t ∈ s, ‖F' t y‖ ≤ B := by
    intro y hy t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht2 : t ≤ 2 := ht.2.le
    have hp1 : t ^ (d - 1) ≤ 2 ^ d := (pow_le_pow_left₀ ht0.le ht2 _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1))
    have hp2 : t ^ d ≤ 2 ^ d := pow_le_pow_left₀ ht0.le ht2 _
    have hb := hmemball y hy t ht
    have h0 := hM0 _ hb
    have h1' : ‖fderiv ℝ φ (t • y) y‖ ≤ M1 * ρ :=
      ((fderiv ℝ φ (t • y)).le_opNorm y).trans (mul_le_mul (hM1 _ hb)
        (norm_le_of_mem_openCube hR.le hy) (norm_nonneg _) hM10)
    simp only [F']
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (t ^ (d - 1)),
      Real.norm_eq_abs (t ^ d), abs_of_nonneg (Nat.cast_nonneg d),
      abs_of_nonneg (pow_nonneg ht0.le _), abs_of_nonneg (pow_nonneg ht0.le _)]
    have e1 : (d : ℝ) * t ^ (d - 1) * ‖φ (t • y)‖ ≤ (d : ℝ) * 2 ^ d * M0 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg d)) h0 (norm_nonneg _)
        (by positivity)
    have e2 : t ^ d * ‖fderiv ℝ φ (t • y) y‖ ≤ 2 ^ d * (M1 * ρ) :=
      mul_le_mul hp2 h1' (norm_nonneg _) (by positivity)
    simp only [B]
    linarith
  have hQm : MeasurableSet Q := measurableSet_openCube R
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Q)
    (F := fun t y => t ^ d * φ (t • y)) (F' := F') (x₀ := (1 : ℝ)) (bound := fun _ => B) hs
    (Eventually.of_forall fun t => (continuous_const.mul (hcφ.comp
      (continuous_const.smul continuous_id))).aestronglyMeasurable)
    (by
      simp only [one_pow, one_smul, one_mul]
      exact integrableOn_openCube hcφ hR.le)
    (by
      refine Continuous.aestronglyMeasurable ?_
      simp only [F', one_pow, one_smul, mul_one, one_mul]
      exact (continuous_const.mul hcφ).add (hcφ'.clm_apply continuous_id))
    ((ae_restrict_iff' hQm).2 (Eventually.of_forall fun y hy t ht => hbound y hy t ht))
    (integrable_const _)
    (Eventually.of_forall fun y t _ => hdiff y t)
  have hacc : AccPt (1 : ℝ) (𝓟 (Ioi 0)) := by
    have : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT one_pos]; infer_instance
    exact accPt_principal_iff_nhdsWithin.2 (this.mono (nhdsWithin_mono _ fun t ht =>
      ⟨mem_Ioi.2 ht.1, by simpa using ht.2.ne⟩))
  have hnn := key.2.hasDerivWithinAt.nonneg_of_monotoneOn hacc hmono
  simpa [F'] using hnn

/-- The constant `C'` of `eq:eu-cube-moment`. -/
noncomputable def momConst (d : ℕ) (lam C₀ : ℝ) : ℝ := 2 / lam * max ((d : ℝ) + C₀) (2 / lam)

/-- **`eq:eu-cube-moment`** (L2283–L2293). -/
theorem cube_moment {V u : OneParticle d → ℝ} (hV : ContDiff ℝ ∞ V) (hu : ContDiff ℝ ∞ u)
    {lam C₀ : ℝ} (hlam : 0 < lam) (hC₀ : 0 ≤ C₀)
    (hrad : ∀ x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient V x⟫) {R : ℝ} (hR : 0 < R) :
    ∫ x in openCube d R, ‖x‖ ^ 2 * u x ^ 2 * Real.exp (-V x) ≤
      momConst d lam C₀ *
        ∫ x in openCube d R, (u x ^ 2 + ‖gradient u x‖ ^ 2) * Real.exp (-V x) := by
  set Q := openCube d R
  set φ : OneParticle d → ℝ := fun x => u x ^ 2 * Real.exp (-V x)
  have hφ : ContDiff ℝ ∞ φ := (hu.pow 2).mul (ContDiff.exp (ContDiff.neg hV))
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have heuler := integral_euler_nonneg hφ1 hφ0 hR
  -- the derivative of `φ`
  have hfd : ∀ y, fderiv ℝ φ y y = 2 * u y * ⟪gradient u y, y⟫ * Real.exp (-V y) -
      u y ^ 2 * Real.exp (-V y) * ⟪gradient V y, y⟫ := by
    intro y
    have hu' : HasFDerivAt u (fderiv ℝ u y) y := (hu.differentiable (by simp) y).hasFDerivAt
    have hV' : HasFDerivAt V (fderiv ℝ V y) y := (hV.differentiable (by simp) y).hasFDerivAt
    have h1 : HasFDerivAt (fun x => u x ^ 2) ((2 * u y) • fderiv ℝ u y) y := by
      have h := hu'.mul hu'
      have e1 : (fun x => u x ^ 2) = fun x => u x * u x := by funext x; ring
      rw [e1]
      refine h.congr_fderiv ?_
      rw [two_mul, add_smul]
    have h2 : HasFDerivAt (fun x => Real.exp (-V x)) (Real.exp (-V y) • (-fderiv ℝ V y)) y :=
      hV'.neg.exp
    have h3 : HasFDerivAt φ _ y := h1.mul h2
    rw [h3.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.neg_apply, EuclidMacro.fderiv_apply_eq_inner_gradient]
    ring
  -- pointwise bound
  set K₁ := max ((d : ℝ) + C₀) (2 / lam)
  have hpt : ∀ y, lam / 2 * (‖y‖ ^ 2 * u y ^ 2 * Real.exp (-V y)) ≤
      K₁ * ((u y ^ 2 + ‖gradient u y‖ ^ 2) * Real.exp (-V y)) -
        ((d : ℝ) * φ y + fderiv ℝ φ y y) := by
    intro y
    rw [hfd]
    simp only [φ]
    set a := u y
    set g := ‖gradient u y‖
    set r := ‖y‖
    set e := Real.exp (-V y)
    have he : 0 < e := Real.exp_pos _
    have hs : lam * r ^ 2 - C₀ ≤ ⟪gradient V y, y⟫ := by rw [real_inner_comm]; exact hrad y
    have hiu : |⟪gradient u y, y⟫| ≤ g * r := abs_real_inner_le_norm _ _
    have hg : 0 ≤ g := norm_nonneg _
    have hr : 0 ≤ r := norm_nonneg _
    have hK1 : (d : ℝ) + C₀ ≤ K₁ := le_max_left _ _
    have hK2 : 2 / lam ≤ K₁ := le_max_right _ _
    -- `2 a ⟨∇u, y⟩ ≤ (λ/2) r² a² + (2/λ) g²`
    have hyoung : 2 * a * ⟪gradient u y, y⟫ ≤ lam / 2 * (r ^ 2 * a ^ 2) + 2 / lam * g ^ 2 := by
      have h1 : 2 * a * ⟪gradient u y, y⟫ ≤ 2 * |a| * (g * r) := by
        have := mul_le_mul_of_nonneg_left hiu (by positivity : (0 : ℝ) ≤ 2 * |a|)
        have h2 : 2 * a * ⟪gradient u y, y⟫ ≤ 2 * |a| * |⟪gradient u y, y⟫| := by
          rw [mul_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [← abs_mul]; exact le_abs_self _
        linarith
      have h3 : 2 * |a| * (g * r) ≤ lam / 2 * (r ^ 2 * a ^ 2) + 2 / lam * g ^ 2 := by
        have hsq : 0 ≤ (lam / 2 * (r * |a|) - g) ^ 2 := sq_nonneg _
        have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
        have : lam / 2 * (r ^ 2 * a ^ 2) + 2 / lam * g ^ 2 - 2 * |a| * (g * r) =
            2 / lam * (lam / 2 * (r * |a|) - g) ^ 2 := by
          field_simp; rw [← ha2]; ring
        have : 0 ≤ 2 / lam * (lam / 2 * (r * |a|) - g) ^ 2 := by positivity
        linarith
      linarith
    have hmain : (d : ℝ) * (a ^ 2 * e) + (2 * a * ⟪gradient u y, y⟫ * e -
        a ^ 2 * e * ⟪gradient V y, y⟫) ≤
        ((d : ℝ) + C₀) * a ^ 2 * e + 2 / lam * g ^ 2 * e - lam / 2 * (r ^ 2 * a ^ 2 * e) := by
      have h1 : 2 * a * ⟪gradient u y, y⟫ * e ≤ (lam / 2 * (r ^ 2 * a ^ 2) + 2 / lam * g ^ 2) * e :=
        mul_le_mul_of_nonneg_right hyoung he.le
      have h2 : a ^ 2 * e * (lam * r ^ 2 - C₀) ≤ a ^ 2 * e * ⟪gradient V y, y⟫ :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      nlinarith
    have hK : ((d : ℝ) + C₀) * a ^ 2 * e + 2 / lam * g ^ 2 * e ≤ K₁ * ((a ^ 2 + g ^ 2) * e) := by
      have h1 : ((d : ℝ) + C₀) * (a ^ 2 * e) ≤ K₁ * (a ^ 2 * e) :=
        mul_le_mul_of_nonneg_right hK1 (by positivity)
      have h2 : 2 / lam * (g ^ 2 * e) ≤ K₁ * (g ^ 2 * e) :=
        mul_le_mul_of_nonneg_right hK2 (by positivity)
      nlinarith
    nlinarith
  -- integrate
  have hcU : Continuous fun y => (u y ^ 2 + ‖gradient u y‖ ^ 2) * Real.exp (-V y) :=
    ((hu.continuous.pow 2).add ((continuous_gradient_of_contDiff hu).norm.pow 2)).mul
      (hV.continuous.neg.rexp)
  have hcM : Continuous fun y => ‖y‖ ^ 2 * u y ^ 2 * Real.exp (-V y) :=
    ((continuous_norm.pow 2).mul (hu.continuous.pow 2)).mul (hV.continuous.neg.rexp)
  have hcE : Continuous fun y => (d : ℝ) * φ y + fderiv ℝ φ y y :=
    (continuous_const.mul hφ.continuous).add
      ((hφ1.continuous_fderiv (by norm_num)).clm_apply continuous_id)
  have hint := integral_mono_of_nonneg (μ := volume.restrict Q)
    (ae_of_all _ fun y => by positivity : (0 : OneParticle d → ℝ) ≤ᵐ[volume.restrict Q]
      fun y => lam / 2 * (‖y‖ ^ 2 * u y ^ 2 * Real.exp (-V y)))
    ((integrableOn_openCube hcU hR.le).const_mul K₁ |>.sub (integrableOn_openCube hcE hR.le))
    (ae_of_all _ hpt)
  simp only [Pi.sub_apply] at hint
  rw [integral_const_mul, integral_sub ((integrableOn_openCube hcU hR.le).const_mul K₁)
    (integrableOn_openCube hcE hR.le), integral_const_mul] at hint
  have hfin : lam / 2 * ∫ y in Q, ‖y‖ ^ 2 * u y ^ 2 * Real.exp (-V y) ≤
      K₁ * ∫ y in Q, (u y ^ 2 + ‖gradient u y‖ ^ 2) * Real.exp (-V y) := by linarith
  have hlam2 : 0 < lam / 2 := by positivity
  unfold momConst
  calc ∫ y in Q, ‖y‖ ^ 2 * u y ^ 2 * Real.exp (-V y)
      = 2 / lam * (lam / 2 * ∫ y in Q, ‖y‖ ^ 2 * u y ^ 2 * Real.exp (-V y)) := by
        field_simp
    _ ≤ 2 / lam * (K₁ * ∫ y in Q, (u y ^ 2 + ‖gradient u y‖ ^ 2) * Real.exp (-V y)) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = _ := by ring

end RieszPoincare.Providers.WholeFTR
