import RieszPoincare.Providers.EuclidLimFirst.Dense

/-!
# Extension of `eq:eufirst` from a dense family to all test fields (source L2791–L2794)

Both sides of `FirstOrderEq` are continuous along uniform `C¹` convergence with supports in a
fixed ball (the pair side using finite pair energy when `β > 0`).  `firstOrderEq_of_approx`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail

variable {d : ℕ}

lemma abs_PF_le {s b L t : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (hst : s ≤ t)
    {w : OneParticle d → OneParticle d} (hw : ∀ x y, ‖w x - w y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ] (hE : pairEnergy t μ < ⊤) :
    |PF s b w μ| ≤ b * s * L * (1 + (pairEnergy t μ).toReal) := by
  have hpt : ∀ p : OneParticle d × OneParticle d, ‖pairForce s b w p‖ₑ ≤
      ENNReal.ofReal (b * s * L) * (1 + edist p.1 p.2 ^ (-t)) := by
    intro p
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
    calc ENNReal.ofReal |pairForce s b w p| ≤
          ENNReal.ofReal (b * s * L * (1 + ‖p.1 - p.2‖ ^ (-t))) :=
          ENNReal.ofReal_le_ofReal ((abs_pairForce_le hs hb hw p.1 p.2).trans
            (mul_le_mul_of_nonneg_left (rpow_neg_le_one_add hs hst _)
              (mul_nonneg (mul_nonneg hb hs.le) hL)))
      _ = ENNReal.ofReal (b * s * L) * (1 + ENNReal.ofReal (‖p.1 - p.2‖ ^ (-t))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hb hs.le) hL),
            ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one]
      _ ≤ _ := by gcongr; exact ofReal_rpow_le_edist (by linarith) _ _
  have hle : ‖PF s b w μ‖ₑ ≤ ENNReal.ofReal (b * s * L) * (1 + pairEnergy t μ) := by
    unfold PF
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono hpt).trans (le_of_eq ?_))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one, lintegral_prod_edist]
  have hfin : ENNReal.ofReal (b * s * L) * (1 + pairEnergy t μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hE.ne⟩)
  rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs] at hle
  have := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hb hs.le) hL),
    ENNReal.toReal_add ENNReal.one_ne_top hE.ne, ENNReal.toReal_one] at this

lemma abs_divergence_sub_le {u v : OneParticle d → OneParticle d} (x : OneParticle d) :
    |divergence u x - divergence v x| ≤ d * ‖fderiv ℝ u x - fderiv ℝ v x‖ := by
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i : Fin d, |⟪fderiv ℝ u x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫ -
      ⟪fderiv ℝ v x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫| ≤
      ‖fderiv ℝ u x - fderiv ℝ v x‖ := by
    intro i
    rw [← inner_sub_left, ← ContinuousLinearMap.sub_apply]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 := (fderiv ℝ u x - fderiv ℝ v x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    simp only [EuclideanSpace.norm_single, norm_one, mul_one] at h1 ⊢
    exact h1
  refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
  simp

lemma pairForce_sub (s b : ℝ) (u v : OneParticle d → OneParticle d) (p : OneParticle d × OneParticle d) :
    pairForce s b u p - pairForce s b v p = pairForce s b (u - v) p := by
  simp only [pairForce, Pi.sub_apply, ← inner_sub_left]
  congr 1; abel

/-- **Extension along uniform `C¹` approximation.** -/
theorem firstOrderEq_of_approx {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hW : WellSeq lam Lam C₀ Vs V) {s b β : ℝ} (hs : 0 < s) (hb : 0 < b)
    {μ : Measure (OneParticle d)} [IsProbabilityMeasure μ]
    (hE : β = 0 ∨ ∃ t, s ≤ t ∧ pairEnergy t μ < ⊤)
    {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    {R : ℝ} {u : ℕ → OneParticle d → OneParticle d}
    (hu : ∀ m, ContDiff ℝ ∞ (u m) ∧ HasCompactSupport (u m))
    (huR : ∀ m, tsupport (u m) ⊆ closedBall 0 R) (hvR : tsupport v ⊆ closedBall 0 R)
    (hconv : ∀ ε > 0, ∀ᶠ m in atTop, ∀ x, ‖u m x - v x‖ ≤ ε ∧
      ‖fderiv ℝ (u m) x - fderiv ℝ v x‖ ≤ ε)
    (hfo : ∀ m, FirstOrderEq s b β V (u m) μ) : FirstOrderEq s b β V v μ := by
  -- the defect
  set D : (OneParticle d → OneParticle d) → ℝ := fun w =>
    ∫ x, divergence w x ∂μ - ∫ x, ⟪w x, gradient V x⟫ ∂μ - β / 2 * PF s b w μ with hDdef
  have hFO : ∀ w, ContDiff ℝ ∞ w → HasCompactSupport w → (FirstOrderEq s b β V w μ ↔ D w = 0) := by
    intro w hw hwc
    unfold FirstOrderEq
    rw [integral_sub (integrable_divergence hw hwc μ)
      (integrable_inner_gradient hW μ hw.continuous hwc)]
    simp only [hDdef, PF, pairForce]
    constructor <;> intro h <;> linarith
  rw [hFO v hv hvc]
  have hDu : ∀ m, D (u m) = 0 := fun m => (hFO (u m) (hu m).1 (hu m).2).1 (hfo m)
  set R' := max R 0
  set G := wellGradConst lam Lam C₀ * Real.sqrt (1 + (R' + 1) ^ 2)
  have hG0 : 0 ≤ G := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- pair constant
  obtain ⟨Kp, hKp0, hKp⟩ : ∃ Kp : ℝ, 0 ≤ Kp ∧ ∀ ε > 0, ∀ m,
      (∀ x, ‖fderiv ℝ (u m) x - fderiv ℝ v x‖ ≤ ε) →
      |β / 2 * PF s b (u m) μ - β / 2 * PF s b v μ| ≤ Kp * ε := by
    rcases hE with hβ | ⟨t, hst, hEt⟩
    · exact ⟨0, le_rfl, fun ε _ m _ => by simp [hβ]⟩
    refine ⟨|β| / 2 * (b * s * (1 + (pairEnergy t μ).toReal)), by positivity, fun ε hε m hm => ?_⟩
    obtain ⟨Lu, hLu⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hu m).2 (hu m).1 (by simp)
    obtain ⟨Lv, hLv⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hvc hv (by simp)
    have hi1 := integrable_pairForce hs hb.le hst (hu m).1.continuous
      (fun x y => hLu.norm_sub_le x y) Lu.2 μ hEt
    have hi2 := integrable_pairForce hs hb.le hst hv.continuous
      (fun x y => hLv.norm_sub_le x y) Lv.2 μ hEt
    have hwL : ∀ x y, ‖(u m - v) x - (u m - v) y‖ ≤ ε * ‖x - y‖ := by
      intro x y
      have hd : ∀ z ∈ (univ : Set (OneParticle d)), DifferentiableAt ℝ (u m - v) z :=
        fun z _ => (((hu m).1.differentiable (by simp)) z).sub ((hv.differentiable (by simp)) z)
      have hbd : ∀ z ∈ (univ : Set (OneParticle d)), ‖fderiv ℝ (u m - v) z‖ ≤ ε := by
        intro z _
        rw [fderiv_sub (((hu m).1.differentiable (by simp)) z) ((hv.differentiable (by simp)) z)]
        exact hm z
      have := convex_univ.norm_image_sub_le_of_norm_fderiv_le hd hbd (mem_univ y) (mem_univ x)
      exact this
    have hdiff : PF s b (u m) μ - PF s b v μ = PF s b (u m - v) μ := by
      unfold PF
      rw [← integral_sub hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun p => pairForce_sub s b _ _ p)
    rw [← mul_sub, hdiff, abs_mul, abs_div, abs_two]
    have := abs_PF_le hs hb.le hst hwL hε.le μ hEt
    calc |β| / 2 * |PF s b (u m - v) μ| ≤ |β| / 2 * (b * s * ε * (1 + (pairEnergy t μ).toReal)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = |β| / 2 * (b * s * (1 + (pairEnergy t μ).toReal)) * ε := by ring
  -- the estimate
  have hbound : ∀ ε > 0, |D v| ≤ (d + G + Kp) * ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := (hconv ε hε).exists
    have h1 : |∫ x, divergence (u m) x ∂μ - ∫ x, divergence v x ∂μ| ≤ d * ε := by
      rw [← integral_sub (integrable_divergence (hu m).1 (hu m).2 μ)
        (integrable_divergence hv hvc μ), ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := d * ε)
        (Eventually.of_forall fun x => ?_)).trans (by simp)
      rw [Real.norm_eq_abs]
      exact (abs_divergence_sub_le x).trans
        (mul_le_mul_of_nonneg_left (hm x).2 (Nat.cast_nonneg d))
    have h2 : |∫ x, ⟪u m x, gradient V x⟫ ∂μ - ∫ x, ⟪v x, gradient V x⟫ ∂μ| ≤ G * ε := by
      rw [← integral_sub (integrable_inner_gradient hW μ (hu m).1.continuous (hu m).2)
        (integrable_inner_gradient hW μ hv.continuous hvc), ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := G * ε)
        (Eventually.of_forall fun x => ?_)).trans (by simp)
      rw [Real.norm_eq_abs, ← inner_sub_left]
      by_cases hx : x ∈ closedBall (0 : OneParticle d) R
      · refine (abs_real_inner_le_norm _ _).trans ?_
        rw [mul_comm G]
        refine mul_le_mul (hm x).1 ((limitWell_norm_gradient_le hW x).trans ?_) (norm_nonneg _)
          hε.le
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
        have : ‖x‖ ≤ R' := (by simpa using hx : ‖x‖ ≤ R).trans (le_max_left _ _)
        nlinarith [norm_nonneg x]
      · have h1 : x ∉ tsupport v := fun h => hx (hvR h)
        have h2 : x ∉ tsupport (u m) := fun h => hx (huR m h)
        rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, sub_zero,
          inner_zero_left, abs_zero]
        positivity
    have h3 := hKp ε hε m fun x => (hm x).2
    have hD : D v = -(D (u m) - D v) := by rw [hDu m]; ring
    rw [hD, abs_neg]
    have e : D (u m) - D v = (∫ x, divergence (u m) x ∂μ - ∫ x, divergence v x ∂μ) -
        (∫ x, ⟪u m x, gradient V x⟫ ∂μ - ∫ x, ⟪v x, gradient V x⟫ ∂μ) -
        (β / 2 * PF s b (u m) μ - β / 2 * PF s b v μ) := by simp only [hDdef]; ring
    rw [e]
    calc _ ≤ |∫ x, divergence (u m) x ∂μ - ∫ x, divergence v x ∂μ| +
          |∫ x, ⟪u m x, gradient V x⟫ ∂μ - ∫ x, ⟪v x, gradient V x⟫ ∂μ| +
          |β / 2 * PF s b (u m) μ - β / 2 * PF s b v μ| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ d * ε + G * ε + Kp * ε := by gcongr
      _ = (d + G + Kp) * ε := by ring
  have hC : 0 ≤ (d : ℝ) + G + Kp := by positivity
  have : |D v| ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have := hbound (η / ((d : ℝ) + G + Kp + 1)) (by positivity)
    have h' : ((d : ℝ) + G + Kp) * (η / ((d : ℝ) + G + Kp + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  exact abs_nonpos_iff.1 this

end RieszPoincare.EuclidLimFirst
