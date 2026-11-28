import RieszPoincare.Providers.PLimLog.LimIneq

set_option autoImplicit false

/-!
# The marked first-order limit (step (c2), L3532–L3538)

* `marked_sandwich`: under `LimData` for the wells `V₀,k − w_k`, `Θ`-a.e.
  `∫(loF_t(V₀) − L|u|) dμ ≤ H(μ) ≤ ∫(hiF_t(V₀) + L|u|) dμ`, `H(μ) = ∫ div u dμ − (β/2)∬ q_u`.
  Pre-limit, `v·∇(V₀,k − w_k) = v·∇V₀,k − v·∇w_k` with `|v·∇w_k| ≤ L|v|`, so the one-sided bounds
  of the audited `limit_ineq` hold with `w = hiF_t(V₀,k) + L|u|` (resp. `loF_t(V₀,k) − L|u|`).
  This is the bounded mark `F_b` of the source in dual form (no marked empirical measures).
* `markedIneq_of_sandwich`: as `t = 1/(m+1) → 0`, the audited `tendsto_integral_quot`
  (one-sided Hessian, Rademacher) identifies the `V₀`-part for absolutely continuous `μ`, giving
  `MarkedFirstOrderIneq`.
* `markedIneq_of_approx`: extension from a countable dense family to every compactly supported
  smooth field.  Copy-adapt of `EuclidLimFirst.firstOrderEq_of_approx` (file
  `RieszPoincare/Providers/EuclidLimFirst/Extend.lean`, sha256
  `18e70eeb2f75008cfd20ba434546a5a9d268335609a0ae4cc2e0c25d4855db00`): the defect `D` is now
  bounded by `L ∫|w| dμ` instead of being `0`; the final estimate adds `L ∫|u_m − v| ≤ Lε`.
* `pMarkedFirstOrder : PMarkedFirstOrderStmt`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PLimLog

open RieszPoincare.Providers.PFixedScale RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.WholeMain
open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail
  RieszPoincare.EuclidLimFirst

variable {d : ℕ}

/-- The drift of the perturbed well, from above. -/
lemma inner_pertWell_le_hiF {lam Lam C₀ L α : ℝ} {V₀ w : OneParticle d → ℝ}
    (hV₀ : SmoothWellClass d lam Lam C₀ V₀) (hw : SmoothBackground d L α w)
    (u : OneParticle d → OneParticle d) {t : ℝ} (ht : 0 < t) (x : OneParticle d) :
    ⟪u x, gradient (pertWell V₀ w) x⟫ ≤ hiF Lam V₀ u t x + L * ‖u x‖ := by
  rw [gradient_pertWell (hV₀.1.differentiable (by simp) x) (hw.1.differentiable (by simp) x),
    inner_sub_right]
  have h1 := inner_le_hiF hV₀.1 hV₀.2.1 u ht x
  have h2 := (abs_le.1 (abs_inner_gradient_background_le hw (u x) x)).1
  linarith

/-- The drift of the perturbed well, from below. -/
lemma loF_le_inner_pertWell {lam Lam C₀ L α : ℝ} {V₀ w : OneParticle d → ℝ}
    (hV₀ : SmoothWellClass d lam Lam C₀ V₀) (hw : SmoothBackground d L α w)
    (u : OneParticle d → OneParticle d) {t : ℝ} (ht : 0 < t) (x : OneParticle d) :
    loF Lam V₀ u t x - L * ‖u x‖ ≤ ⟪u x, gradient (pertWell V₀ w) x⟫ := by
  rw [gradient_pertWell (hV₀.1.differentiable (by simp) x) (hw.1.differentiable (by simp) x),
    inner_sub_right]
  have h1 := loF_le_inner hV₀.1 hV₀.2.1 u ht x
  have h2 := (abs_le.1 (abs_inner_gradient_background_le hw (u x) x)).2
  linarith

section Sandwich

variable {s b B lam Lam C₀ L α : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ} {β : ℝ}
  {V₀s ws : ℕ → OneParticle d → ℝ} {V₀ : OneParticle d → ℝ}
  {f : ∀ k, ParticleConfig d (N k) → ℝ} {t₀ C : ℝ}

/-- **Marked localized sandwich.** -/
theorem marked_sandwich
    (hset : LimData d s b B N βs β (fun k => pertWell (V₀s k) (ws k)) f t₀ C)
    (hV₀ : ∀ k, SmoothWellClass d lam Lam C₀ (V₀s k)) (hw : ∀ k, SmoothBackground d L α (ws k))
    (hVlim : TendstoLocallyUniformly V₀s V₀ atTop) (hVc : Continuous V₀)
    {Θ : Measure (ProbabilityMeasure (OneParticle d))} [IsProbabilityMeasure Θ]
    (hlaw : LawLimit (fun k => testLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k)) (f k)) Θ)
    {u : OneParticle d → OneParticle d} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ,
      ∫ x, (loF Lam V₀ u t x - L * ‖u x‖) ∂(μ : Measure (OneParticle d)) ≤
          Hval s b β u (μ : Measure (OneParticle d)) ∧
        Hval s b β u (μ : Measure (OneParticle d)) ≤
          ∫ x, (hiF Lam V₀ u t x + L * ‖u x‖) ∂(μ : Measure (OneParticle d)) := by
  have hucont := hu.continuous
  have hnc : HasCompactSupport fun x => L * ‖u x‖ := huc.norm.mul_left
  have hnC : Continuous fun x => L * ‖u x‖ := continuous_const.mul hucont.norm
  -- upper bound
  have hhiC : Continuous fun x => hiF Lam V₀ u t x + L * ‖u x‖ :=
    (continuous_hiF hVc hucont t).add hnC
  have hhiS : HasCompactSupport fun x => hiF Lam V₀ u t x + L * ‖u x‖ :=
    (hasCompactSupport_hiF huc t).add hnc
  have hhi : ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, 0 ≤ Kfun s b β u 1
      (fun x => hiF Lam V₀ u t x + L * ‖u x‖) (μ : Measure (OneParticle d)) := by
    obtain ⟨Cw, hCw⟩ := hhiC.bounded_above_of_compact_support hhiS
    refine ae_nonneg_of_lipTest (integrable_Kfun_lim hset hlaw hu huc 1 hhiC hhiS)
      fun Φ hΦ => ?_
    refine limit_ineq_lim hset hlaw hΦ hu huc (σ := 1) (by simp)
      (w := fun k x => hiF Lam (V₀s k) u t x + L * ‖u x‖)
      (fun k x => by simpa using inner_pertWell_le_hiF (hV₀ k) (hw k) u ht x)
      (fun k => (continuous_hiF (hV₀ k).1.continuous hucont t).add hnC) hhiC
      (Cw := Cw) (fun x => by rw [← Real.norm_eq_abs]; exact hCw x) (fun ε hε => ?_)
    filter_upwards [tendsto_unif_hiF (Lam := Lam) hVlim hucont huc ht hε] with k hk x
    simpa only [add_sub_add_right_eq_sub] using hk x
  -- lower bound
  have hloC : Continuous fun x => loF Lam V₀ u t x - L * ‖u x‖ :=
    (continuous_loF hVc hucont t).sub hnC
  have hloS : HasCompactSupport fun x => loF Lam V₀ u t x - L * ‖u x‖ :=
    (hasCompactSupport_loF huc t).sub hnc
  have hlo : ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, 0 ≤ Kfun s b β u (-1)
      (fun x => loF Lam V₀ u t x - L * ‖u x‖) (μ : Measure (OneParticle d)) := by
    obtain ⟨Cw, hCw⟩ := hloC.bounded_above_of_compact_support hloS
    refine ae_nonneg_of_lipTest (integrable_Kfun_lim hset hlaw hu huc (-1) hloC hloS)
      fun Φ hΦ => ?_
    refine limit_ineq_lim hset hlaw hΦ hu huc (σ := -1) (by simp)
      (w := fun k x => loF Lam (V₀s k) u t x - L * ‖u x‖)
      (fun k x => by
        have := loF_le_inner_pertWell (hV₀ k) (hw k) u ht x
        simp only [neg_mul, one_mul, neg_le_neg_iff]; exact this)
      (fun k => (continuous_loF (hV₀ k).1.continuous hucont t).sub hnC) hloC
      (Cw := Cw) (fun x => by rw [← Real.norm_eq_abs]; exact hCw x) (fun ε hε => ?_)
    filter_upwards [tendsto_unif_loF (Lam := Lam) hVlim hucont huc ht hε] with k hk x
    simpa only [sub_sub_sub_cancel_right] using hk x
  filter_upwards [hhi, hlo] with μ h1 h2
  simp only [Kfun, Hval, one_mul, neg_mul, Left.nonneg_neg_iff, sub_nonpos, sub_nonneg] at h1 h2 ⊢
  exact ⟨h2, h1⟩

end Sandwich

/-- **Identification of the `V₀`-drift** (one-sided Hessian, audited `tendsto_integral_quot`):
the marked sandwich at all `t = 1/(m+1)` gives the marked first-order inequality. -/
lemma markedIneq_of_sandwich {lam Lam C₀ L : ℝ} {V₀s : ℕ → OneParticle d → ℝ}
    {V₀ : OneParticle d → ℝ} (hW : WellSeq lam Lam C₀ V₀s V₀) {s b β : ℝ}
    {μ : Measure (OneParticle d)} [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    {u : OneParticle d → OneParticle d} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (h : ∀ m : ℕ, ∫ x, (loF Lam V₀ u (1 / ((m : ℝ) + 1)) x - L * ‖u x‖) ∂μ ≤ Hval s b β u μ ∧
      Hval s b β u μ ≤ ∫ x, (hiF Lam V₀ u (1 / ((m : ℝ) + 1)) x + L * ‖u x‖) ∂μ) :
    MarkedFirstOrderIneq s b β L V₀ u μ := by
  have hVc : Continuous V₀ :=
    hW.2.2.2.2.2.2.2.continuous
      (Eventually.of_forall fun k => (hW.2.2.2.1 k).continuous).frequently
  obtain ⟨hlo, hhi⟩ := tendsto_integral_quot (Lam := Lam) hW hac hu huc
  obtain ⟨M, hM⟩ := hu.continuous.bounded_above_of_compact_support huc
  have hnorm : Integrable (fun x => ‖u x‖) μ :=
    Integrable.of_bound hu.continuous.norm.aestronglyMeasurable M
      (Eventually.of_forall fun x => by rw [norm_norm]; exact hM x)
  have hloI : ∀ t, Integrable (loF Lam V₀ u t) μ := fun t => by
    obtain ⟨C, hC⟩ := (continuous_loF (Lam := Lam) hVc hu.continuous t).bounded_above_of_compact_support
      (hasCompactSupport_loF huc t)
    exact Integrable.of_bound (continuous_loF hVc hu.continuous t).aestronglyMeasurable C
      (Eventually.of_forall hC)
  have hhiI : ∀ t, Integrable (hiF Lam V₀ u t) μ := fun t => by
    obtain ⟨C, hC⟩ := (continuous_hiF (Lam := Lam) hVc hu.continuous t).bounded_above_of_compact_support
      (hasCompactSupport_hiF huc t)
    exact Integrable.of_bound (continuous_hiF hVc hu.continuous t).aestronglyMeasurable C
      (Eventually.of_forall hC)
  have h1 : ∀ m : ℕ, ∫ x, loF Lam V₀ u (1 / ((m : ℝ) + 1)) x ∂μ - L * ∫ x, ‖u x‖ ∂μ ≤
      Hval s b β u μ := fun m => by
    have := (h m).1
    rwa [integral_sub (hloI _) (hnorm.const_mul L), integral_const_mul] at this
  have h2 : ∀ m : ℕ, Hval s b β u μ ≤
      ∫ x, hiF Lam V₀ u (1 / ((m : ℝ) + 1)) x ∂μ + L * ∫ x, ‖u x‖ ∂μ := fun m => by
    have := (h m).2
    rwa [integral_add (hhiI _) (hnorm.const_mul L), integral_const_mul] at this
  have hA := le_of_tendsto' (hlo.sub_const (L * ∫ x, ‖u x‖ ∂μ)) h1
  have hB := ge_of_tendsto' (hhi.add_const (L * ∫ x, ‖u x‖ ∂μ)) h2
  unfold MarkedFirstOrderIneq
  have e : ∫ x, (divergence u x - ⟪u x, gradient V₀ x⟫) ∂μ -
      β / 2 * ∫ p, ⟪u p.1 - u p.2, gradient (rieszG s b) (p.1 - p.2)⟫ ∂(μ.prod μ) =
      Hval s b β u μ - ∫ x, ⟪u x, gradient V₀ x⟫ ∂μ := by
    rw [integral_sub (integrable_divergence hu huc μ)
      (integrable_inner_gradient hW μ hu.continuous huc)]
    unfold Hval PF pairForce
    ring
  rw [e, abs_le]
  constructor <;> linarith

/-- **Extension along uniform `C¹` approximation** (marked inequality). -/
theorem markedIneq_of_approx {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hW : WellSeq lam Lam C₀ Vs V) {s b β L : ℝ} (hs : 0 < s) (hb : 0 < b) (hL : 0 ≤ L)
    {μ : Measure (OneParticle d)} [IsProbabilityMeasure μ]
    (hE : β = 0 ∨ ∃ t, s ≤ t ∧ pairEnergy t μ < ⊤)
    {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    {R : ℝ} {u : ℕ → OneParticle d → OneParticle d}
    (hu : ∀ m, ContDiff ℝ ∞ (u m) ∧ HasCompactSupport (u m))
    (huR : ∀ m, tsupport (u m) ⊆ closedBall 0 R) (hvR : tsupport v ⊆ closedBall 0 R)
    (hconv : ∀ ε > 0, ∀ᶠ m in atTop, ∀ x, ‖u m x - v x‖ ≤ ε ∧
      ‖fderiv ℝ (u m) x - fderiv ℝ v x‖ ≤ ε)
    (hfo : ∀ m, MarkedFirstOrderIneq s b β L V (u m) μ) :
    MarkedFirstOrderIneq s b β L V v μ := by
  -- the defect
  set D : (OneParticle d → OneParticle d) → ℝ := fun w =>
    ∫ x, divergence w x ∂μ - ∫ x, ⟪w x, gradient V x⟫ ∂μ - β / 2 * PF s b w μ with hDdef
  have hFO : ∀ w, ContDiff ℝ ∞ w → HasCompactSupport w →
      (MarkedFirstOrderIneq s b β L V w μ ↔ |D w| ≤ L * ∫ x, ‖w x‖ ∂μ) := by
    intro w hw hwc
    unfold MarkedFirstOrderIneq
    rw [integral_sub (integrable_divergence hw hwc μ)
      (integrable_inner_gradient hW μ hw.continuous hwc)]
    simp only [hDdef, PF, pairForce]
  have hDu : ∀ m, |D (u m)| ≤ L * ∫ x, ‖u m x‖ ∂μ :=
    fun m => (hFO (u m) (hu m).1 (hu m).2).1 (hfo m)
  have hnI : ∀ w : OneParticle d → OneParticle d, Continuous w → HasCompactSupport w →
      Integrable (fun x => ‖w x‖) μ := fun w hw hwc => by
    obtain ⟨M, hM⟩ := hw.bounded_above_of_compact_support hwc
    exact Integrable.of_bound hw.norm.aestronglyMeasurable M
      (Eventually.of_forall fun x => by rw [norm_norm]; exact hM x)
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
  have hbound : ∀ ε > 0, |D v| ≤ L * ∫ x, ‖v x‖ ∂μ + (L + d + G + Kp) * ε := by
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
    have hnu : ∫ x, ‖u m x‖ ∂μ ≤ ∫ x, ‖v x‖ ∂μ + ε := by
      have hcomp : ∫ x, (‖v x‖ + ε) ∂μ = ∫ x, ‖v x‖ ∂μ + ε := by
        rw [integral_add (hnI v hv.continuous hvc) (integrable_const _), integral_const]; simp
      rw [← hcomp]
      refine integral_mono (hnI _ (hu m).1.continuous (hu m).2)
        ((hnI v hv.continuous hvc).add (integrable_const _)) fun x => ?_
      have := norm_add_le (u m x - v x) (v x)
      simp only [sub_add_cancel] at this
      linarith [(hm x).1]
    have e : D (u m) - D v = (∫ x, divergence (u m) x ∂μ - ∫ x, divergence v x ∂μ) -
        (∫ x, ⟪u m x, gradient V x⟫ ∂μ - ∫ x, ⟪v x, gradient V x⟫ ∂μ) -
        (β / 2 * PF s b (u m) μ - β / 2 * PF s b v μ) := by simp only [hDdef]; ring
    have hDD : |D (u m) - D v| ≤ (d + G + Kp) * ε := by
      rw [e]
      calc _ ≤ |∫ x, divergence (u m) x ∂μ - ∫ x, divergence v x ∂μ| +
            |∫ x, ⟪u m x, gradient V x⟫ ∂μ - ∫ x, ⟪v x, gradient V x⟫ ∂μ| +
            |β / 2 * PF s b (u m) μ - β / 2 * PF s b v μ| := by
            refine (abs_sub _ _).trans ?_
            gcongr
            exact abs_sub _ _
        _ ≤ d * ε + G * ε + Kp * ε := by gcongr
        _ = (d + G + Kp) * ε := by ring
    have h1 : |D v| ≤ |D (u m)| + |D (u m) - D v| := by
      have := abs_sub_abs_le_abs_sub (D v) (D (u m))
      rw [abs_sub_comm (D v) (D (u m))] at this
      linarith
    have h2 : L * ∫ x, ‖u m x‖ ∂μ ≤ L * ∫ x, ‖v x‖ ∂μ + L * ε := by
      have := mul_le_mul_of_nonneg_left hnu hL
      rwa [mul_add] at this
    calc |D v| ≤ |D (u m)| + |D (u m) - D v| := h1
      _ ≤ (L * ∫ x, ‖v x‖ ∂μ + L * ε) + (d + G + Kp) * ε := add_le_add ((hDu m).trans h2) hDD
      _ = L * ∫ x, ‖v x‖ ∂μ + (L + d + G + Kp) * ε := by ring
  have hC : 0 ≤ L + (d : ℝ) + G + Kp := by positivity
  rw [hFO v hv hvc]
  refine le_of_forall_pos_le_add fun η hη => ?_
  have := hbound (η / (L + (d : ℝ) + G + Kp + 1)) (by positivity)
  have h' : (L + (d : ℝ) + G + Kp) * (η / (L + (d : ℝ) + G + Kp + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith


/-- **Step (c2): `PMarkedFirstOrderStmt`** (L3532–L3538). -/
theorem pMarkedFirstOrder : PMarkedFirstOrderStmt := by
  intro d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f hset hmom σ hσ Θ hΘ hlaw
  obtain ⟨t₀, C, ht₀, htd, hm⟩ := hmom
  have hD := limData_of_pMacroSetting hset ht₀ htd hm hσ
  have hW := wellSeq_of_pMacroSetting hset
  have hs := LimData.s_pos hD
  have hb := LimData.b_pos hD
  have hβ0 := LimData.beta_nonneg hD
  have hst : s < t₀ := hD.2.2.2.2.2.2.2.2.2.2.1
  have ht₀p : 0 < t₀ := hs.trans hst
  have hL : 0 ≤ L := hset.1.2.1
  have hV₀ : ∀ k, SmoothWellClass d lam Lam C₀ (V₀s (σ k)) := fun k => (hset.2.2.2.2.1.1 _).1
  have hw : ∀ k, SmoothBackground d L α (ws (σ k)) := fun k => (hset.2.2.2.2.1.2.1 _).1
  have hVlim : TendstoLocallyUniformly (fun k => V₀s (σ k)) V₀ atTop := by
    intro u hu x
    obtain ⟨t, ht, h⟩ := hset.2.2.2.2.1.2.2 u hu x
    exact ⟨t, ht, hσ.tendsto_atTop.eventually h⟩
  have hVc : Continuous V₀ :=
    hW.2.2.2.2.2.2.2.continuous
      (Eventually.of_forall fun k => (hW.2.2.2.1 k).continuous).frequently
  have hlaw' : LawLimit (fun k => testLaw d (N (σ k)) s b (βs (σ k))
      (pertWell (V₀s (σ k)) (ws (σ k))) (f (σ k))) Θ := hlaw
  obtain ⟨𝒱, h𝒱c, h𝒱, h𝒱d⟩ := exists_countable_dense_fields (d := d)
  have hsand : ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, ∀ u ∈ 𝒱, ∀ m : ℕ,
      ∫ x, (loF Lam V₀ u (1 / ((m : ℝ) + 1)) x - L * ‖u x‖) ∂(μ : Measure (OneParticle d)) ≤
          Hval s b β u (μ : Measure (OneParticle d)) ∧
        Hval s b β u (μ : Measure (OneParticle d)) ≤
          ∫ x, (hiF Lam V₀ u (1 / ((m : ℝ) + 1)) x + L * ‖u x‖) ∂(μ : Measure (OneParticle d)) := by
    rw [ae_ball_iff h𝒱c]
    intro u hu
    rw [ae_all_iff]
    intro m
    exact marked_sandwich hD hV₀ hw hVlim hVc hlaw' (h𝒱 u hu).1 (h𝒱 u hu).2 (by positivity)
  have hE : ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ,
      β = 0 ∨ pairEnergy t₀ (μ : Measure (OneParticle d)) < ⊤ := by
    rcases hβ0.lt_or_eq with hβ | hβ
    · filter_upwards [ae_lt_top (measurable_pairEnergy ht₀p)
        (expected_pairEnergy_lt_top_lim hD hβ Θ hlaw').ne] with μ hμ
      exact Or.inr hμ
    · exact Eventually.of_forall fun μ => Or.inl hβ.symm
  filter_upwards [hsand, hE] with μ hμs hμE
  intro hμv v hv hvc
  have hu : ∀ u ∈ 𝒱, MarkedFirstOrderIneq s b β L V₀ u (μ : Measure (OneParticle d)) :=
    fun u hu => markedIneq_of_sandwich hW hμv (h𝒱 u hu).1 (h𝒱 u hu).2 (hμs u hu)
  obtain ⟨R0, hR0⟩ := hvc.isCompact.isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := exists_nat_ge R0
  have hvR : tsupport v ⊆ closedBall (0 : OneParticle d) R := fun x hx => by
    simpa using (hR0 x hx).trans hR
  obtain ⟨u, hu𝒱, huR, hconv⟩ := h𝒱d R v hv hvR
  have hE' : β = 0 ∨ ∃ t, s ≤ t ∧ pairEnergy t (μ : Measure (OneParticle d)) < ⊤ := by
    rcases hμE with h | h
    · exact Or.inl h
    · exact Or.inr ⟨t₀, hst.le, h⟩
  exact markedIneq_of_approx hW hs hb hL hE' hv hvc (fun m => h𝒱 _ (hu𝒱 m)) huR hvR hconv
    (fun m => hu _ (hu𝒱 m))


end RieszPoincare.Providers.PLimLog
