import RieszPoincare.Providers.EuclidLimFirst.Sandwich
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Identification of the well term (`pr:macroeu#gradient-mark-identification`, L2804–L2817)

The limit well `V` is locally Lipschitz (uniform gradient bounds of `eq:wellbounds`), hence
differentiable Lebesgue-a.e. (Rademacher, `LipschitzOnWith.ae_differentiableWithinAt_of_mem`).
At differentiability points the difference quotients `loF_t`, `hiF_t` converge to `v·∇V`, so
for `μ ≪ vol` the sandwich `∫ loF_t dμ ≤ H(μ) ≤ ∫ hiF_t dμ` (all `t = 1/(m+1)`) forces
`H(μ) = ∫ v·∇V dμ` (`hval_eq_of_sandwich`), which is `FirstOrderEq` (`firstOrderEq_of_hval`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal BoundedContinuousFunction

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail

variable {d : ℕ}

lemma norm_fderiv_eq_norm_gradient (W : OneParticle d → ℝ) (x : OneParticle d) :
    ‖fderiv ℝ W x‖ = ‖gradient W x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-- The limit well is Lipschitz on every ball, with the explicit constant `L⟨ρ⟩`. -/
lemma limitWell_lipschitz {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ}
    (hW : WellSeq lam Lam C₀ Vs V) {ρ : ℝ} {x y : OneParticle d} (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) :
    |V x - V y| ≤ wellGradConst lam Lam C₀ * Real.sqrt (1 + ρ ^ 2) * ‖x - y‖ := by
  obtain ⟨hlam, hLam, hC₀, hVs, hH, hrad, h0, hVlim⟩ := hW
  have hVc : Continuous V :=
    hVlim.continuous (Eventually.of_forall fun k => (hVs k).continuous).frequently
  have hpt : ∀ z, Tendsto (fun k => Vs k z) atTop (𝓝 (V z)) := fun z =>
    hVlim.tendsto_comp hVc.continuousAt tendsto_const_nhds
  have hk : ∀ k, |Vs k x - Vs k y| ≤ wellGradConst lam Lam C₀ * Real.sqrt (1 + ρ ^ 2) * ‖x - y‖ := by
    intro k
    have hd : ∀ z ∈ closedBall (0 : OneParticle d) ρ, DifferentiableAt ℝ (Vs k) z :=
      fun z _ => ((hVs k).differentiable (by simp)) z
    have hbd : ∀ z ∈ closedBall (0 : OneParticle d) ρ,
        ‖fderiv ℝ (Vs k) z‖ ≤ wellGradConst lam Lam C₀ * Real.sqrt (1 + ρ ^ 2) := by
      intro z hz
      rw [norm_fderiv_eq_norm_gradient]
      refine (norm_gradient_le (hVs k) hlam hLam hC₀ (hH k) (hrad k) (h0 k) z).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      unfold bracket
      refine Real.sqrt_le_sqrt ?_
      have : ‖z‖ ≤ ρ := by simpa using hz
      nlinarith [norm_nonneg z]
    have := (convex_closedBall (0 : OneParticle d) ρ).norm_image_sub_le_of_norm_fderiv_le hd hbd
      (by simpa using hy) (by simpa using hx)
    rwa [Real.norm_eq_abs] at this
  exact le_of_tendsto ((hpt x).sub (hpt y) |>.abs) (Eventually.of_forall hk)

lemma limitWell_lipschitzOnWith {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hW : WellSeq lam Lam C₀ Vs V) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    LipschitzOnWith (wellGradConst lam Lam C₀ * Real.sqrt (1 + ρ ^ 2)).toNNReal V
      (ball (0 : OneParticle d) ρ) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have hc : 0 ≤ wellGradConst lam Lam C₀ * Real.sqrt (1 + ρ ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.coe_toNNReal _ hc, Real.dist_eq, dist_eq_norm]
  exact limitWell_lipschitz hW (by simpa using (mem_ball.1 hx).le)
    (by simpa using (mem_ball.1 hy).le)

/-- Rademacher: the limit well is differentiable Lebesgue-a.e. -/
lemma limitWell_ae_differentiable {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hW : WellSeq lam Lam C₀ Vs V) :
    ∀ᵐ x ∂(volume : Measure (OneParticle d)), DifferentiableAt ℝ V x := by
  have h : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (OneParticle d)),
      x ∈ ball (0 : OneParticle d) n → DifferentiableAt ℝ V x := by
    intro n
    filter_upwards [(limitWell_lipschitzOnWith hW (Nat.cast_nonneg n)).ae_differentiableWithinAt_of_mem
      (μ := volume)] with x hx hxn
    exact (hx hxn).differentiableAt (isOpen_ball.mem_nhds hxn)
  filter_upwards [ae_all_iff.2 h] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by simpa using hn)

/-- Global bound on the (a.e.) gradient of the limit well. -/
lemma limitWell_norm_gradient_le {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hW : WellSeq lam Lam C₀ Vs V) (x : OneParticle d) :
    ‖gradient V x‖ ≤ wellGradConst lam Lam C₀ * Real.sqrt (1 + (‖x‖ + 1) ^ 2) := by
  have hc : 0 ≤ wellGradConst lam Lam C₀ * Real.sqrt (1 + (‖x‖ + 1) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← norm_fderiv_eq_norm_gradient]
  have hmem : ball (0 : OneParticle d) (‖x‖ + 1) ∈ 𝓝 x :=
    isOpen_ball.mem_nhds (by simp)
  have h := norm_fderiv_le_of_lipschitzOn ℝ (x₀ := x) hmem
    (limitWell_lipschitzOnWith hW (by positivity : (0 : ℝ) ≤ ‖x‖ + 1))
  rwa [Real.coe_toNNReal _ hc] at h

lemma measurable_gradient_V (V : OneParticle d → ℝ) : Measurable (gradient V) :=
  (InnerProductSpace.toDual ℝ (OneParticle d)).symm.continuous.measurable.comp
    (measurable_fderiv ℝ V)

/-- Uniform bound on the difference quotients for `0 < t ≤ 1`. -/
lemma abs_quot_le {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ}
    (hW : WellSeq lam Lam C₀ Vs V) {v : OneParticle d → OneParticle d} {R Mv : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ tsupport v, ‖x‖ ≤ R) (hMv : ∀ x, ‖v x‖ ≤ Mv) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (c : ℝ) (hc : c = 1 ∨ c = -1) (x : OneParticle d) :
    |(V (x + (c * t) • v x) - V x) / t| ≤
      wellGradConst lam Lam C₀ * Real.sqrt (1 + (R + Mv) ^ 2) * Mv := by
  have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv 0)
  have hL0 : 0 ≤ wellGradConst lam Lam C₀ * Real.sqrt (1 + (R + Mv) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases hx : x ∈ tsupport v
  · have hxR := hR x hx
    have hct : |c * t| ≤ 1 := by
      rcases hc with rfl | rfl <;> simp [abs_of_pos ht, ht1]
    have h1 : ‖x‖ ≤ R + Mv := by linarith
    have h2 : ‖x + (c * t) • v x‖ ≤ R + Mv := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul hct (hMv x) (norm_nonneg _) zero_le_one
      linarith
    have hl := limitWell_lipschitz hW h2 h1
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    calc |V (x + (c * t) • v x) - V x|
        ≤ wellGradConst lam Lam C₀ * Real.sqrt (1 + (R + Mv) ^ 2) *
            ‖x + (c * t) • v x - x‖ := hl
      _ = wellGradConst lam Lam C₀ * Real.sqrt (1 + (R + Mv) ^ 2) * (|c * t| * ‖v x‖) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ ≤ wellGradConst lam Lam C₀ * Real.sqrt (1 + (R + Mv) ^ 2) * (t * Mv) := by
          refine mul_le_mul_of_nonneg_left ?_ hL0
          rw [abs_mul, abs_of_pos ht]
          have : |c| = 1 := by rcases hc with rfl | rfl <;> simp
          rw [this, one_mul]
          exact mul_le_mul_of_nonneg_left (hMv x) ht.le
      _ = _ := by ring
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp only [smul_zero, add_zero, sub_self, zero_div, abs_zero]
    positivity

lemma hiF_eq_slope (Lam : ℝ) (V : OneParticle d → ℝ) (v : OneParticle d → OneParticle d)
    (x : OneParticle d) {τ : ℝ} (hτ : τ ≠ 0) :
    hiF Lam V v τ x = (-τ)⁻¹ * (V (x + (0 + -τ) • v x) - V (x + (0 : ℝ) • v x)) +
      Lam * τ * ‖v x‖ ^ 2 / 2 := by
  simp only [zero_add, zero_smul, add_zero, hiF]
  field_simp
  simp only [neg_smul, sub_eq_add_neg]
  ring

/-- `∫ loF_t dμ → ∫ v·∇V dμ` and `∫ hiF_t dμ → ∫ v·∇V dμ` along `t = 1/(m+1)`, for `μ ≪ vol`. -/
lemma tendsto_integral_quot {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hW : WellSeq lam Lam C₀ Vs V) {μ : Measure (OneParticle d)}
    [IsProbabilityMeasure μ] (hac : μ ≪ volume) {v : OneParticle d → OneParticle d}
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) :
    Tendsto (fun m : ℕ => ∫ x, loF Lam V v (1 / ((m : ℝ) + 1)) x ∂μ) atTop
        (𝓝 (∫ x, ⟪v x, gradient V x⟫ ∂μ)) ∧
      Tendsto (fun m : ℕ => ∫ x, hiF Lam V v (1 / ((m : ℝ) + 1)) x ∂μ) atTop
        (𝓝 (∫ x, ⟪v x, gradient V x⟫ ∂μ)) := by
  have hVc : Continuous V :=
    hW.2.2.2.2.2.2.2.continuous
      (Eventually.of_forall fun k => (hW.2.2.2.1 k).continuous).frequently
  obtain ⟨R0, hR0⟩ := hvc.isCompact.isBounded.exists_norm_le
  set R := max R0 0
  have hR : ∀ x ∈ tsupport v, ‖x‖ ≤ R := fun x hx => (hR0 x hx).trans (le_max_left _ _)
  obtain ⟨Mv, hMv⟩ := hv.continuous.bounded_above_of_compact_support hvc
  have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv 0)
  set K := wellGradConst lam Lam C₀ * Real.sqrt (1 + (R + Mv) ^ 2) * Mv + |Lam| * Mv ^ 2 / 2
  set t : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have ht : ∀ m, 0 < t m := fun m => by positivity
  have ht1 : ∀ m, t m ≤ 1 := fun m => by
    simp only [t]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hr0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hrR : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hr0, Eventually.of_forall ht⟩
  have hrL : Tendsto (fun m => -t m) atTop (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hr0.neg, Eventually.of_forall fun m => by
      simpa using ht m⟩
  have hsq : ∀ m x, |Lam * t m * ‖v x‖ ^ 2 / 2| ≤ |Lam| * Mv ^ 2 / 2 := by
    intro m x
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (ht m), abs_two, abs_of_nonneg (sq_nonneg ‖v x‖)]
    have h1 : ‖v x‖ ^ 2 ≤ Mv ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hMv x) 2
    have h2 : |Lam| * t m * ‖v x‖ ^ 2 ≤ |Lam| * 1 * Mv ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ht1 m) (abs_nonneg _)) h1 (sq_nonneg _)
        (by positivity)
    linarith
  have hdiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ V x := hac.ae_le (limitWell_ae_differentiable hW)
  have hderiv : ∀ x, DifferentiableAt ℝ V x →
      HasDerivAt (fun τ : ℝ => V (x + τ • v x)) ⟪v x, gradient V x⟫ 0 := by
    intro x hx
    have hl : HasDerivAt (fun τ : ℝ => x + τ • v x) (v x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v x)).const_add x
    have := hx.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    rwa [fderiv_apply_eq_inner_gradient, real_inner_comm] at this
  have hInt : Integrable (fun _ : OneParticle d => K) μ := integrable_const K
  constructor
  · refine tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun m => (continuous_loF hVc hv.continuous (t m)).aestronglyMeasurable) hInt
      (fun m => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs]
      unfold loF
      have h1 := abs_quot_le hW (le_max_right _ _) hR hMv (ht m) (ht1 m) 1 (Or.inl rfl) x
      rw [one_mul] at h1
      exact (abs_sub _ _).trans (add_le_add h1 (hsq m x))
    · filter_upwards [hdiff] with x hx
      have h := (hderiv x hx).tendsto_slope_zero_right.comp hrR
      have h2 : Tendsto (fun m => Lam * t m * ‖v x‖ ^ 2 / 2) atTop (𝓝 0) := by
        have := ((hr0.const_mul Lam).mul_const (‖v x‖ ^ 2)).div_const 2
        simpa using this
      have := h.sub h2
      rw [sub_zero] at this
      refine this.congr fun m => ?_
      simp only [Function.comp, zero_add, zero_smul, add_zero, smul_eq_mul, loF]
      ring
  · refine tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun m => (continuous_hiF hVc hv.continuous (t m)).aestronglyMeasurable) hInt
      (fun m => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs]
      unfold hiF
      have h1 := abs_quot_le hW (le_max_right _ _) hR hMv (ht m) (ht1 m) (-1) (Or.inr rfl) x
      have e : (V x - V (x - t m • v x)) / t m = -((V (x + (-1 * t m) • v x) - V x) / t m) := by
        rw [neg_one_mul, neg_smul, ← sub_eq_add_neg]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hsq m x))
      rw [abs_neg]; exact h1
    · filter_upwards [hdiff] with x hx
      have h := (hderiv x hx).tendsto_slope_zero_left.comp hrL
      have h2 : Tendsto (fun m => Lam * t m * ‖v x‖ ^ 2 / 2) atTop (𝓝 0) := by
        have := ((hr0.const_mul Lam).mul_const (‖v x‖ ^ 2)).div_const 2
        simpa using this
      have := h.add h2
      rw [add_zero] at this
      refine this.congr fun m => ?_
      simp only [Function.comp_apply, smul_eq_mul]
      exact (hiF_eq_slope Lam V v x (ht m).ne').symm

/-- The sandwich at all `t = 1/(m+1)` identifies `H(μ) = ∫ v·∇V dμ` when `μ ≪ vol`. -/
lemma hval_eq_of_sandwich {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hW : WellSeq lam Lam C₀ Vs V) {μ : Measure (OneParticle d)}
    [IsProbabilityMeasure μ] (hac : μ ≪ volume) {v : OneParticle d → OneParticle d}
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) {H : ℝ}
    (h : ∀ m : ℕ, ∫ x, loF Lam V v (1 / ((m : ℝ) + 1)) x ∂μ ≤ H ∧
      H ≤ ∫ x, hiF Lam V v (1 / ((m : ℝ) + 1)) x ∂μ) :
    H = ∫ x, ⟪v x, gradient V x⟫ ∂μ := by
  obtain ⟨hlo, hhi⟩ := tendsto_integral_quot (Lam := Lam) hW hac hv hvc
  exact le_antisymm (ge_of_tendsto' hhi fun m => (h m).2) (le_of_tendsto' hlo fun m => (h m).1)

/-- Integrability of the well term `v·∇V` against a probability measure. -/
lemma integrable_inner_gradient {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hW : WellSeq lam Lam C₀ Vs V) (μ : Measure (OneParticle d))
    [IsProbabilityMeasure μ] {v : OneParticle d → OneParticle d}
    (hv : Continuous v) (hvc : HasCompactSupport v) :
    Integrable (fun x => ⟪v x, gradient V x⟫) μ := by
  obtain ⟨R0, hR0⟩ := hvc.isCompact.isBounded.exists_norm_le
  set R := max R0 0
  obtain ⟨Mv, hMv⟩ := hv.bounded_above_of_compact_support hvc
  have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv 0)
  refine Integrable.of_bound (hv.measurable.inner (measurable_gradient_V V)).aestronglyMeasurable
    (Mv * (wellGradConst lam Lam C₀ * Real.sqrt (1 + (R + 1) ^ 2)))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ tsupport v
  · refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hMv x) ?_ (norm_nonneg _) hMv0)
    refine (limitWell_norm_gradient_le hW x).trans (mul_le_mul_of_nonneg_left ?_
      (Real.sqrt_nonneg _))
    refine Real.sqrt_le_sqrt ?_
    have : ‖x‖ ≤ R := (hR0 x hx).trans (le_max_left _ _)
    nlinarith [norm_nonneg x]
  · rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left, abs_zero]
    exact mul_nonneg hMv0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma integrable_divergence {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ] :
    Integrable (divergence v) μ := by
  obtain ⟨Dd, hDd⟩ := (continuous_divergence hv).bounded_above_of_compact_support
    (hasCompactSupport_divergence hvc)
  exact Integrable.of_bound (continuous_divergence hv).aestronglyMeasurable Dd
    (Eventually.of_forall hDd)

/-- `H(μ) = ∫ v·∇V dμ` is exactly `FirstOrderEq`. -/
lemma firstOrderEq_of_hval {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hW : WellSeq lam Lam C₀ Vs V) {s b β : ℝ}
    {μ : Measure (OneParticle d)} [IsProbabilityMeasure μ] {v : OneParticle d → OneParticle d}
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (h : Hval s b β v μ = ∫ x, ⟪v x, gradient V x⟫ ∂μ) : FirstOrderEq s b β V v μ := by
  unfold FirstOrderEq
  rw [integral_sub (integrable_divergence hv hvc μ)
    (integrable_inner_gradient hW μ hv.continuous hvc), ← h]
  unfold Hval PF pairForce
  ring

end RieszPoincare.EuclidLimFirst
