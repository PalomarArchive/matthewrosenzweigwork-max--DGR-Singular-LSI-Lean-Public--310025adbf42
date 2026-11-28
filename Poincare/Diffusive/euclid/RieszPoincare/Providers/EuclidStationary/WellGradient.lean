import RieszPoincare.Providers.EuclidMacroCore.Interfaces
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Gradients of the limit well

For wells `Vs k → V` as in `WellSeq` (smooth, `D²V_k ≤ Λ`, `x·∇V_k ≥ λ|x|² − C₀`,
`V_k(0) = 0`, locally uniform convergence):

* `wellSeq_fderiv_le`: `‖DV_k(x)‖ ≤ L⟨x⟩` uniformly in `k` (`eq:wellbounds`);
* `limitWell_lipschitz`: `V` is `L(1+R)`-Lipschitz on `closedBall 0 R`;
* `limitWell_ae_differentiableAt`: `V` is differentiable a.e. (Rademacher);
* `limitWell_fderiv_tendsto`: at every differentiability point of `V`, `DV_k(x) → DV(x)`
  (source L2804–L2817, `pr:macroeu#gradient-mark-identification`: the closed supporting
  inequality `V(x+h) ≤ V(x) + a·h + Λ|h|²/2` forces `a = ∇V(x)`);
* `limitWell_fderiv_le`: `‖DV(x)‖ ≤ L⟨x⟩` for every `x` (the junk value `0` included).
-/

open MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.EuclidStationary

open RieszPoincare.EuclidMacro RieszPoincare.WholeTail RieszPoincare.EuclidMacroCore

variable {d : ℕ} {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ}

lemma norm_fderiv_eq_norm_gradient (f : OneParticle d → ℝ) (x : OneParticle d) :
    ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by
  unfold gradient
  exact ((InnerProductSpace.toDual ℝ (OneParticle d)).symm.norm_map _).symm

lemma bracket_le_one_add (x : OneParticle d) : bracket x ≤ 1 + ‖x‖ := by
  unfold bracket
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg x]

lemma bracket_nonneg' (x : OneParticle d) : 0 ≤ bracket x := Real.sqrt_nonneg _

lemma wellGradConst_nonneg (lam Lam C₀ : ℝ) : 0 ≤ wellGradConst lam Lam C₀ :=
  Real.sqrt_nonneg _

/-- Uniform gradient bound `‖DV_k(x)‖ ≤ L⟨x⟩`. -/
lemma wellSeq_fderiv_le (hW : WellSeq lam Lam C₀ Vs V) (k : ℕ) (x : OneParticle d) :
    ‖fderiv ℝ (Vs k) x‖ ≤ wellGradConst lam Lam C₀ * bracket x := by
  obtain ⟨hlam, hLam, hC₀, hVs, hH, hrad, h0, -⟩ := hW
  rw [norm_fderiv_eq_norm_gradient]
  exact norm_gradient_le (hVs k) hlam hLam hC₀ (hH k) (hrad k) (h0 k) x

lemma wellSeq_tendsto (hW : WellSeq lam Lam C₀ Vs V) (y : OneParticle d) :
    Tendsto (fun k => Vs k y) atTop (𝓝 (V y)) := by
  obtain ⟨-, -, -, hVs, -, -, -, hVlim⟩ := hW
  have hVc : Continuous V :=
    hVlim.continuous (Eventually.of_forall fun k => (hVs k).continuous).frequently
  exact hVlim.tendsto_comp hVc.continuousAt tendsto_const_nhds

lemma limitWell_continuous (hW : WellSeq lam Lam C₀ Vs V) : Continuous V := by
  obtain ⟨-, -, -, hVs, -, -, -, hVlim⟩ := hW
  exact hVlim.continuous (Eventually.of_forall fun k => (hVs k).continuous).frequently

/-- `V` is `L(1+R)`-Lipschitz on `closedBall 0 R`. -/
lemma limitWell_lipschitz (hW : WellSeq lam Lam C₀ Vs V) (R : ℝ) {x y : OneParticle d}
    (hx : x ∈ closedBall (0 : OneParticle d) R) (hy : y ∈ closedBall (0 : OneParticle d) R) :
    ‖V y - V x‖ ≤ wellGradConst lam Lam C₀ * (1 + R) * ‖y - x‖ := by
  have hk : ∀ k, ‖Vs k y - Vs k x‖ ≤ wellGradConst lam Lam C₀ * (1 + R) * ‖y - x‖ := by
    intro k
    have hdiff : ∀ z ∈ closedBall (0 : OneParticle d) R, DifferentiableAt ℝ (Vs k) z :=
      fun z _ => ((hW.2.2.2.1 k).differentiable (by simp)).differentiableAt
    refine (convex_closedBall (0 : OneParticle d) R).norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun z hz => ?_) hx hy
    refine (wellSeq_fderiv_le hW k z).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (wellGradConst_nonneg _ _ _)
    refine (bracket_le_one_add z).trans ?_
    have : ‖z‖ ≤ R := by simpa using hz
    linarith
  exact le_of_tendsto (((wellSeq_tendsto hW y).sub (wellSeq_tendsto hW x)).norm)
    (Eventually.of_forall hk)

/-- **Rademacher for the limit well**: `V` is differentiable almost everywhere. -/
lemma limitWell_ae_differentiableAt (hW : WellSeq lam Lam C₀ Vs V) :
    ∀ᵐ x ∂(volume : Measure (OneParticle d)), DifferentiableAt ℝ V x := by
  have hn : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (OneParticle d)),
      x ∈ ball (0 : OneParticle d) n → DifferentiableWithinAt ℝ V (ball (0 : OneParticle d) n) x := by
    intro n
    have hL : LipschitzOnWith (Real.toNNReal (wellGradConst lam Lam C₀ * (1 + n))) V
        (ball (0 : OneParticle d) n) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.coe_toNNReal _ (by
        have := wellGradConst_nonneg lam Lam C₀; positivity), dist_eq_norm, dist_eq_norm]
      have h := limitWell_lipschitz hW n (ball_subset_closedBall hy) (ball_subset_closedBall hx)
      simpa using h
    exact LipschitzOnWith.ae_differentiableWithinAt_of_mem hL
  filter_upwards [ae_all_iff.2 hn] with x hx
  obtain ⟨n, hn'⟩ := exists_nat_gt ‖x‖
  have hmem : x ∈ ball (0 : OneParticle d) n := by simpa using hn'
  exact (hx n hmem).differentiableAt (isOpen_ball.mem_nhds hmem)

/-- **Gradient convergence at differentiability points of the limit well.** -/
lemma limitWell_fderiv_tendsto (hW : WellSeq lam Lam C₀ Vs V) {x : OneParticle d}
    (hx : DifferentiableAt ℝ V x) :
    Tendsto (fun k => fderiv ℝ (Vs k) x) atTop (𝓝 (fderiv ℝ V x)) := by
  obtain ⟨hlam, hLam, hC₀, hVs, hH, hrad, h0, hVlim⟩ := hW
  set D := fderiv ℝ V x
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- differentiability remainder
  have hlo := hasFDerivAt_iff_isLittleO_nhds_zero.1 hx.hasFDerivAt
  have hev := hlo.def (by positivity : (0 : ℝ) < ε / 6)
  obtain ⟨δ, hδ, hδr⟩ := Metric.eventually_nhds_iff.1 hev
  set t := min (δ / 2) (ε / (6 * Lam)) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have htL : Lam * t ≤ ε / 6 := by
    have : t ≤ ε / (6 * Lam) := min_le_right _ _
    calc Lam * t ≤ Lam * (ε / (6 * Lam)) := mul_le_mul_of_nonneg_left this hLam.le
      _ = ε / 6 := by field_simp
  -- uniform convergence on `closedBall x t`
  have hU := (tendstoLocallyUniformly_iff_forall_isCompact.1 hVlim) _ (isCompact_closedBall x t)
  rw [Metric.tendstoUniformlyOn_iff] at hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hU (ε * t / 12) (by positivity))
  refine ⟨N, fun k hk => ?_⟩
  -- one-sided bound in every direction of length `≤ t`
  have hone : ∀ h : OneParticle d, ‖h‖ ≤ t → D h - fderiv ℝ (Vs k) x h ≤ ε / 2 * t := by
    intro h hh
    have hsc := le_add_fderiv_add_sq (hVs k) (hH k) x h
    have hr := hδr (show dist h 0 < δ by simpa using hh.trans_lt htδ)
    simp only [Real.norm_eq_abs] at hr
    have hxm : x ∈ closedBall x t := mem_closedBall_self ht0.le
    have hxh : x + h ∈ closedBall x t := by simpa [dist_eq_norm] using hh
    have u1 := hN k hk _ hxh
    have u2 := hN k hk _ hxm
    rw [Real.dist_eq] at u1 u2
    have a1 := (abs_lt.1 u1)
    have a2 := (abs_lt.1 u2)
    have ar := abs_le.1 hr
    have hsq : Lam / 2 * ‖h‖ ^ 2 ≤ ε / 12 * t := by
      have : ‖h‖ ^ 2 ≤ t * t := by nlinarith [norm_nonneg h]
      nlinarith
    have hhε : ε / 6 * ‖h‖ ≤ ε / 6 * t := mul_le_mul_of_nonneg_left hh (by positivity)
    nlinarith
  have hbound : ∀ u : OneParticle d, ‖(fderiv ℝ (Vs k) x - D) u‖ ≤ ε / 2 * ‖u‖ := by
    intro u
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    set c := t / ‖u‖
    have hc : 0 < c := by positivity
    have hnorm : ‖c • u‖ ≤ t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      simp only [c]
      rw [div_mul_cancel₀ _ hu0.ne']
    have hnorm' : ‖-(c • u)‖ ≤ t := by rwa [norm_neg]
    have p1 := hone _ hnorm
    have p2 := hone _ hnorm'
    simp only [map_smul, map_neg, smul_eq_mul] at p1 p2
    rw [ContinuousLinearMap.sub_apply, Real.norm_eq_abs, abs_le]
    have hct : c * ‖u‖ = t := by simp only [c]; rw [div_mul_cancel₀ _ hu0.ne']
    constructor
    · -- `-(ε/2)‖u‖ ≤ (A - D) u`
      by_contra hcon
      push Not at hcon
      have : c * (D u - fderiv ℝ (Vs k) x u) > c * (ε / 2 * ‖u‖) :=
        mul_lt_mul_of_pos_left (by linarith) hc
      nlinarith
    · by_contra hcon
      push Not at hcon
      have : c * (fderiv ℝ (Vs k) x u - D u) > c * (ε / 2 * ‖u‖) :=
        mul_lt_mul_of_pos_left (by linarith) hc
      nlinarith
  rw [dist_eq_norm]
  calc ‖fderiv ℝ (Vs k) x - D‖ ≤ ε / 2 :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) hbound
    _ < ε := by linarith

/-- `‖DV(x)‖ ≤ L⟨x⟩` at every point. -/
lemma limitWell_fderiv_le (hW : WellSeq lam Lam C₀ Vs V) (x : OneParticle d) :
    ‖fderiv ℝ V x‖ ≤ wellGradConst lam Lam C₀ * bracket x := by
  by_cases hx : DifferentiableAt ℝ V x
  · exact le_of_tendsto (limitWell_fderiv_tendsto hW hx).norm
      (Eventually.of_forall fun k => wellSeq_fderiv_le hW k x)
  · rw [fderiv_zero_of_not_differentiableAt hx, norm_zero]
    exact mul_nonneg (wellGradConst_nonneg _ _ _) (bracket_nonneg' x)

end RieszPoincare.EuclidStationary
