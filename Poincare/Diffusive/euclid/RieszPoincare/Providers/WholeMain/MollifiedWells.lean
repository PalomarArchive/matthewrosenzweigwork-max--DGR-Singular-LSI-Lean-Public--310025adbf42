import RieszPoincare.Providers.WholeMain.Interfaces
import RieszPoincare.Providers.Well.Semiconcave
import RieszPoincare.Providers.EuclidMacro.WellBounds
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Rademacher

set_option autoImplicit false

/-!
# `sec:closeeu#mollified-wells` (source L3370–L3385)

For a locally Lipschitz `V` with `D²V ≤ ΛI` in distributions and
`(x−x₀)·∇V(x) ≥ λ|x−x₀|² − C₀` a.e., the mollifications `V_ε = η_ε ⋆ V` (normed smooth bumps of
radius `ε = 1/(k+2) < 1`) are smooth, converge to `V` locally uniformly, satisfy `D²V_ε ≤ ΛI`, and
`(x−x₀)·∇V_ε(x) ≥ (λ/2)|x−x₀|² − (λ + C₀ + Λ)`.

Proof-route deviation (recorded): the source bounds `y·∇V(x−y)` by the linear gradient bound of
`eq:wellbounds`; here the supergradient inequality of the semiconcave `V`
(`le_add_inner_gradient_of_hessian`) gives `y·∇V(x−y) ≥ V(x) − V(x−y) − Λ|y|²/2`, and the
symmetric second-difference bound gives `V(x) − V_ε(x) ≥ −Λ/2`; so no gradient bound for the
locally Lipschitz `V` is needed.  `D²V_ε ≤ ΛI` follows from the second-difference bound
(`second_diff_le_of_hessian`), which passes to averages of translates, and concavity along lines.
`∇V_ε = η_ε ⋆ ∇V` (a.e. gradient) is proved by dominated convergence of difference quotients
(Rademacher for the locally Lipschitz `V`).
-/

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace ContDiff ENNReal NNReal Convolution

namespace RieszPoincare.Providers.WholeMain

open RieszPoincare.Providers.Well

variable {d : ℕ}

/-! ### Smooth functions: Hessian from second differences -/

theorem hessian_le_of_second_diff {W : OneParticle d → ℝ} (hW : ContDiff ℝ ∞ W) {Lam : ℝ}
    (h2 : ∀ x h, W (x + h) + W (x - h) - 2 * W x ≤ Lam * ‖h‖ ^ 2) (x u : OneParticle d) :
    fderiv ℝ (fderiv ℝ W) x u u ≤ Lam * ‖u‖ ^ 2 := by
  set c := Lam * ‖u‖ ^ 2 with hc
  set g : ℝ → ℝ := fun t => W (x + t • u) - c / 2 * (t * t) with hg
  have hgc : Continuous g := by
    have := hW.continuous
    rw [hg]; fun_prop
  have hconc : ConcaveOn ℝ univ g := by
    refine concaveOn_univ_of_midpoint_real hgc fun t h => ?_
    have h1 := h2 (x + t • u) (h • u)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    have e1 : x + (t + h) • u = x + t • u + h • u := by rw [add_smul]; abel
    have e2 : x + (t - h) • u = x + t • u - h • u := by rw [sub_smul]; abel
    simp only [hg, e1, e2]
    nlinarith
  have hd1 : ∀ t, HasDerivAt g (fderiv ℝ W (x + t • u) u - c * t) t := by
    intro t
    have h1 := RieszPoincare.EuclidMacro.hasDerivAt_line hW x u t
    have h2' : HasDerivAt (fun t : ℝ => c / 2 * (t * t)) (c * t) t := by
      have := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (c / 2)
      exact this.congr_deriv (by ring)
    exact h1.sub h2'
  have hd2 : HasDerivAt (fun t => fderiv ℝ W (x + t • u) u - c * t)
      (fderiv ℝ (fderiv ℝ W) x u u - c) 0 := by
    have h0 := RieszPoincare.EuclidMacro.hasDerivAt_line_fderiv hW x u 0
    rw [zero_smul, add_zero] at h0
    exact (h0.sub ((hasDerivAt_id' (0 : ℝ)).const_mul c)).congr_deriv (by ring)
  have hanti : ∀ t : ℝ, 0 < t →
      fderiv ℝ W (x + t • u) u - c * t ≤ fderiv ℝ W (x + (0 : ℝ) • u) u - c * 0 := by
    intro t ht
    have h1 := hconc.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ t) ht (hd1 t)
    have h2 := hconc.slope_le_of_hasDerivAt (mem_univ 0) (mem_univ t) ht (hd1 0)
    linarith
  have hlim := hd2.tendsto_slope_zero_right
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • ((fderiv ℝ W (x + (0 + t) • u) u - c * (0 + t)) -
      (fderiv ℝ W (x + (0 : ℝ) • u) u - c * 0)) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_eq_mul, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (le_of_lt ht))
      (by linarith [hanti t ht])
  have := le_of_tendsto hlim hle
  linarith

/-! ### Mollification -/

section Mollify

variable (φ : ContDiffBump (0 : OneParticle d))

/-- `η ⋆ V` for the normed bump `η = φ.normed volume`. -/
noncomputable def moll (V : OneParticle d → ℝ) : OneParticle d → ℝ :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V

theorem moll_apply (V : OneParticle d → ℝ) (x : OneParticle d) :
    moll φ V x = ∫ t, φ.normed volume t * V (x - t) := by
  simp [moll, convolution_def]

theorem normed_eq_zero_of_le {t : OneParticle d} (ht : φ.rOut ≤ ‖t‖) :
    φ.normed volume t = 0 := by
  by_contra h
  have hm : t ∈ Function.support (φ.normed volume) := h
  rw [φ.support_normed_eq, mem_ball, dist_zero_right] at hm
  linarith

theorem integrable_normed_mul {F : OneParticle d → ℝ} (hF : Continuous F) :
    Integrable fun t => φ.normed volume t * F t :=
  (φ.continuous_normed.mul hF).integrable_of_hasCompactSupport
    φ.hasCompactSupport_normed.mul_right

theorem contDiff_moll {V : OneParticle d → ℝ} (hV : Continuous V) :
    ContDiff ℝ ∞ (moll φ V) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.contDiff_normed hV.locallyIntegrable

/-- Second differences pass to the mollification. -/
theorem moll_second_diff {V : OneParticle d → ℝ} (hV : Continuous V) {Lam : ℝ}
    (h2 : ∀ x h, V (x + h) + V (x - h) - 2 * V x ≤ Lam * ‖h‖ ^ 2) (x h : OneParticle d) :
    moll φ V (x + h) + moll φ V (x - h) - 2 * moll φ V x ≤ Lam * ‖h‖ ^ 2 := by
  simp only [moll_apply]
  have i1 := integrable_normed_mul φ (F := fun t => V (x + h - t)) (by fun_prop)
  have i2 := integrable_normed_mul φ (F := fun t => V (x - h - t)) (by fun_prop)
  have i3 := integrable_normed_mul φ (F := fun t => V (x - t)) (by fun_prop)
  have i12 : Integrable fun t => φ.normed volume t * V (x + h - t) +
      φ.normed volume t * V (x - h - t) := i1.add i2
  have i3' : Integrable fun t => 2 * (φ.normed volume t * V (x - t)) := i3.const_mul 2
  have e : (∫ t, φ.normed volume t * V (x + h - t)) + (∫ t, φ.normed volume t * V (x - h - t)) -
      2 * ∫ t, φ.normed volume t * V (x - t) =
      ∫ t, (φ.normed volume t * V (x + h - t) + φ.normed volume t * V (x - h - t)) -
        2 * (φ.normed volume t * V (x - t)) := by
    rw [integral_sub i12 i3', integral_add i1 i2, integral_const_mul]
  rw [e]
  calc ∫ t, (φ.normed volume t * V (x + h - t) + φ.normed volume t * V (x - h - t)) -
        2 * (φ.normed volume t * V (x - t))
      ≤ ∫ t, φ.normed volume t * (Lam * ‖h‖ ^ 2) := by
        refine integral_mono (i12.sub i3')
          ((φ.continuous_normed.mul continuous_const).integrable_of_hasCompactSupport
            φ.hasCompactSupport_normed.mul_right) fun t => ?_
        have hb := h2 (x - t) h
        have e1 : x - t + h = x + h - t := by abel
        have e2 : x - t - h = x - h - t := by abel
        rw [e1, e2] at hb
        have h0 := φ.nonneg_normed (μ := volume) t
        dsimp only
        nlinarith
    _ = Lam * ‖h‖ ^ 2 := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- `V(x) − (η ⋆ V)(x) ≥ −Λ r²/2` for the symmetric bump of radius `r`. -/
theorem sub_moll_ge {V : OneParticle d → ℝ} (hV : Continuous V) {Lam : ℝ} (hLam : 0 ≤ Lam)
    (h2 : ∀ x h, V (x + h) + V (x - h) - 2 * V x ≤ Lam * ‖h‖ ^ 2) (x : OneParticle d) :
    -(Lam / 2 * φ.rOut ^ 2) ≤ V x - moll φ V x := by
  have hsym : ∫ t, φ.normed volume t * V (x + t) = ∫ t, φ.normed volume t * V (x - t) := by
    rw [← integral_neg_eq_self (fun t => φ.normed volume t * V (x + t))]
    congr 1; funext t
    rw [φ.normed_neg, sub_eq_add_neg]
  have i1 := integrable_normed_mul φ (F := fun t => V (x + t)) (by fun_prop)
  have i3 := integrable_normed_mul φ (F := fun t => V (x - t)) (by fun_prop)
  have i13 : Integrable fun t => φ.normed volume t * V (x + t) +
      φ.normed volume t * V (x - t) := i1.add i3
  have ic : Integrable fun t => 2 * (φ.normed volume t * V x) :=
    (integrable_normed_mul φ (F := fun _ => V x) continuous_const).const_mul 2
  have hbd : ∫ t, (φ.normed volume t * V (x + t) + φ.normed volume t * V (x - t)) -
      2 * (φ.normed volume t * V x) ≤ Lam * φ.rOut ^ 2 := by
    calc ∫ t, (φ.normed volume t * V (x + t) + φ.normed volume t * V (x - t)) -
          2 * (φ.normed volume t * V x)
        ≤ ∫ t, φ.normed volume t * (Lam * φ.rOut ^ 2) := by
          refine integral_mono (i13.sub ic)
            (integrable_normed_mul φ (F := fun _ => Lam * φ.rOut ^ 2) continuous_const) fun t => ?_
          have hb := h2 x t
          have h0 := φ.nonneg_normed (μ := volume) t
          dsimp only
          by_cases ht : φ.rOut ≤ ‖t‖
          · rw [normed_eq_zero_of_le φ ht]; simp
          · have : ‖t‖ ^ 2 ≤ φ.rOut ^ 2 := by
              have := norm_nonneg t
              nlinarith
            nlinarith [mul_le_mul_of_nonneg_left this hLam]
      _ = Lam * φ.rOut ^ 2 := by rw [integral_mul_const, φ.integral_normed, one_mul]
  rw [integral_sub i13 ic, integral_add i1 i3, integral_const_mul, integral_mul_const, φ.integral_normed, one_mul,
    hsym] at hbd
  rw [moll_apply]
  linarith

end Mollify

/-! ### Locally Lipschitz `V`: Lipschitz on balls, Rademacher -/

theorem exists_lipschitzOn_closedBall {V : OneParticle d → ℝ} (hV : LocallyLipschitz V) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L V (closedBall (0 : OneParticle d) R) :=
  (hV.locallyLipschitzOn).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)

theorem ae_differentiableAt_of_locallyLipschitz {V : OneParticle d → ℝ}
    (hV : LocallyLipschitz V) :
    ∀ᵐ x ∂(volume : Measure (OneParticle d)), DifferentiableAt ℝ V x := by
  have hn : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (OneParticle d)),
      x ∈ ball (0 : OneParticle d) n → DifferentiableWithinAt ℝ V (ball (0 : OneParticle d) n) x := by
    intro n
    obtain ⟨L, hL⟩ := exists_lipschitzOn_closedBall hV n
    exact LipschitzOnWith.ae_differentiableWithinAt_of_mem (hL.mono ball_subset_closedBall)
  filter_upwards [ae_all_iff.2 hn] with x hx
  obtain ⟨n, hn'⟩ := exists_nat_gt ‖x‖
  have hmem : x ∈ ball (0 : OneParticle d) n := by simpa using hn'
  exact (hx n hmem).differentiableAt (isOpen_ball.mem_nhds hmem)

/-! ### The gradient of the mollification -/

section Gradient

variable (φ : ContDiffBump (0 : OneParticle d))

/-- `D(η ⋆ V)(x) w = ∫ η(t) DV(x−t) w dt` for locally Lipschitz `V` (a.e. derivative). -/
theorem fderiv_moll_apply {V : OneParticle d → ℝ} (hV : LocallyLipschitz V)
    (x w : OneParticle d) :
    fderiv ℝ (moll φ V) x w = ∫ t, φ.normed volume t * fderiv ℝ V (x - t) w := by
  have hVc := hV.continuous
  obtain ⟨L, hL⟩ := exists_lipschitzOn_closedBall hV (‖x‖ + ‖w‖ + φ.rOut + 1)
  -- the derivative along the line, as a limit of difference quotients
  have hW : HasDerivAt (fun s : ℝ => moll φ V (x + s • w)) (fderiv ℝ (moll φ V) x w) 0 := by
    have := RieszPoincare.EuclidMacro.hasDerivAt_line (contDiff_moll φ hVc) x w 0
    simpa using this
  have h1 := hW.tendsto_slope_zero
  -- the same limit by dominated convergence
  have hq : ∀ s : ℝ, s⁻¹ • (moll φ V (x + (0 + s) • w) - moll φ V (x + (0 : ℝ) • w)) =
      ∫ t, φ.normed volume t * (s⁻¹ * (V (x + s • w - t) - V (x - t))) := by
    intro s
    simp only [zero_add, zero_smul, add_zero, moll_apply, smul_eq_mul]
    rw [← integral_sub (integrable_normed_mul φ (F := fun t => V (x + s • w - t)) (by fun_prop))
      (integrable_normed_mul φ (F := fun t => V (x - t)) (by fun_prop)),
      ← integral_const_mul]
    congr 1; funext t; ring
  have hdiff := ae_differentiableAt_of_locallyLipschitz hV
  have hdiff' : ∀ᵐ t ∂(volume : Measure (OneParticle d)), DifferentiableAt ℝ V (x - t) :=
    (Measure.measurePreserving_sub_left (volume : Measure (OneParticle d)) x).quasiMeasurePreserving.ae
      hdiff
  have h2 : Tendsto (fun s : ℝ =>
      ∫ t, φ.normed volume t * (s⁻¹ * (V (x + s • w - t) - V (x - t)))) (𝓝[≠] 0)
      (𝓝 (∫ t, φ.normed volume t * fderiv ℝ V (x - t) w)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => φ.normed volume t * (L * ‖w‖)) ?_ ?_
      (integrable_normed_mul φ (F := fun _ => (L : ℝ) * ‖w‖) continuous_const) ?_
    · refine Eventually.of_forall fun s => ?_
      exact (φ.continuous_normed.mul (continuous_const.mul
        ((hVc.comp (continuous_const.sub continuous_id)).sub
          (hVc.comp (continuous_const.sub continuous_id))))).aestronglyMeasurable
    · have hs1 : ∀ᶠ s : ℝ in 𝓝[≠] 0, |s| ≤ 1 := by
        have : ∀ᶠ s : ℝ in 𝓝 0, |s| ≤ 1 := by
          have := (continuous_abs.tendsto (0 : ℝ)).eventually (Iic_mem_nhds (by simp : |(0:ℝ)| < 1))
          simpa using this
        exact nhdsWithin_le_nhds this
      filter_upwards [hs1, self_mem_nhdsWithin] with s hs hs0
      refine Eventually.of_forall fun t => ?_
      have h0 := φ.nonneg_normed (μ := volume) t
      by_cases ht : φ.rOut ≤ ‖t‖
      · rw [normed_eq_zero_of_le φ ht]; simp
      · push Not at ht
        have hm1 : x + s • w - t ∈ closedBall (0 : OneParticle d) (‖x‖ + ‖w‖ + φ.rOut + 1) := by
          rw [mem_closedBall, dist_zero_right]
          calc ‖x + s • w - t‖ ≤ ‖x‖ + ‖s • w‖ + ‖t‖ := by
                exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
            _ ≤ ‖x‖ + ‖w‖ + φ.rOut + 1 := by
                rw [norm_smul, Real.norm_eq_abs]
                have : |s| * ‖w‖ ≤ ‖w‖ := by
                  have := norm_nonneg w; nlinarith
                linarith
        have hm2 : x - t ∈ closedBall (0 : OneParticle d) (‖x‖ + ‖w‖ + φ.rOut + 1) := by
          rw [mem_closedBall, dist_zero_right]
          calc ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le _ _
            _ ≤ ‖x‖ + ‖w‖ + φ.rOut + 1 := by linarith [norm_nonneg w]
        have hlip := hL.dist_le_mul _ hm1 _ hm2
        rw [Real.dist_eq] at hlip
        have hdist : dist (x + s • w - t) (x - t) = |s| * ‖w‖ := by
          rw [dist_eq_norm]
          have : x + s • w - t - (x - t) = s • w := by abel
          rw [this, norm_smul, Real.norm_eq_abs]
        rw [hdist] at hlip
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0, norm_mul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_inv]
        refine mul_le_mul_of_nonneg_left ?_ h0
        have hs' : 0 < |s| := abs_pos.2 hs0
        rw [inv_mul_le_iff₀ hs']
        nlinarith
    · filter_upwards [hdiff'] with t ht
      refine Tendsto.const_mul _ ?_
      have hline : HasDerivAt (fun s : ℝ => V (x - t + s • w)) (fderiv ℝ V (x - t) w) 0 := by
        have hl : HasDerivAt (fun s : ℝ => x - t + s • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (x - t)
        have hx0 : HasFDerivAt V (fderiv ℝ V (x - t)) (x - t + (0 : ℝ) • w) := by
          simpa using ht.hasFDerivAt
        exact hx0.comp_hasDerivAt (0 : ℝ) hl
      have := hline.tendsto_slope_zero
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at this
      refine this.congr fun s => ?_
      congr 2
      abel_nf
  have h1' : Tendsto (fun s : ℝ =>
      ∫ t, φ.normed volume t * (s⁻¹ * (V (x + s • w - t) - V (x - t)))) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (moll φ V) x w)) := h1.congr hq
  exact tendsto_nhds_unique h1' h2

end Gradient

/-! ### The node -/

/-- The mollifier of radius `1/(k+2)`. -/
noncomputable def mollBump (k : ℕ) : ContDiffBump (0 : OneParticle d) where
  rIn := 1 / (2 * (k + 2))
  rOut := 1 / (k + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem mollBump_rOut_le (k : ℕ) : (mollBump (d := d) k).rOut ≤ 1 := by
  simp only [mollBump]
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

theorem tendsto_mollBump_rOut :
    Tendsto (fun k : ℕ => (mollBump (d := d) k).rOut) atTop (𝓝 0) := by
  simp only [mollBump]
  have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) this
  apply one_div_le_one_div_of_le (by positivity)
  linarith

theorem tendstoLocallyUniformly_moll {V : OneParticle d → ℝ} (hV : Continuous V) :
    TendstoLocallyUniformly (fun k => moll (mollBump (d := d) k) V) V atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hK1 : IsCompact (cthickening 1 K) := hK.cthickening
  obtain ⟨ρ, hρ, hUC⟩ := Metric.uniformContinuousOn_iff.1
    (hK1.uniformContinuousOn_of_continuous hV.continuousOn) (δ / 2) (half_pos hδ)
  have hev : ∀ᶠ k in atTop, (mollBump (d := d) k).rOut < min ρ 1 :=
    (tendsto_order.1 tendsto_mollBump_rOut).2 _ (lt_min hρ one_pos)
  filter_upwards [hev] with k hk x hx
  have hxK : x ∈ cthickening 1 K := self_subset_cthickening K hx
  have hle := (mollBump (d := d) k).dist_normed_convolution_le
    (μ := volume) hV.aestronglyMeasurable (x₀ := x) (ε := δ / 2) fun y hy => by
      have hy' : dist y x < min ρ 1 := lt_trans (mem_ball.1 hy) hk
      have hyK : y ∈ cthickening 1 K := by
        refine mem_cthickening_of_dist_le y x 1 K hx ?_
        exact (lt_of_lt_of_le hy' (min_le_right _ _)).le
      exact (hUC y hyK x hxK (lt_of_lt_of_le hy' (min_le_left _ _))).le
  rw [dist_comm]
  exact lt_of_le_of_lt hle (half_lt_self hδ)

/-- **Node `sec:closeeu#mollified-wells`** (L3370–L3385), with `C' = λ + C₀ + Λ`. -/
theorem mollifiedWells : MollifiedWellsStmt := by
  intro d lam Lam C₀ hlam hLam hC₀
  refine ⟨lam + C₀ + Lam, by positivity, ?_⟩
  intro V hV x₀ hHess hrad
  have hVc := hV.continuous
  have h2 : ∀ x h, V (x + h) + V (x - h) - 2 * V x ≤ Lam * ‖h‖ ^ 2 :=
    fun x h => second_diff_le_of_hessian hVc hHess x h
  refine ⟨fun k => moll (mollBump k) V, fun k => ?_, tendstoLocallyUniformly_moll hVc⟩
  set φ := mollBump (d := d) k with hφ
  have hr1 : φ.rOut ≤ 1 := mollBump_rOut_le k
  have hW := contDiff_moll φ hVc
  have hWt : ContDiff ℝ ∞ (fun y => moll φ V (y + x₀)) :=
    hW.comp (contDiff_id.add contDiff_const)
  refine ⟨hWt, ?_, ?_⟩
  · -- `D²V_ε ≤ ΛI`
    intro x u
    have hf : fderiv ℝ (fun y => moll φ V (y + x₀)) = fun y => fderiv ℝ (moll φ V) (y + x₀) :=
      funext fun y => fderiv_comp_add_right _
    have hff : fderiv ℝ (fderiv ℝ (fun y => moll φ V (y + x₀))) x =
        fderiv ℝ (fderiv ℝ (moll φ V)) (x + x₀) := by
      rw [hf]; exact fderiv_comp_add_right _
    rw [hff]
    exact hessian_le_of_second_diff hW (moll_second_diff φ hVc h2) (x + x₀) u
  · -- radial bound
    intro y
    set x := y + x₀ with hx
    have hgrad : gradient (fun y => moll φ V (y + x₀)) y = gradient (moll φ V) x := by
      simp only [gradient, fderiv_comp_add_right, hx]
    rw [hgrad, real_inner_comm, ← RieszPoincare.EuclidMacro.fderiv_apply_eq_inner_gradient,
      fderiv_moll_apply φ hV x y]
    have hyx : y = x - x₀ := by rw [hx]; abel
    -- a.e. pointwise lower bound for the integrand
    have hdiff := ae_differentiableAt_of_locallyLipschitz hV
    have hgood : ∀ᵐ z ∂(volume : Measure (OneParticle d)),
        DifferentiableAt ℝ V z ∧ lam * ‖z - x₀‖ ^ 2 - C₀ ≤ inner ℝ (z - x₀) (gradient V z) := by
      filter_upwards [hdiff, hrad] with z hz1 hz2 using ⟨hz1, hz2⟩
    have hgood' := (Measure.measurePreserving_sub_left (volume : Measure (OneParticle d)) x)
      |>.quasiMeasurePreserving.ae hgood
    set A := lam * (‖y‖ ^ 2 / 2 - 1) - C₀ - Lam / 2 with hA
    have hpt : ∀ᵐ t ∂(volume : Measure (OneParticle d)),
        φ.normed volume t * (A + (V x - V (x - t))) ≤
          φ.normed volume t * fderiv ℝ V (x - t) y := by
      filter_upwards [hgood'] with t ht
      obtain ⟨hdt, hrt⟩ := ht
      have h0 := φ.nonneg_normed (μ := volume) t
      by_cases htr : φ.rOut ≤ ‖t‖
      · rw [normed_eq_zero_of_le φ htr]; simp
      push Not at htr
      refine mul_le_mul_of_nonneg_left ?_ h0
      have ht1 : ‖t‖ ≤ 1 := (le_of_lt htr).trans hr1
      -- supergradient at `x − t`
      have hsup := le_add_inner_gradient_of_hessian hV hHess hdt x
      have e1 : x - (x - t) = t := by abel
      rw [e1] at hsup
      -- split `y = (x − t − x₀) + t`
      have hsplit : fderiv ℝ V (x - t) y =
          inner ℝ (x - t - x₀) (gradient V (x - t)) + inner ℝ (gradient V (x - t)) t := by
        rw [RieszPoincare.EuclidMacro.fderiv_apply_eq_inner_gradient,
          ← real_inner_comm (x - t - x₀) (gradient V (x - t)), ← inner_add_right]
        congr 1
        rw [hyx]; abel
      rw [hsplit]
      -- `‖x − t − x₀‖² ≥ ‖y‖²/2 − ‖t‖²`
      have hn : ‖y‖ ^ 2 / 2 - ‖t‖ ^ 2 ≤ ‖x - t - x₀‖ ^ 2 := by
        have e2 : y = (x - t - x₀) + t := by rw [hyx]; abel
        have := norm_add_le (x - t - x₀) t
        rw [← e2] at this
        have h3 := norm_nonneg (x - t - x₀)
        have h4 := norm_nonneg t
        have h5 := norm_nonneg y
        nlinarith [sq_nonneg (‖x - t - x₀‖ - ‖t‖)]
      have ht2 : ‖t‖ ^ 2 ≤ 1 := by
        have := norm_nonneg t
        nlinarith
      have hl1 : lam * (‖y‖ ^ 2 / 2 - 1) ≤ lam * ‖x - t - x₀‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hlam.le
        linarith
      have hl2 : Lam / 2 * ‖t‖ ^ 2 ≤ Lam / 2 := by
        have := mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ Lam / 2)
        linarith
      rw [hA]
      linarith
    -- integrate
    have hiL : Integrable fun t => φ.normed volume t * (A + (V x - V (x - t))) :=
      integrable_normed_mul φ (F := fun t => A + (V x - V (x - t))) (by fun_prop)
    have hiR : Integrable fun t => φ.normed volume t * fderiv ℝ V (x - t) y := by
      obtain ⟨L, hL⟩ := exists_lipschitzOn_closedBall hV (‖x‖ + 2)
      refine (integrable_normed_mul φ (continuous_const : Continuous fun _ => (L : ℝ) * ‖y‖)).mono'
        ((φ.continuous_normed.measurable.mul ((measurable_fderiv_apply_const ℝ V y).comp
          (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      have h0 := φ.nonneg_normed (μ := volume) t
      by_cases htr : φ.rOut ≤ ‖t‖
      · rw [normed_eq_zero_of_le φ htr]; simp
      push Not at htr
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0]
      refine mul_le_mul_of_nonneg_left ?_ h0
      have hnhds : closedBall (0 : OneParticle d) (‖x‖ + 2) ∈ 𝓝 (x - t) := by
        refine closedBall_mem_nhds_of_mem ?_
        rw [mem_ball, dist_zero_right]
        calc ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le _ _
          _ < ‖x‖ + 2 := by linarith [(le_of_lt htr).trans hr1]
      have hfd := norm_fderiv_le_of_lipschitzOn ℝ hnhds hL
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hfd (norm_nonneg _))
    have hint := integral_mono_ae hiL hiR hpt
    have hLHS : ∫ t, φ.normed volume t * (A + (V x - V (x - t))) = A + V x - moll φ V x := by
      have e : ∀ t, φ.normed volume t * (A + (V x - V (x - t))) =
          φ.normed volume t * (A + V x) - φ.normed volume t * V (x - t) := fun t => by ring
      simp_rw [e]
      rw [integral_sub (integrable_normed_mul φ (F := fun _ => A + V x) continuous_const)
        (integrable_normed_mul φ (F := fun t => V (x - t)) (by fun_prop)),
        integral_mul_const, φ.integral_normed, one_mul, moll_apply]
    rw [hLHS] at hint
    have hsm := sub_moll_ge φ hVc hLam.le h2 x
    have hr2 : φ.rOut ^ 2 ≤ 1 := by
      have := φ.rOut_pos.le
      nlinarith
    have hsm' : -(Lam / 2) ≤ V x - moll φ V x := by
      have := mul_le_mul_of_nonneg_left hr2 (by positivity : (0 : ℝ) ≤ Lam / 2)
      linarith
    rw [hA] at hint
    have hgoal : lam / 2 * ‖y‖ ^ 2 - (lam + C₀ + Lam) ≤
        lam * (‖y‖ ^ 2 / 2 - 1) - C₀ - Lam / 2 + V x - moll φ V x := by
      linarith
    linarith

end RieszPoincare.Providers.WholeMain
