module

public import RieszPoincare.Providers.SmoothCase.MBPairDist.Conv

@[expose] public section

set_option autoImplicit false

/-!
# `K_ε` away from the singularity

For `|z̃| ≥ 2ε` the kernel `g` is smooth on the support of `ψ_ε(z̃ - ·)`, so integrating by parts
moves the derivative from the mollifier to the kernel:
`K_ε(z)·a = ∫ ψ_ε(y) DGk(z̃ - y) a dy` (`inner_Kv_large`).  Consequences: the bound
`|K_ε(z)·a| ≤ C |a| (|z̃|/2)^{-s-1}` (`Kv_large_bound`) and the pointwise limit
`K_ε(z)·a → DGk(z̃) a` as `ε → 0`, `z ≠ 0` (`tendsto_inner_Kv`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff RealInnerProductSpace ENNReal

namespace RieszPoincare.Providers.SmoothCase.MBPairDist

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase.MacroBnd
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

theorem integrable_of_continuousAt_ball {Y : Type*} [NormedAddCommGroup Y] {F : (E d) → Y}
    {r : ℝ} (hF : ∀ y : E d, ‖y‖ ≤ r → ContinuousAt F y) (h0 : ∀ y : E d, r < ‖y‖ → F y = 0) :
    Integrable F := by
  have hon : IntegrableOn F (closedBall (0 : E d) r) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) fun y hy =>
      (hF y (by simpa using hy)).continuousWithinAt
  refine hon.integrable_of_forall_notMem_eq_zero fun y hy => h0 y ?_
  simpa using hy

theorem norm_shortLift_sub_ge (z : UnitAddTorus (Fin d)) (y : E d) :
    ‖shortLift d z‖ - ‖y‖ ≤ ‖shortLift d (torusProj d (shortLift d z - y))‖ := by
  have h := norm_shortLift_add_le (torusProj d (shortLift d z - y)) (torusProj d y)
  rw [← torusProj_add, sub_add_cancel, torusProj_shortLift] at h
  have := norm_shortLift_proj_le y
  linarith

theorem moll_fderiv_eq_zero {ε : ℝ} (hε : 0 < ε) {y : E d} (hy : ε / 8 < ‖y‖) :
    fderiv ℝ (moll d ε) y = 0 := by
  have h : moll d ε =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact moll_eq_zero hε (le_of_lt hz)
  rw [h.fderiv_eq, fderiv_const_apply]

theorem tsupport_moll_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (moll d ε) ⊆ closedBall 0 (ε / 8) := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  by_contra h
  simp only [mem_closedBall, dist_zero_right, not_le] at h
  exact hy (moll_eq_zero hε h.le)

section K

variable {s a : ℝ}

theorem proj_ne_zero_of_large {ε : ℝ} {z : UnitAddTorus (Fin d)}
    (hz : 2 * ε ≤ ‖shortLift d z‖) (hε : 0 < ε) {y : E d} (hy : ‖y‖ ≤ ε) :
    torusProj d (shortLift d z - y) ≠ 0 := by
  intro h0
  have := norm_shortLift_sub_ge z y
  rw [h0, shortLift_eq_zero_iff.2 rfl, norm_zero] at this
  linarith

theorem contDiffAt_gk_sub (hsd : s < (d : ℝ)) {ε : ℝ} {z : UnitAddTorus (Fin d)}
    (hz : 2 * ε ≤ ‖shortLift d z‖) (hε : 0 < ε) {y : E d} (hy : ‖y‖ ≤ ε) :
    ContDiffAt ℝ ∞ (fun y => Gk d s a (shortLift d z - y)) y :=
  ContDiffAt.comp (g := Gk d s a) (f := fun y => shortLift d z - y) y
    (contDiffAt_gk hsd (proj_ne_zero_of_large hz hε hy)) (contDiffAt_const.sub contDiffAt_id)

theorem hasFDerivAt_gk_sub (hsd : s < (d : ℝ)) {ε : ℝ} {z : UnitAddTorus (Fin d)}
    (hz : 2 * ε ≤ ‖shortLift d z‖) (hε : 0 < ε) {y : E d} (hy : ‖y‖ ≤ ε) :
    HasFDerivAt (fun y => Gk d s a (shortLift d z - y))
      (-(fderiv ℝ (Gk d s a) (shortLift d z - y))) y := by
  have h1 := (differentiableAt_gk (a := a) hsd (proj_ne_zero_of_large hz hε hy)).hasFDerivAt
  have h2 := h1.comp y ((hasFDerivAt_id y).const_sub (shortLift d z))
  exact h2.congr_fderiv (by ext v; simp)

theorem inner_Kv_large (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {z : UnitAddTorus (Fin d)}
    (hz : 2 * ε ≤ ‖shortLift d z‖) (v : E d) :
    ⟪Kv d s a ε z, v⟫ = ∫ y, moll d ε y * fderiv ℝ (Gk d s a) (shortLift d z - y) v := by
  have hproj : ∀ y : E d, z - torusProj d y = torusProj d ((shortLift d z) - y) := fun y => by
    rw [torusProj_sub, torusProj_shortLift]
  have hε8 : ε / 8 ≤ ε := by linarith
  have hcont : ∀ y : E d, ‖y‖ ≤ ε → ContinuousAt (fun y => Gk d s a ((shortLift d z) - y)) y := fun y hy =>
    (contDiffAt_gk_sub hsd hz hε hy).continuousAt
  have hintF : Integrable (fun y => RieszKernel d s a 0 (z - torusProj d y) • gpsi d ε y) := by
    refine integrable_of_continuousAt_ball (r := ε) (fun y hy => ?_) (fun y hy => ?_)
    · simp only [hproj]
      exact (hcont y hy).smul (continuous_gpsi ε).continuousAt
    · rw [gpsi_eq_zero hε (by linarith), smul_zero]
  rw [Kv_euclid hd hs hsd ha hε hε1, real_inner_comm, ← integral_inner hintF]
  have hig : ∀ y : E d, ⟪v, gpsi d ε y⟫ = fderiv ℝ (moll d ε) y v := fun y => by
    rw [real_inner_comm, inner_gpsi]
  simp only [inner_smul_right, hig, hproj]
  -- integration by parts
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun y => Gk d s a ((shortLift d z) - y)) (g := moll d ε) (v := v)
    (?_ : Integrable (fun y => fderiv ℝ (fun y => Gk d s a ((shortLift d z) - y)) y v * moll d ε y))
    (?_ : Integrable (fun y => Gk d s a ((shortLift d z) - y) * fderiv ℝ (moll d ε) y v))
    (?_ : Integrable (fun y => Gk d s a ((shortLift d z) - y) * moll d ε y))
    (fun y hy => (hasFDerivAt_gk_sub hsd hz hε
      (by have := tsupport_moll_subset hε hy; simp at this; linarith)).differentiableAt)
    (fun y _ => (moll_contDiff ε).differentiable (by simp) y)
  · simp only [Gk] at hIBP ⊢
    rw [hIBP, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : ε / 8 < ‖y‖
    · simp [moll_eq_zero hε hy.le]
    · push Not at hy
      have := (hasFDerivAt_gk_sub (a := a) hsd hz hε (hy.trans hε8)).fderiv
      simp only [Gk] at this
      beta_reduce
      rw [this]
      simp only [neg_apply]
      ring
  · refine integrable_of_continuousAt_ball (r := ε) (fun y hy => ?_) (fun y hy => ?_)
    · exact (((contDiffAt_gk_sub hsd hz hε hy).continuousAt_fderiv (by simp)).clm_apply
        continuousAt_const).mul (moll_contDiff ε).continuous.continuousAt
    · simp [moll_eq_zero hε (by linarith : ε / 8 ≤ ‖y‖)]
  · refine integrable_of_continuousAt_ball (r := ε) (fun y hy => ?_) (fun y hy => ?_)
    · exact (hcont y hy).mul ((((moll_contDiff ε).continuous_fderiv (by simp)).clm_apply
        continuous_const).continuousAt)
    · simp [moll_fderiv_eq_zero hε (by linarith : ε / 8 < ‖y‖)]
  · refine integrable_of_continuousAt_ball (r := ε) (fun y hy => ?_) (fun y hy => ?_)
    · exact (hcont y hy).mul (moll_contDiff ε).continuous.continuousAt
    · simp [moll_eq_zero hε (by linarith : ε / 8 ≤ ‖y‖)]

theorem integrable_moll_mul_fderiv (hsd : s < (d : ℝ)) {ε : ℝ} (hε : 0 < ε)
    {z : UnitAddTorus (Fin d)} (hz : 2 * ε ≤ ‖shortLift d z‖) (v : E d) :
    Integrable (fun y => moll d ε y * fderiv ℝ (Gk d s a) (shortLift d z - y) v) := by
  refine integrable_of_continuousAt_ball (r := ε) (fun y hy => ?_) (fun y hy => ?_)
  · refine (moll_contDiff ε).continuous.continuousAt.mul ?_
    have h := (continuousAt_fderiv_gk (a := a) hsd (proj_ne_zero_of_large hz hε hy))
    exact ((h.comp (continuousAt_const.sub continuousAt_id)).clm_apply continuousAt_const)
  · simp [moll_eq_zero hε (by linarith : ε / 8 ≤ ‖y‖)]

theorem Kv_large_bound (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∀ z : UnitAddTorus (Fin d),
      2 * ε ≤ ‖shortLift d z‖ → ∀ v : E d,
        |⟪Kv d s a ε z, v⟫| ≤ ‖v‖ * (C * (‖shortLift d z‖ / 2) ^ (-(s + 1))) := by
  obtain ⟨C, hC0, hC⟩ := norm_fderiv_gk_le hd hs hsd ha
  refine ⟨C, hC0, fun ε hε hε1 z hz v => ?_⟩
  rw [inner_Kv_large hd hs hsd ha hε hε1 hz v]
  set B := ‖v‖ * (C * (‖shortLift d z‖ / 2) ^ (-(s + 1)))
  have hB : 0 ≤ B := by positivity
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((moll_integrable hε).mul_const B)
    (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, Real.norm_of_nonneg (moll_nonneg hε y)]
    by_cases hy : ε / 8 ≤ ‖y‖
    · rw [moll_eq_zero hε hy]; simp
    · push Not at hy
      refine mul_le_mul_of_nonneg_left ?_ (moll_nonneg hε y)
      have hy' : ‖y‖ ≤ ε := by linarith
      have hne := proj_ne_zero_of_large hz hε hy'
      have h1 := hC _ hne
      have hlow : ‖shortLift d z‖ / 2 ≤ ‖shortLift d (torusProj d (shortLift d z - y))‖ := by
        have := norm_shortLift_sub_ge z y; linarith
      have hpos : 0 < ‖shortLift d z‖ / 2 := by linarith
      have h2 : ‖shortLift d (torusProj d (shortLift d z - y))‖ ^ (-(s + 1)) ≤
          (‖shortLift d z‖ / 2) ^ (-(s + 1)) :=
        Real.rpow_le_rpow_of_nonpos hpos hlow (by linarith [s_pos hd hs])
      calc ‖fderiv ℝ (Gk d s a) (shortLift d z - y) v‖
          ≤ ‖fderiv ℝ (Gk d s a) (shortLift d z - y)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C * (‖shortLift d z‖ / 2) ^ (-(s + 1))) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hC0))
              (norm_nonneg _)
        _ = B := by ring
  · rw [integral_mul_const, moll_integral hε, one_mul]

theorem tendsto_inner_Kv (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1) (hε0 : Tendsto ε atTop (𝓝 0))
    {z : UnitAddTorus (Fin d)} (hz : z ≠ 0) (v : E d) :
    Tendsto (fun n => ⟪Kv d s a (ε n) z, v⟫) atTop
      (𝓝 (fderiv ℝ (Gk d s a) (shortLift d z) v)) := by
  set zt := shortLift d z
  have hzt : 0 < ‖zt‖ := norm_pos_iff.2 fun h => hz (shortLift_eq_zero_iff.1 h)
  have hpz : torusProj d zt ≠ 0 := by rw [torusProj_shortLift]; exact hz
  have hc := continuousAt_fderiv_gk (a := a) hsd hpz
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set δ' := δ / (2 * (‖v‖ + 1))
  have hδ' : 0 < δ' := by positivity
  obtain ⟨r, hr, hrc⟩ := Metric.continuousAt_iff.1 hc δ' hδ'
  have hev : ∀ᶠ n in atTop, ε n < min r (‖zt‖ / 2) :=
    hε0.eventually (gt_mem_nhds (lt_min hr (by linarith)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn => ?_⟩
  have hn' := hN n hn
  have hlarge : 2 * ε n ≤ ‖zt‖ := by linarith [min_le_right r (‖zt‖ / 2)]
  rw [inner_Kv_large hd hs hsd ha (hε n) (hε1 n) hlarge v, Real.dist_eq]
  have hconst : fderiv ℝ (Gk d s a) zt v = ∫ y, moll d (ε n) y * fderiv ℝ (Gk d s a) zt v := by
    rw [integral_mul_const, moll_integral (hε n), one_mul]
  rw [hconst, ← integral_sub (integrable_moll_mul_fderiv hsd (hε n) hlarge v)
    ((moll_integrable (hε n)).mul_const _)]
  rw [← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le ((moll_integrable (hε n)).mul_const
    (‖v‖ * δ')) (Eventually.of_forall fun y => ?_)) ?_
  · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (moll_nonneg (hε n) y)]
    by_cases hy : ε n / 8 ≤ ‖y‖
    · rw [moll_eq_zero (hε n) hy]; simp
    · push Not at hy
      refine mul_le_mul_of_nonneg_left ?_ (moll_nonneg (hε n) y)
      have hdist : dist (zt - y) zt < r := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        linarith [min_le_left r (‖zt‖ / 2)]
      have h1 := (hrc hdist).le
      rw [dist_eq_norm] at h1
      calc ‖fderiv ℝ (Gk d s a) (zt - y) v - fderiv ℝ (Gk d s a) zt v‖
          = ‖(fderiv ℝ (Gk d s a) (zt - y) - fderiv ℝ (Gk d s a) zt) v‖ := by
            rw [sub_apply]
        _ ≤ ‖fderiv ℝ (Gk d s a) (zt - y) - fderiv ℝ (Gk d s a) zt‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ δ' * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖v‖ * δ' := by ring
  · rw [integral_mul_const, moll_integral (hε n), one_mul]
    have : ‖v‖ * δ' = δ * (‖v‖ / (2 * (‖v‖ + 1))) := by simp only [δ']; ring
    rw [this]
    have h2 : ‖v‖ / (2 * (‖v‖ + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [norm_nonneg v]
    nlinarith

end K

end RieszPoincare.Providers.SmoothCase.MBPairDist
