import RieszPoincare.Providers.EuclidPosCore.Steps

/-!
# `WellWeakStep`: the limit well has weak gradient `DV`

For each smooth well `V_k`, integration by parts gives `∫ ∂_w ψ V_k = −∫ ψ ∂_w V_k`; pass to the
limit by dominated convergence (`V_k → V` uniformly on `supp ψ`; `DV_k → DV` at every
differentiability point of `V`, a.e. by Rademacher, with `‖DV_k(x)‖ ≤ L⟨x⟩`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidMacro RieszPoincare.WholeTail RieszPoincare.EuclidMacroCore
  RieszPoincare.EuclidStationary

theorem wellWeakStep : WellWeakStep := by
  intro d lam Lam C₀ Vs V hW ψ hψ hψs w
  have hW' := hW
  obtain ⟨hlam, hLam, hC₀, hVs, hH, hrad, h0, hVlim⟩ := hW'
  have hVc := limitWell_continuous hW
  have hdψc : Continuous fun x => fderiv ℝ ψ x w :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψs : HasCompactSupport fun x => fderiv ℝ ψ x w :=
    (hψs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : OneParticle d →L[ℝ] ℝ => L w) (by simp)
  -- integration by parts for each smooth well
  have hk : ∀ k, ∫ x, fderiv ℝ ψ x w * Vs k x = -∫ x, ψ x * fderiv ℝ (Vs k) x w := by
    intro k
    have hVk := hVs k
    have hcd : Continuous fun x => fderiv ℝ (Vs k) x w :=
      (hVk.continuous_fderiv (by simp)).clm_apply continuous_const
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := Vs k)
      (g := ψ) (v := w)
      ((hcd.mul hψ.continuous).integrable_of_hasCompactSupport hψs.mul_left)
      ((hVk.continuous.mul hdψc).integrable_of_hasCompactSupport hdψs.mul_left)
      ((hVk.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hψs.mul_left)
      (fun x _ => (hVk.differentiable (by simp)).differentiableAt)
      (fun x _ => (hψ.differentiable (by simp)).differentiableAt)
    calc ∫ x, fderiv ℝ ψ x w * Vs k x = ∫ x, Vs k x * fderiv ℝ ψ x w := by
          congr 1; ext x; ring
      _ = -∫ x, fderiv ℝ (Vs k) x w * ψ x := h
      _ = -∫ x, ψ x * fderiv ℝ (Vs k) x w := by
          congr 1; congr 1; ext x; ring
  -- left side: uniform convergence on the support
  set K := tsupport ψ
  have hK : IsCompact K := hψs
  have hunif : TendstoUniformlyOn Vs V atTop K :=
    (tendstoLocallyUniformly_iff_forall_isCompact.1 hVlim) K hK
  have hev : ∀ᶠ k in atTop, ∀ x ∈ K, dist (V x) (Vs k x) < 1 :=
    (Metric.tendstoUniformlyOn_iff.1 hunif) 1 one_pos
  have hL : Tendsto (fun k => ∫ x, fderiv ℝ ψ x w * Vs k x) atTop
      (𝓝 (∫ x, fderiv ℝ ψ x w * V x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => |fderiv ℝ ψ x w| * (|V x| + 1)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun k =>
        (hdψc.mul (hVs k).continuous).aestronglyMeasurable
    · filter_upwards [hev] with k hk
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ K
      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have := hk x hx
        rw [Real.dist_eq] at this
        have h1 := abs_sub_abs_le_abs_sub (Vs k x) (V x)
        rw [abs_sub_comm (Vs k x)] at h1
        linarith
      · have h0' : fderiv ℝ ψ x = 0 := by
          by_contra hne
          exact hx (support_fderiv_subset (𝕜 := ℝ) hne)
        simp [h0']
    · exact ((hdψc.abs.mul (hVc.abs.add continuous_const)).integrable_of_hasCompactSupport
        (hdψs.norm.mul_right))
    · exact ae_of_all _ fun x =>
        tendsto_const_nhds.mul (wellSeq_tendsto hW x)
  -- right side: gradients converge a.e.
  obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψs
  set L := wellGradConst lam Lam C₀
  have hbrc : Continuous (bracket (d := d)) := by
    unfold bracket; fun_prop
  have hR : Tendsto (fun k => ∫ x, ψ x * fderiv ℝ (Vs k) x w) atTop
      (𝓝 (∫ x, ψ x * fderiv ℝ V x w)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => |ψ x| * (L * bracket x * ‖w‖)) ?_ ?_ ?_ ?_
    · exact fun k => (hψ.continuous.mul
        (((hVs k).continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable
    · exact ((hψ.continuous.abs.mul ((continuous_const.mul hbrc).mul continuous_const)
        ).integrable_of_hasCompactSupport (hψs.norm.mul_right))
    · intro k
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (Vs k) x).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (wellSeq_fderiv_le hW k x) (norm_nonneg _))
    · filter_upwards [limitWell_ae_differentiableAt hW] with x hx
      exact tendsto_const_nhds.mul
        (((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
          (limitWell_fderiv_tendsto hW hx))
  have hR' := hR.neg
  rw [← funext hk] at hR'
  exact tendsto_nhds_unique hL hR'

end RieszPoincare.EuclidPosCore
