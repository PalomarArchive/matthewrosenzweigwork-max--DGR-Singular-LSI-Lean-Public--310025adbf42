import RieszPoincare.Providers.EuclidPosCore.CubeWeak

/-!
# Chain rule for `log(ρ + ε)`

If `ρ ≥ 0` is integrable and has the weak directional derivative `k_w = ρ ⟪G, w⟫ ∈ L¹_loc`,
then for `ε > 0`, `∫ ∂_w ψ · log(ρ+ε) = −∫ ψ k_w/(ρ+ε)` (source L2840–L2843, the chain rule
`∇ log(ρ+ε) = ρG/(ρ+ε)`).

Proof: for `ρₙ = mollify n ρ` (smooth, `≥ 0`, `∂_w ρₙ = mollify n k_w`) integrate by parts;
pass to the limit using `‖ρₙ − ρ‖₁ → 0` (the logarithm is `1/ε`-Lipschitz on `[ε,∞)`),
`‖mollify n k' − k'‖₁ → 0` for the localisation `k'` of `k_w`, and `ρₙ → ρ` a.e.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidStationary

variable {d : ℕ}

lemma abs_log_add_sub_le {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) :
    |Real.log (a + ε) - Real.log (b + ε)| ≤ |a - b| / ε := by
  have hA : 0 < a + ε := by linarith
  have hB : 0 < b + ε := by linarith
  have h1 : Real.log (a + ε) - Real.log (b + ε) ≤ |a - b| / ε := by
    rw [← Real.log_div hA.ne' hB.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hA hB)).trans ?_
    rw [div_sub_one hB.ne', show a + ε - (b + ε) = a - b by ring]
    calc (a - b) / (b + ε) ≤ |a - b| / (b + ε) :=
          div_le_div_of_nonneg_right (le_abs_self _) hB.le
      _ ≤ |a - b| / ε := div_le_div_of_nonneg_left (abs_nonneg _) hε (by linarith)
  have h2 : Real.log (b + ε) - Real.log (a + ε) ≤ |b - a| / ε := by
    rw [← Real.log_div hB.ne' hA.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hB hA)).trans ?_
    rw [div_sub_one hA.ne', show b + ε - (a + ε) = b - a by ring]
    calc (b - a) / (a + ε) ≤ |b - a| / (a + ε) :=
          div_le_div_of_nonneg_right (le_abs_self _) hA.le
      _ ≤ |b - a| / ε := div_le_div_of_nonneg_left (abs_nonneg _) hε (by linarith)
  rw [abs_sub_comm b a] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

lemma abs_log_add_le {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |Real.log (a + ε)| ≤ |Real.log ε| + a := by
  have hA : 0 < a + ε := by linarith
  rcases le_or_gt 0 (Real.log (a + ε)) with h | h
  · rw [abs_of_nonneg h]
    have := Real.log_le_sub_one_of_pos hA
    have := abs_nonneg (Real.log ε)
    linarith
  · rw [abs_of_neg h]
    have hle : Real.log ε ≤ Real.log (a + ε) := Real.log_le_log hε (by linarith)
    have := neg_abs_le (Real.log ε)
    linarith

lemma locallyIntegrable_log_add {ρ : OneParticle d → ℝ} (hρm : Measurable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    LocallyIntegrable (fun x => Real.log (ρ x + ε)) volume := by
  have hb : LocallyIntegrable (fun x => |Real.log ε| + ρ x) volume :=
    (locallyIntegrable_const _).add hρi.locallyIntegrable
  refine hb.mono (hρm.add_const ε).log.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity [hρ0 x] :
    (0 : ℝ) ≤ |Real.log ε| + ρ x)]
  exact abs_log_add_le (hρ0 x) hε hε1

/-- **Chain rule for `log(ρ+ε)`.** -/
theorem weak_log_add {ρ k : OneParticle d → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρi : Integrable ρ) (hkm : AEStronglyMeasurable k volume)
    (hk : LocallyIntegrable k volume) (w : OneParticle d)
    (hweak : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, fderiv ℝ ψ x w * ρ x = -∫ x, ψ x * k x)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ψ : OneParticle d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) :
    ∫ x, fderiv ℝ ψ x w * Real.log (ρ x + ε) = -∫ x, ψ x * (k x / (ρ x + ε)) := by
  have hρl := hρi.locallyIntegrable
  set ρn : ℕ → OneParticle d → ℝ := fun n => mollify n ρ with hρn
  have hρn0 : ∀ n x, 0 ≤ ρn n x := fun n x => mollify_nonneg n hρ0 x
  have hρnc : ∀ n, ContDiff ℝ ∞ (ρn n) := fun n => contDiff_mollify n hρl
  have hρnd : ∀ n x, fderiv ℝ (ρn n) x w = mollify n k x := fun n x =>
    fderiv_mollify_apply hρl w hweak n x
  have hne : ∀ n x, ρn n x + ε ≠ 0 := fun n x => by linarith [hρn0 n x]
  set Ln : ℕ → OneParticle d → ℝ := fun n x => Real.log (ρn n x + ε) with hLn
  have hLnc : ∀ n, ContDiff ℝ ∞ (Ln n) := fun n =>
    ((hρnc n).add contDiff_const).log (hne n)
  have hLnd : ∀ n x, fderiv ℝ (Ln n) x w = mollify n k x / (ρn n x + ε) := by
    intro n x
    have h1 : HasFDerivAt (fun y => ρn n y + ε) (fderiv ℝ (ρn n) x) x :=
      (((hρnc n).differentiable (by simp)) x).hasFDerivAt.add_const ε
    have h2 := h1.log (hne n x)
    rw [h2.fderiv]
    show (ρn n x + ε)⁻¹ * fderiv ℝ (ρn n) x w = _
    rw [hρnd]
    field_simp
  -- test-function data
  have hdψc : Continuous fun x => fderiv ℝ ψ x w :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψs : HasCompactSupport fun x => fderiv ℝ ψ x w :=
    (hψs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : OneParticle d →L[ℝ] ℝ => L w) (by simp)
  obtain ⟨Md, hMd⟩ := hdψc.bounded_above_of_compact_support hdψs
  obtain ⟨Mψ, hMψ⟩ := hψ.continuous.bounded_above_of_compact_support hψs
  have hMd0 : 0 ≤ Md := (norm_nonneg _).trans (hMd 0)
  have hMψ0 : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0)
  obtain ⟨R, hRpos, hR⟩ := exists_ball_of_hasCompactSupport hψs
  -- each mollified identity
  have hEn : ∀ n, ∫ x, fderiv ℝ ψ x w * Ln n x =
      -∫ x, ψ x * (mollify n k x / (ρn n x + ε)) := by
    intro n
    have hLc : Continuous (Ln n) := (hLnc n).continuous
    have hLdc : Continuous fun x => fderiv ℝ (Ln n) x w :=
      ((hLnc n).continuous_fderiv (by simp)).clm_apply continuous_const
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ψ)
      (g := Ln n) (v := w)
      ((hdψc.mul hLc).integrable_of_hasCompactSupport hdψs.mul_right)
      ((hψ.continuous.mul hLdc).integrable_of_hasCompactSupport hψs.mul_right)
      ((hψ.continuous.mul hLc).integrable_of_hasCompactSupport hψs.mul_right)
      (fun x _ => (hψ.differentiable (by simp)).differentiableAt)
      (fun x _ => ((hLnc n).differentiable (by simp)).differentiableAt)
    simp only [hLnd] at h
    rw [h, neg_neg]
  -- left side converges
  set L : OneParticle d → ℝ := fun x => Real.log (ρ x + ε) with hL
  have hLl : LocallyIntegrable L volume := locallyIntegrable_log_add hρm hρ0 hρi hε hε1
  have hiL : Integrable fun x => fderiv ℝ ψ x w * L x :=
    hLl.integrable_smul_left_of_hasCompactSupport hdψc hdψs
  have hiLn : ∀ n, Integrable fun x => fderiv ℝ ψ x w * Ln n x := fun n =>
    (hdψc.mul (hLnc n).continuous).integrable_of_hasCompactSupport hdψs.mul_right
  have hL1 := tendsto_mollify_L1 hρi
  have hlimL : Tendsto (fun n => ∫ x, fderiv ℝ ψ x w * Ln n x) atTop
      (𝓝 (∫ x, fderiv ℝ ψ x w * L x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      ((hL1.const_mul (Md / ε)).trans_eq (by rw [mul_zero]))
    rw [Real.dist_eq, ← integral_sub (hiLn n) hiL]
    refine (abs_integral_le_integral_abs).trans ?_
    have hi2 : Integrable fun x => |mollify n ρ x - ρ x| :=
      ((integrable_mollify n hρi).sub hρi).abs
    rw [← integral_const_mul]
    refine integral_mono ((hiLn n).sub hiL).abs (hi2.const_mul _) fun x => ?_
    rw [← mul_sub, abs_mul]
    have h1 : |fderiv ℝ ψ x w| ≤ Md := by rw [← Real.norm_eq_abs]; exact hMd x
    have h2 := abs_log_add_sub_le (hρn0 n x) (hρ0 x) hε
    calc |fderiv ℝ ψ x w| * |Ln n x - L x| ≤ Md * (|ρn n x - ρ x| / ε) :=
          mul_le_mul h1 h2 (abs_nonneg _) hMd0
      _ = Md / ε * |mollify n ρ x - ρ x| := by simp only [ρn]; ring
  -- localisation of `k`
  set B := ball (0 : OneParticle d) (R + 1)
  set k' : OneParticle d → ℝ := B.indicator k with hk'
  have hk'i : Integrable k' := by
    rw [hk', integrable_indicator_iff measurableSet_ball]
    exact (hk.integrableOn_isCompact (isCompact_closedBall 0 (R + 1))).mono_set
      ball_subset_closedBall
  have hloc : ∀ n x, ψ x * (mollify n k x / (ρn n x + ε)) =
      ψ x * (mollify n k' x / (ρn n x + ε)) := by
    intro n x
    by_cases hx : x ∈ ball (0 : OneParticle d) R
    · congr 2
      refine mollify_congr n fun t ht => ?_
      have : t ∈ B := by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [mem_ball, dist_eq_norm] at ht
        have := norm_le_norm_add_norm_sub' t x
        linarith
      rw [hk', indicator_of_mem this]
    · simp [hR x hx]
  have hloc' : ∀ x, ψ x * (k x / (ρ x + ε)) = ψ x * (k' x / (ρ x + ε)) := by
    intro x
    by_cases hx : x ∈ ball (0 : OneParticle d) R
    · have : x ∈ B := ball_subset_ball (by linarith) hx
      rw [hk', indicator_of_mem this]
    · simp [hR x hx]
  -- right side converges
  have hk'm : AEStronglyMeasurable k' volume := hkm.indicator measurableSet_ball
  have hmn : ∀ n, Continuous (mollify n k') := fun n =>
    (contDiff_mollify n hk'i.locallyIntegrable).continuous
  have hρnm : ∀ n, Continuous (ρn n) := fun n => (hρnc n).continuous
  have hA : ∀ n, Integrable fun x => ψ x * ((mollify n k' x - k' x) / (ρn n x + ε)) := by
    intro n
    refine (((integrable_mollify n hk'i).sub hk'i).abs.const_mul (Mψ / ε)).mono'
      (hψ.continuous.aestronglyMeasurable.mul
        ((((hmn n).aestronglyMeasurable.sub hk'm)).mul
          ((hρnm n).add continuous_const).measurable.inv.aestronglyMeasurable)) ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by linarith [hρn0 n x] :
      0 < ρn n x + ε)]
    have h1 : |ψ x| ≤ Mψ := by rw [← Real.norm_eq_abs]; exact hMψ x
    calc |ψ x| * (|mollify n k' x - k' x| / (ρn n x + ε))
        ≤ Mψ * (|mollify n k' x - k' x| / ε) := by
          refine mul_le_mul h1 (div_le_div_of_nonneg_left (abs_nonneg _) hε
            (by linarith [hρn0 n x])) (div_nonneg (abs_nonneg _) (by linarith [hρn0 n x])) hMψ0
      _ = Mψ / ε * |mollify n k' x - k' x| := by ring
  have hBn : ∀ n, Integrable fun x => ψ x * (k' x / (ρn n x + ε)) := by
    intro n
    refine ((hk'i.abs).const_mul (Mψ / ε)).mono'
      (hψ.continuous.aestronglyMeasurable.mul
        (hk'm.mul ((hρnm n).add continuous_const).measurable.inv.aestronglyMeasurable)) ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by linarith [hρn0 n x] :
      0 < ρn n x + ε)]
    have h1 : |ψ x| ≤ Mψ := by rw [← Real.norm_eq_abs]; exact hMψ x
    calc |ψ x| * (|k' x| / (ρn n x + ε)) ≤ Mψ * (|k' x| / ε) := by
          refine mul_le_mul h1 (div_le_div_of_nonneg_left (abs_nonneg _) hε
            (by linarith [hρn0 n x])) (div_nonneg (abs_nonneg _) (by linarith [hρn0 n x])) hMψ0
      _ = Mψ / ε * |k' x| := by ring
  have hsplit : ∀ n, ∫ x, ψ x * (mollify n k' x / (ρn n x + ε)) =
      (∫ x, ψ x * ((mollify n k' x - k' x) / (ρn n x + ε))) +
        ∫ x, ψ x * (k' x / (ρn n x + ε)) := by
    intro n
    rw [← integral_add (hA n) (hBn n)]
    congr 1; ext x
    have := hne n x
    field_simp
    ring
  have hlimA : Tendsto (fun n => ∫ x, ψ x * ((mollify n k' x - k' x) / (ρn n x + ε))) atTop
      (𝓝 0) := by
    have hL1' := tendsto_mollify_L1 hk'i
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      ((hL1'.const_mul (Mψ / ε)).trans_eq (by rw [mul_zero]))
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hA n).norm
      ((((integrable_mollify n hk'i).sub hk'i).abs).const_mul _) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by linarith [hρn0 n x] :
      0 < ρn n x + ε)]
    have h1 : |ψ x| ≤ Mψ := by rw [← Real.norm_eq_abs]; exact hMψ x
    calc |ψ x| * (|mollify n k' x - k' x| / (ρn n x + ε))
        ≤ Mψ * (|mollify n k' x - k' x| / ε) := by
          refine mul_le_mul h1 (div_le_div_of_nonneg_left (abs_nonneg _) hε
            (by linarith [hρn0 n x])) (div_nonneg (abs_nonneg _) (by linarith [hρn0 n x])) hMψ0
      _ = Mψ / ε * |mollify n k' x - k' x| := by ring
  have hlimB : Tendsto (fun n => ∫ x, ψ x * (k' x / (ρn n x + ε))) atTop
      (𝓝 (∫ x, ψ x * (k' x / (ρ x + ε)))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => Mψ / ε * |k' x|)
      (fun n => (hBn n).aestronglyMeasurable) ((hk'i.abs).const_mul _) (fun n => ?_) ?_
    · refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by linarith [hρn0 n x] :
        0 < ρn n x + ε)]
      have h1 : |ψ x| ≤ Mψ := by rw [← Real.norm_eq_abs]; exact hMψ x
      calc |ψ x| * (|k' x| / (ρn n x + ε)) ≤ Mψ * (|k' x| / ε) := by
            refine mul_le_mul h1 (div_le_div_of_nonneg_left (abs_nonneg _) hε
              (by linarith [hρn0 n x])) (div_nonneg (abs_nonneg _) (by linarith [hρn0 n x])) hMψ0
        _ = Mψ / ε * |k' x| := by ring
    · filter_upwards [mollify_tendsto_ae hρl] with x hx
      have hx' : ρ x + ε ≠ 0 := by linarith [hρ0 x]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.div (hx.add_const ε) hx')
  have hlimR : Tendsto (fun n => ∫ x, ψ x * (mollify n k x / (ρn n x + ε))) atTop
      (𝓝 (∫ x, ψ x * (k x / (ρ x + ε)))) := by
    have e2 : ∫ x, ψ x * (k x / (ρ x + ε)) = 0 + ∫ x, ψ x * (k' x / (ρ x + ε)) := by
      rw [zero_add]; exact integral_congr_ae (ae_of_all _ hloc')
    rw [e2]
    refine (hlimA.add hlimB).congr fun n => ?_
    rw [← hsplit n]
    exact integral_congr_ae (ae_of_all _ fun x => (hloc n x).symm)
  have hlimL' : Tendsto (fun n => ∫ x, fderiv ℝ ψ x w * Ln n x) atTop
      (𝓝 (-∫ x, ψ x * (k x / (ρ x + ε)))) := by
    simp only [hEn]
    exact hlimR.neg
  exact tendsto_nhds_unique hlimL hlimL'

end RieszPoincare.EuclidPosCore
