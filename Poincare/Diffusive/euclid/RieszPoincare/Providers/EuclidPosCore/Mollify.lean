import RieszPoincare.Providers.EuclidPosCore.Steps
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Mollifier calculus

Built on E-17's `mollify n f = φₙ * f` (`EuclidStationary/ConstOfWeakGrad.lean`), with
`φₙ = eta n` the normalised bump of radii `1/(n+2) < 2/(n+2) ≤ 1`.

* `mollify_apply`: `mollify n f x = ∫ η(x−t) f(t) dt`;
* `mollify_congr`: only values on `ball x 1` matter;
* `contDiff_mollify`, `mollify_tendsto_ae` (Lebesgue differentiation, Mathlib);
* `fderiv_mollify_apply`: a weak directional derivative `h` of `f` gives
  `∂_w (mollify n f) = mollify n h`;
* `tendsto_mollify_L1`: `‖mollify n f − f‖₁ → 0` for integrable `f`;
* `sq_mollify_le`: Jensen, `(mollify n g)² ≤ mollify n g²`;
* `lintegral_mollify_le`: `∫_S mollify n k ≤ ∫_T k` when `S + B₁ ⊆ T`, `k ≥ 0`.
-/

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff ENNReal Convolution

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidStationary

variable {d : ℕ}

/-- The normalised bump `φₙ`. -/
noncomputable def eta (n : ℕ) : OneParticle d → ℝ := (stdBump (d := d) n).normed volume

lemma eta_nonneg (n : ℕ) (x : OneParticle d) : 0 ≤ eta n x := (stdBump n).nonneg_normed x

lemma integral_eta (n : ℕ) : ∫ x, eta (d := d) n x = 1 := (stdBump n).integral_normed

lemma eta_contDiff (n : ℕ) : ContDiff ℝ ∞ (eta (d := d) n) := (stdBump n).contDiff_normed

lemma eta_hasCompactSupport (n : ℕ) : HasCompactSupport (eta (d := d) n) :=
  (stdBump n).hasCompactSupport_normed

lemma eta_integrable (n : ℕ) : Integrable (eta (d := d) n) := (stdBump n).integrable_normed

lemma stdBump_rOut_le_one (n : ℕ) : (stdBump (d := d) n).rOut ≤ 1 := by
  simp only [stdBump]
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

lemma eta_eq_zero (n : ℕ) {x : OneParticle d} (hx : 1 ≤ ‖x‖) : eta n x = 0 := by
  have : x ∉ Function.support (eta (d := d) n) := by
    rw [eta, (stdBump n).support_normed_eq, mem_ball_zero_iff, not_lt]
    exact (stdBump_rOut_le_one n).trans hx
  simpa using this

lemma exists_eta_le (n : ℕ) : ∃ C, ∀ x : OneParticle d, eta n x ≤ C := by
  obtain ⟨C, hC⟩ := (eta_contDiff (d := d) n).continuous.bounded_above_of_compact_support
    (eta_hasCompactSupport n)
  exact ⟨C, fun x => (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hC x)⟩

lemma integral_eta_sub (n : ℕ) (x : OneParticle d) : ∫ t, eta n (x - t) = 1 := by
  rw [integral_sub_left_eq_self (fun t => eta (d := d) n t), integral_eta]

lemma eta_sub_continuous (n : ℕ) (x : OneParticle d) : Continuous fun t => eta n (x - t) :=
  (eta_contDiff n).continuous.comp (continuous_const.sub continuous_id)

lemma eta_sub_hasCompactSupport (n : ℕ) (x : OneParticle d) :
    HasCompactSupport fun t => eta n (x - t) := by
  have : (fun t => eta (d := d) n (x - t)) = eta n ∘ (Homeomorph.subLeft x) := rfl
  rw [this]
  exact (eta_hasCompactSupport n).comp_homeomorph _

lemma integrable_eta_mul {f : OneParticle d → ℝ} (hf : LocallyIntegrable f volume) (n : ℕ)
    (x : OneParticle d) : Integrable fun t => eta n (x - t) * f t :=
  hf.integrable_smul_left_of_hasCompactSupport (eta_sub_continuous n x)
    (eta_sub_hasCompactSupport n x)

lemma mollify_apply (n : ℕ) (f : OneParticle d → ℝ) (x : OneParticle d) :
    mollify n f x = ∫ t, eta n (x - t) * f t := by
  simp [mollify, convolution_def, eta, smul_eq_mul]

lemma mollify_congr (n : ℕ) {f g : OneParticle d → ℝ} {x : OneParticle d}
    (h : ∀ t ∈ ball x 1, f t = g t) : mollify n f x = mollify n g x := by
  rw [mollify_apply, mollify_apply]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ ball x 1
  · simp only [h t ht]
  · have : 1 ≤ ‖x - t‖ := by
      rw [mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at ht; exact ht
    simp [eta_eq_zero n this]

lemma mollify_nonneg (n : ℕ) {f : OneParticle d → ℝ} (hf : ∀ x, 0 ≤ f x) (x : OneParticle d) :
    0 ≤ mollify n f x := by
  rw [mollify_apply]
  exact integral_nonneg fun t => mul_nonneg (eta_nonneg _ _) (hf t)

lemma mollify_sub (n : ℕ) {f g : OneParticle d → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (x : OneParticle d) :
    mollify n (fun t => f t - g t) x = mollify n f x - mollify n g x := by
  simp only [mollify_apply]
  rw [← integral_sub (integrable_eta_mul hf n x) (integrable_eta_mul hg n x)]
  congr 1; ext t; ring

lemma abs_mollify_le (n : ℕ) (f : OneParticle d → ℝ) (x : OneParticle d) :
    |mollify n f x| ≤ mollify n (fun t => |f t|) x := by
  rw [mollify_apply, mollify_apply]
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  congr 1; ext t; rw [abs_mul, abs_of_nonneg (eta_nonneg _ _)]

lemma mollify_tendsto_ae {f : OneParticle d → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂(volume : Measure (OneParticle d)),
      Tendsto (fun n => mollify n f x) atTop (𝓝 (f x)) := by
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := fun n : ℕ => stdBump (d := d) n) (l := atTop) (K := 2) stdBump_rOut_tendsto
    (Eventually.of_forall stdBump_rOut_le) hf
  filter_upwards [hae] with x hx
  refine hx.congr fun n => ?_
  rw [← mollify_eq]

lemma mollify_tendsto_of_continuous {f : OneParticle d → ℝ} (hf : Continuous f)
    (x : OneParticle d) : Tendsto (fun n => mollify n f x) atTop (𝓝 (f x)) := by
  have h := ContDiffBump.convolution_tendsto_right_of_continuous
    (φ := fun n : ℕ => stdBump (d := d) n) (μ := volume) stdBump_rOut_tendsto hf x
  refine h.congr fun n => ?_
  rw [← mollify_eq]

lemma contDiff_mollify (n : ℕ) {f : OneParticle d → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (mollify n f) := by
  rw [mollify_eq]
  exact (stdBump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (stdBump n).contDiff_normed hf

/-- **Derivative of a mollification from a weak directional derivative.** -/
lemma fderiv_mollify_apply {f h : OneParticle d → ℝ} (hf : LocallyIntegrable f volume)
    (w : OneParticle d)
    (hweak : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, fderiv ℝ ψ x w * f x = -∫ x, ψ x * h x) (n : ℕ) (x₀ : OneParticle d) :
    fderiv ℝ (mollify n f) x₀ w = mollify n h x₀ := by
  set φ := (stdBump (d := d) n).normed volume with hφdef
  have hφc : ContDiff ℝ ∞ φ := (stdBump n).contDiff_normed
  have hφs : HasCompactSupport φ := (stdBump n).hasCompactSupport_normed
  have hφ1 : ContDiff ℝ 1 φ := hφc.of_le (by simp)
  have H := hφs.hasFDerivAt_convolution_right ((lsmul ℝ ℝ).flip) hf hφ1 x₀
  rw [mollify, H.fderiv, convolution_precompR_apply _ hf (hφs.fderiv ℝ)
    (hφc.continuous_fderiv (by simp)) x₀ w, convolution_def]
  set ψ : OneParticle d → ℝ := fun t => φ (x₀ - t) with hψ
  have hψc : ContDiff ℝ ∞ ψ := hφc.comp (contDiff_const.sub contDiff_id)
  have hψs : HasCompactSupport ψ := eta_sub_hasCompactSupport n x₀
  have hψd : ∀ t, fderiv ℝ ψ t w = -(fderiv ℝ φ (x₀ - t) w) := by
    intro t
    have hd : HasFDerivAt ψ ((fderiv ℝ φ (x₀ - t)).comp
        (-(ContinuousLinearMap.id ℝ _))) t := by
      have h1 : HasFDerivAt (fun t : OneParticle d => x₀ - t)
          (-(ContinuousLinearMap.id ℝ (OneParticle d))) t := by
        simpa using (hasFDerivAt_id t).const_sub x₀
      exact ((hφc.differentiable (by simp)).differentiableAt.hasFDerivAt).comp t h1
    rw [hd.fderiv]
    simp
  have hz := hweak ψ hψc hψs
  simp only [hψd, neg_mul, integral_neg, neg_inj] at hz
  rw [mollify_apply]
  simp only [flip_apply, lsmul_apply, smul_eq_mul]
  exact hz

lemma integrable_mollify (n : ℕ) {f : OneParticle d → ℝ} (hf : Integrable f) :
    Integrable (mollify n f) := by
  rw [mollify_eq]
  exact (eta_integrable n).integrable_convolution (lsmul ℝ ℝ) hf

lemma integral_mollify (n : ℕ) {f : OneParticle d → ℝ} (hf : Integrable f) :
    ∫ x, mollify n f x = ∫ x, f x := by
  rw [mollify_eq, integral_convolution (lsmul ℝ ℝ) ((stdBump n).integrable_normed) hf,
    (stdBump n).integral_normed]
  simp

lemma integral_abs_mollify_le (n : ℕ) {f : OneParticle d → ℝ} (hf : Integrable f) :
    ∫ x, |mollify n f x| ≤ ∫ x, |f x| := by
  have hfa : Integrable fun t => |f t| := hf.abs
  calc ∫ x, |mollify n f x| ≤ ∫ x, mollify n (fun t => |f t|) x :=
        integral_mono (integrable_mollify n hf).abs (integrable_mollify n hfa)
          (fun x => abs_mollify_le n f x)
    _ = ∫ x, |f x| := integral_mollify n hfa

/-- `mollify n g → g` in `L¹` for continuous compactly supported `g`. -/
lemma tendsto_mollify_L1_of_continuous {g : OneParticle d → ℝ} (hgc : Continuous g)
    (hgs : HasCompactSupport g) :
    Tendsto (fun n => ∫ x, |mollify n g x - g x|) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hgc.bounded_above_of_compact_support hgs
  set K := thickening 1 (tsupport g)
  have hKb : Bornology.IsBounded K := hgs.isCompact.isBounded.thickening
  have hKm : MeasurableSet K := isOpen_thickening.measurableSet
  have hKf : volume K < ⊤ := hKb.measure_lt_top
  have hbd : ∀ n x, |mollify n g x - g x| ≤ K.indicator (fun _ => 2 * M) x := by
    intro n x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have h1 : |mollify n g x| ≤ M := by
        refine (abs_mollify_le n g x).trans ?_
        rw [mollify_apply]
        calc ∫ t, eta n (x - t) * |g t| ≤ ∫ t, eta n (x - t) * M := by
              refine integral_mono (integrable_eta_mul hgc.abs.locallyIntegrable n x)
                ((integrable_eta_mul continuous_const.locallyIntegrable n x)) fun t => ?_
              exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact hM t)
                (eta_nonneg _ _)
          _ = M := by rw [integral_mul_const, integral_eta_sub, one_mul]
      have h2 : |g x| ≤ M := by rw [← Real.norm_eq_abs]; exact hM x
      calc |mollify n g x - g x| ≤ |mollify n g x| + |g x| := abs_sub _ _
        _ ≤ 2 * M := by linarith
    · rw [indicator_of_notMem hx]
      have hz : ∀ t ∈ ball x 1, g t = (fun _ => (0 : ℝ)) t := by
        intro t ht
        refine image_eq_zero_of_notMem_tsupport fun ht' => hx ?_
        exact mem_thickening_iff.2 ⟨t, ht', by rw [mem_ball] at ht; rwa [dist_comm]⟩
      have hgx : g x = 0 := hz x (mem_ball_self one_pos)
      rw [mollify_congr n hz, hgx]
      simp [mollify_apply]
  have hint : Integrable (K.indicator fun _ => 2 * M) := by
    rw [integrable_indicator_iff hKm]
    exact integrableOn_const hKf.ne
  have h := tendsto_integral_of_dominated_convergence (fun x => K.indicator (fun _ => 2 * M) x)
    (fun n => ((contDiff_mollify n hgc.locallyIntegrable).continuous.sub
      hgc).abs.aestronglyMeasurable) hint
    (fun n => Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_abs]; exact hbd n x)
    (Eventually.of_forall fun x => by
      have := ((mollify_tendsto_of_continuous hgc x).sub_const (g x)).abs
      simpa using this)
  simpa using h

/-- **`L¹` convergence of mollifications.** -/
lemma tendsto_mollify_L1 {f : OneParticle d → ℝ} (hf : Integrable f) :
    Tendsto (fun n => ∫ x, |mollify n f x - f x|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨g, hgs, hfg, hgc, hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le
    (by positivity : (0 : ℝ) < δ / 4)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_mollify_L1_of_continuous hgc hgs) (δ / 4)
    (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hN' := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hN' ⊢
  have hfg' : ∫ x, |f x - g x| ≤ δ / 4 := by simpa [Real.norm_eq_abs] using hfg
  have hfgi : Integrable fun t => f t - g t := hf.sub hgi
  have e : ∀ x, mollify n f x - f x =
      mollify n (fun t => f t - g t) x + (mollify n g x - g x) + (g x - f x) := by
    intro x
    rw [mollify_sub n hf.locallyIntegrable hgi.locallyIntegrable]; ring
  have i1 : Integrable fun x => |mollify n (fun t => f t - g t) x| :=
    (integrable_mollify n hfgi).abs
  have i2 : Integrable fun x => |mollify n g x - g x| :=
    ((integrable_mollify n hgi).sub hgi).abs
  have i3 : Integrable fun x => |g x - f x| := (hgi.sub hf).abs
  calc ∫ x, |mollify n f x - f x|
      ≤ ∫ x, (|mollify n (fun t => f t - g t) x| + |mollify n g x - g x| + |g x - f x|) := by
        refine integral_mono ((integrable_mollify n hf).sub hf).abs ((i1.add i2).add i3)
          fun x => ?_
        rw [e x]
        have := abs_add_le (mollify n (fun t => f t - g t) x + (mollify n g x - g x)) (g x - f x)
        have := abs_add_le (mollify n (fun t => f t - g t) x) (mollify n g x - g x)
        linarith
    _ = (∫ x, |mollify n (fun t => f t - g t) x|) + (∫ x, |mollify n g x - g x|) +
          ∫ x, |g x - f x| := by
        have i12 : Integrable fun x => |mollify n (fun t => f t - g t) x| +
            |mollify n g x - g x| := i1.add i2
        rw [integral_add i12 i3, integral_add i1 i2]
    _ ≤ δ / 4 + δ / 4 + δ / 4 := by
        have a1 := (integral_abs_mollify_le n hfgi).trans hfg'
        have a3 : ∫ x, |g x - f x| ≤ δ / 4 := by
          rw [show (fun x => |g x - f x|) = fun x => |f x - g x| from
            funext fun x => abs_sub_comm _ _]
          exact hfg'
        linarith
    _ < δ := by linarith

/-- **Jensen**: `(mollify n g)² ≤ mollify n g²`. -/
lemma sq_mollify_le (n : ℕ) {g : OneParticle d → ℝ} (hg : LocallyIntegrable g volume)
    (hg2 : LocallyIntegrable (fun t => g t ^ 2) volume) (x : OneParticle d) :
    mollify n g x ^ 2 ≤ mollify n (fun t => g t ^ 2) x := by
  set m := mollify n g x with hm
  have i0 : Integrable fun t => eta n (x - t) :=
    (eta_sub_continuous n x).integrable_of_hasCompactSupport (eta_sub_hasCompactSupport n x)
  have i1 := integrable_eta_mul hg n x
  have i2 := integrable_eta_mul hg2 n x
  have h0 : 0 ≤ ∫ t, eta n (x - t) * (g t - m) ^ 2 :=
    integral_nonneg fun t => mul_nonneg (eta_nonneg _ _) (sq_nonneg _)
  have e : ∫ t, eta n (x - t) * (g t - m) ^ 2 =
      mollify n (fun t => g t ^ 2) x - 2 * m * m + m ^ 2 * 1 := by
    have : (fun t => eta n (x - t) * (g t - m) ^ 2) = fun t =>
        eta n (x - t) * g t ^ 2 - (2 * m) * (eta n (x - t) * g t) + m ^ 2 * eta n (x - t) := by
      funext t; ring
    have j1 : Integrable fun t => eta n (x - t) * g t ^ 2 - 2 * m * (eta n (x - t) * g t) :=
      i2.sub (i1.const_mul _)
    have j2 : Integrable fun t => m ^ 2 * eta n (x - t) := i0.const_mul _
    rw [this, integral_add j1 j2, integral_sub i2 (i1.const_mul _), integral_const_mul,
      integral_const_mul, integral_eta_sub]
    simp only [hm, mollify_apply]
  nlinarith

lemma ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  calc ENNReal.ofReal (∫ x, f x ∂μ) ≤ ‖∫ x, f x ∂μ‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = _ := lintegral_congr fun x => by rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hf x)]

/-- `∫_S mollify n k ≤ ∫_T k` (lower integrals) when `k ≥ 0` and `S + B₁ ⊆ T`. -/
lemma lintegral_mollify_le (n : ℕ) {k : OneParticle d → ℝ} (hk0 : ∀ t, 0 ≤ k t)
    (hkm : AEMeasurable k volume) (S T : Set (OneParticle d)) (hSm : MeasurableSet S)
    (hTm : MeasurableSet T)
    (hST : ∀ x ∈ S, ∀ t, dist x t < 1 → t ∈ T) :
    ∫⁻ x in S, ENNReal.ofReal (mollify n k x) ≤ ∫⁻ t in T, ENNReal.ofReal (k t) := by
  have hpt : ∀ x ∈ S, ENNReal.ofReal (mollify n k x) ≤
      ∫⁻ t, ENNReal.ofReal (eta n (x - t)) * T.indicator (fun t => ENNReal.ofReal (k t)) t := by
    intro x hx
    rw [mollify_apply]
    refine (ofReal_integral_le_lintegral (fun t => mul_nonneg (eta_nonneg _ _) (hk0 t))).trans
      (lintegral_mono fun t => ?_)
    rw [ENNReal.ofReal_mul (eta_nonneg _ _)]
    by_cases ht : t ∈ T
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      have : 1 ≤ ‖x - t‖ := by
        by_contra hlt
        exact ht (hST x hx t (by rw [dist_eq_norm]; linarith))
      simp [eta_eq_zero n this]
  have hmeasη : Measurable fun p : OneParticle d × OneParticle d =>
      ENNReal.ofReal (eta n (p.1 - p.2)) :=
    ENNReal.measurable_ofReal.comp ((eta_contDiff n).continuous.measurable.comp
      (measurable_fst.sub measurable_snd))
  have hmeask : AEMeasurable (T.indicator fun t => ENNReal.ofReal (k t)) volume :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hkm).indicator hTm
  calc ∫⁻ x in S, ENNReal.ofReal (mollify n k x)
      ≤ ∫⁻ x in S, ∫⁻ t, ENNReal.ofReal (eta n (x - t)) *
          T.indicator (fun t => ENNReal.ofReal (k t)) t := by
        exact lintegral_mono_ae ((ae_restrict_iff' hSm).2 (ae_of_all _ hpt))
    _ ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (eta n (x - t)) *
          T.indicator (fun t => ENNReal.ofReal (k t)) t :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (eta n (x - t)) *
          T.indicator (fun t => ENNReal.ofReal (k t)) t :=
        lintegral_lintegral_swap (hmeasη.aemeasurable.mul hmeask.comp_snd)
    _ = ∫⁻ t, T.indicator (fun t => ENNReal.ofReal (k t)) t := by
        refine lintegral_congr fun t => ?_
        rw [lintegral_mul_const' _ _ (by
          by_cases ht : t ∈ T
          · simp [indicator_of_mem ht]
          · simp [indicator_of_notMem ht])]
        have h1 : ∫⁻ x, ENNReal.ofReal (eta n (x - t)) = 1 := by
          rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (eta (d := d) n x)) t,
            ← ofReal_integral_eq_lintegral_ofReal (eta_integrable n)
              (ae_of_all _ (eta_nonneg n)), integral_eta, ENNReal.ofReal_one]
        rw [h1, one_mul]
    _ = ∫⁻ t in T, ENNReal.ofReal (k t) := lintegral_indicator hTm _

end RieszPoincare.EuclidPosCore
