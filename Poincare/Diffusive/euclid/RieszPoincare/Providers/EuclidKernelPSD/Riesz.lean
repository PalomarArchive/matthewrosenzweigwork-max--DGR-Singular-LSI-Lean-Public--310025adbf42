import RieszPoincare.Providers.EuclidKernelPSD.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# `pr:euclidean-bulk#riesz-kernel-positive-definite` (source L2383–L2390)

The Riesz kernel `G(z) = b|z|^{-s}` (`b ≥ 0`, `0 < s < d`) is positive semidefinite:
`∬ h(x) G(x−y) h(y) dx dy ≥ 0`.

Route (as in the source): Gaussian subordination
`|z|^{-s} = Γ(s/2)⁻¹ ∫₀^∞ t^{s/2−1} e^{−t|z|²} dt` (`z ≠ 0`; the diagonal is null for `d ≥ 1`),
positive semidefiniteness of each Gaussian kernel (`gauss_kernel_psd`) and Fubini.

Main results:
* `riesz_kernel_psd_prod`: core form, for `h ∈ L¹` with `h(x)h(y)|x−y|^{-s}` integrable.
* `integrable_riesz_mul`, `integral_abs_riesz_mul_le`: the uniform row bound for a bounded
  integrable density (`pr:euclidean-bulk#row-bound` shape, used for integrability).
* `riesz_kernel_psd_density`: the source form — `σ = q dx` with `0 ≤ q ≤ Q`, `q ∈ L¹`, and
  `f ∈ L²(σ)` (`∫ f² q < ∞`); the double integral of `(fq)(x) G(x−y) (fq)(y)` is absolutely
  integrable and nonnegative.
* `riesz_kernel_psd_L2`: the same in literal `L²(σ)` form, `σ = volume.withDensity q`.
* `riesz_kernel_psd_bounded`: the iterated form `0 ≤ ∫ h(x) ∫ G(x−y) h(y) dy dx` for bounded
  integrable `h` — exactly the body of the E-11 premise `RieszKernelPSD d s b`.
-/

open MeasureTheory Real Set Metric
open scoped NNReal ENNReal

namespace RieszPoincare.EuclidKernelPSD

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Gaussian subordination -/

/-- `∫₀^∞ t^{s/2−1} e^{−|z|² t} dt = Γ(s/2) |z|^{-s}` for `z ≠ 0`, `s > 0`. -/
lemma integral_subordination {s : ℝ} (hs : 0 < s) {z : E d} (hz : z ≠ 0) :
    ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-(‖z‖ ^ 2 * t)) =
      Real.Gamma (s / 2) * ‖z‖ ^ (-s) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [integral_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity)]
  have : (1 / ‖z‖ ^ 2) ^ (s / 2) = ‖z‖ ^ (-s) := by
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_two,
      ← Real.rpow_mul (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
    congr 2; ring
  rw [this, mul_comm]

lemma integrableOn_subordination {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (s / 2 - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr]
  exact (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))).ne'

/-- The diagonal of `ℝ^d × ℝ^d` is null (`d ≥ 1`). -/
lemma ae_ne_diag (hd : 1 ≤ d) :
    ∀ᵐ p : (E d) × (E d) ∂(volume.prod volume), p.1 ≠ p.2 := by
  have : Nontrivial (E d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; omega)
  have hms : MeasurableSet {p : (E d) × (E d) | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [Measure.ae_prod_iff_ae_ae hms]
  refine Filter.Eventually.of_forall fun x => ?_
  have h0 : volume ({x} : Set (E d)) = 0 := measure_singleton x
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
  exact fun hxy => hy (by simp [hxy])

lemma aestronglyMeasurable_riesz_prod {s : ℝ} {h : (E d) → ℝ}
    (hh : AEStronglyMeasurable h volume) :
    AEStronglyMeasurable (fun p : (E d) × (E d) => h p.1 * h p.2 * ‖p.1 - p.2‖ ^ (-s))
      (volume.prod volume) := by
  refine ((hh.comp_fst).mul hh.comp_snd).mul ?_
  exact ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _).aestronglyMeasurable

/-- **Core positive semidefiniteness of the Riesz kernel** (product-measure form). -/
theorem riesz_kernel_psd_prod (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) {h : (E d) → ℝ}
    (hh : Integrable h)
    (hH : Integrable (fun p : (E d) × (E d) => h p.1 * h p.2 * ‖p.1 - p.2‖ ^ (-s))
      (volume.prod volume)) :
    0 ≤ ∫ p : (E d) × (E d), h p.1 * h p.2 * ‖p.1 - p.2‖ ^ (-s) ∂(volume.prod volume) := by
  set Γ := Real.Gamma (s / 2) with hΓdef
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (by positivity)
  set μT : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hμT
  set Φ : (E d) × (E d) → ℝ → ℝ := fun p t =>
    h p.1 * h p.2 * (t ^ (s / 2 - 1) * Real.exp (-(‖p.1 - p.2‖ ^ 2 * t))) with hΦ
  have diag := ae_ne_diag hd
  have hinner : ∀ p : (E d) × (E d), p.1 ≠ p.2 →
      ∫ t, Φ p t ∂μT = Γ * (h p.1 * h p.2 * ‖p.1 - p.2‖ ^ (-s)) := by
    intro p hp
    simp only [hΦ, hμT]
    rw [integral_const_mul, integral_subordination hs (sub_ne_zero.2 hp)]
    ring
  have hΦm : AEStronglyMeasurable (Function.uncurry Φ) ((volume.prod volume).prod μT) := by
    have h1 : AEStronglyMeasurable (fun q : ((E d) × (E d)) × ℝ => h q.1.1)
        ((volume.prod volume).prod μT) :=
      (hh.aestronglyMeasurable.comp_fst (ν := volume)).comp_fst
    have h2 : AEStronglyMeasurable (fun q : ((E d) × (E d)) × ℝ => h q.1.2)
        ((volume.prod volume).prod μT) :=
      (hh.aestronglyMeasurable.comp_snd (μ := volume)).comp_fst
    have h3 : Measurable (fun q : ((E d) × (E d)) × ℝ =>
        q.2 ^ (s / 2 - 1) * Real.exp (-(‖q.1.1 - q.1.2‖ ^ 2 * q.2))) := by
      refine (measurable_snd.pow_const _).mul ?_
      exact Real.measurable_exp.comp
        ((((continuous_fst.fst.sub continuous_fst.snd).norm).measurable.pow_const 2).mul
          measurable_snd).neg
    exact (h1.mul h2).mul h3.aestronglyMeasurable
  have hΦi : Integrable (Function.uncurry Φ) ((volume.prod volume).prod μT) := by
    rw [integrable_prod_iff hΦm]
    refine ⟨diag.mono fun p hp => ?_, ?_⟩
    · show Integrable (fun t => h p.1 * h p.2 *
        (t ^ (s / 2 - 1) * Real.exp (-(‖p.1 - p.2‖ ^ 2 * t)))) μT
      exact (integrableOn_subordination hs
        (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hp)) 2)).const_mul _
    · refine (hH.norm.const_mul Γ).congr ?_
      filter_upwards [diag] with p hp
      have hcongr : ∫ t, ‖Function.uncurry Φ (p, t)‖ ∂μT =
          ∫ t in Ioi (0 : ℝ), |h p.1 * h p.2| *
            (t ^ (s / 2 - 1) * Real.exp (-(‖p.1 - p.2‖ ^ 2 * t))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        simp only [Function.uncurry_apply_pair, hΦ, Real.norm_eq_abs, abs_mul]
        rw [abs_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _),
          abs_of_pos (Real.exp_pos _)]
      rw [hcongr, integral_const_mul, integral_subordination hs (sub_ne_zero.2 hp),
        Real.norm_eq_abs, abs_mul (h p.1 * h p.2),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      ring
  have hlhs : ∫ p, h p.1 * h p.2 * ‖p.1 - p.2‖ ^ (-s) ∂(volume.prod volume) =
      Γ⁻¹ * ∫ p, ∫ t, Φ p t ∂μT ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [diag] with p hp
    rw [hinner p hp, ← mul_assoc, inv_mul_cancel₀ hΓ.ne', one_mul]
  rw [hlhs, integral_integral_swap hΦi]
  refine mul_nonneg (inv_nonneg.2 hΓ.le) ?_
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have heq : (fun p : (E d) × (E d) => Φ p t) = fun p =>
      t ^ (s / 2 - 1) * (h p.1 * h p.2 * Real.exp (-t * ‖p.1 - p.2‖ ^ 2)) := by
    funext p
    simp only [hΦ]
    rw [show -(‖p.1 - p.2‖ ^ 2 * t) = -t * ‖p.1 - p.2‖ ^ 2 by ring]
    ring
  rw [heq, integral_const_mul]
  exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (gauss_kernel_psd ht hh)

/-! ### The uniform row bound -/

/-- Dominating function for the row integrand: `Q|w|^{-s}` on the unit ball. -/
lemma integrable_ball_riesz (hd : 1 ≤ d) {s : ℝ} (hsd : s < d) (Q : ℝ) :
    Integrable ((ball (0 : E d) 1).indicator fun w => Q * ‖w‖ ^ (-s)) := by
  rw [integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := |Q|) (α := s) ?_ ?_ ?_ ?_
  · rw [finrank_euclideanSpace_fin]; exact hd
  · rw [finrank_euclideanSpace_fin]; exact hsd
  · refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  · exact (measurable_const.mul (continuous_norm.measurable.pow_const _)).aestronglyMeasurable

lemma norm_riesz_mul_le {s : ℝ} (hs0 : 0 ≤ s) {q : (E d) → ℝ} {Q : ℝ}
    (hQ : ∀ y, |q y| ≤ Q) (x y : E d) :
    ‖‖x - y‖ ^ (-s) * q y‖ ≤
      (ball (0 : E d) 1).indicator (fun w => Q * ‖w‖ ^ (-s)) (y - x) + |q y| := by
  have hk0 : 0 ≤ ‖x - y‖ ^ (-s) := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
  by_cases hy : y - x ∈ ball (0 : E d) 1
  · rw [indicator_of_mem hy, norm_sub_rev y x]
    have := mul_le_mul_of_nonneg_left (hQ y) hk0
    nlinarith [abs_nonneg (q y)]
  · rw [indicator_of_notMem hy, zero_add]
    have h1 : 1 ≤ ‖x - y‖ := by
      rw [mem_ball_zero_iff, not_lt, norm_sub_rev] at hy; exact hy
    have : ‖x - y‖ ^ (-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.2 hs0)
    nlinarith [abs_nonneg (q y)]

/-- Row integrability: `y ↦ |x−y|^{-s} q(y)` is integrable for bounded integrable `q`. -/
lemma integrable_riesz_mul (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < d)
    {q : (E d) → ℝ} (hq : Integrable q) {Q : ℝ} (hQ : ∀ y, |q y| ≤ Q) (x : E d) :
    Integrable (fun y => ‖x - y‖ ^ (-s) * q y) := by
  refine Integrable.mono' (((integrable_ball_riesz hd hsd Q).comp_sub_right x).add hq.abs)
    ?_ (Filter.Eventually.of_forall fun y => norm_riesz_mul_le hs0 hQ x y)
  exact (((continuous_const.sub continuous_id).norm.measurable.pow_const _
    ).aestronglyMeasurable).mul hq.aestronglyMeasurable

/-- **Uniform row bound**: `∫ |x−y|^{-s} |q(y)| dy ≤ B` uniformly in `x`. -/
lemma integral_abs_riesz_mul_le (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < d)
    {q : (E d) → ℝ} (hq : Integrable q) {Q : ℝ} (hQ : ∀ y, |q y| ≤ Q) :
    ∃ B, ∀ x : E d, ∫ y, ‖‖x - y‖ ^ (-s) * q y‖ ≤ B := by
  refine ⟨(∫ w, (ball (0 : E d) 1).indicator (fun w => Q * ‖w‖ ^ (-s)) w) + ∫ y, |q y|,
    fun x => ?_⟩
  have hI := integrable_ball_riesz hd hsd Q
  calc ∫ y, ‖‖x - y‖ ^ (-s) * q y‖
      ≤ ∫ y, ((ball (0 : E d) 1).indicator (fun w => Q * ‖w‖ ^ (-s)) (y - x) + |q y|) :=
        integral_mono (integrable_riesz_mul hd hs0 hsd hq hQ x).norm
          ((hI.comp_sub_right x).add hq.abs) fun y => norm_riesz_mul_le hs0 hQ x y
    _ = _ := by
        rw [integral_add (hI.comp_sub_right x) hq.abs,
          integral_sub_right_eq_self (fun w => (ball (0 : E d) 1).indicator
            (fun w => Q * ‖w‖ ^ (-s)) w) x]

/-- Product integrability of `F(x) G(y) |x−y|^{-s}` when `F ∈ L¹` and `G` is bounded
integrable (Schur-type bound through the row bound for `G`). -/
lemma integrable_prod_riesz (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s) (hsd : s < d)
    {F G : (E d) → ℝ} (hF : Integrable F) (hG : Integrable G) {Q : ℝ} (hQ : ∀ y, |G y| ≤ Q) :
    Integrable (fun p : (E d) × (E d) => F p.1 * (‖p.1 - p.2‖ ^ (-s) * G p.2))
      (volume.prod volume) := by
  obtain ⟨B, hB⟩ := integral_abs_riesz_mul_le hd hs0 hsd hG hQ
  have hm : AEStronglyMeasurable
      (fun p : (E d) × (E d) => F p.1 * (‖p.1 - p.2‖ ^ (-s) * G p.2)) (volume.prod volume) := by
    refine hF.aestronglyMeasurable.comp_fst.mul ?_
    exact (((continuous_fst.sub continuous_snd).norm.measurable.pow_const _
      ).aestronglyMeasurable).mul hG.aestronglyMeasurable.comp_snd
  rw [integrable_prod_iff hm]
  refine ⟨Filter.Eventually.of_forall fun x =>
    (integrable_riesz_mul hd hs0 hsd hG hQ x).const_mul (F x), ?_⟩
  refine Integrable.mono' (hF.norm.mul_const B) hm.norm.integral_prod_right' ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have : (fun y => ‖F x * (‖x - y‖ ^ (-s) * G y)‖) = fun y => ‖F x‖ * ‖‖x - y‖ ^ (-s) * G y‖ :=
    funext fun y => norm_mul _ _
  simp only [this, integral_const_mul]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
    (integral_nonneg fun y => norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

/-! ### Source-shaped and consumer-shaped statements -/

/-- **`pr:euclidean-bulk#riesz-kernel-positive-definite`** (source L2383–L2390), source form:
`G(z) = b|z|^{-s}` is positive semidefinite on `L²(σ)`, `σ = q dx` with `0 ≤ q ≤ Q`,
`q ∈ L¹`: for `f` with `∫ f² q < ∞`, the double integral
`∬ f(x) q(x) G(x−y) f(y) q(y) dx dy` converges absolutely and is `≥ 0`. -/
theorem riesz_kernel_psd_density (hd : 1 ≤ d) {s b : ℝ} (hs : 0 < s) (hsd : s < d)
    (hb : 0 ≤ b) {q : (E d) → ℝ} (hq0 : ∀ x, 0 ≤ q x) {Q : ℝ} (hqQ : ∀ x, q x ≤ Q)
    (hqi : Integrable q) {f : (E d) → ℝ} (hfm : AEStronglyMeasurable f volume)
    (hf2 : Integrable (fun x => f x ^ 2 * q x)) :
    Integrable (fun p : (E d) × (E d) =>
        f p.1 * q p.1 * (b * ‖p.1 - p.2‖ ^ (-s)) * (f p.2 * q p.2)) (volume.prod volume) ∧
      0 ≤ ∫ p : (E d) × (E d), f p.1 * q p.1 * (b * ‖p.1 - p.2‖ ^ (-s)) * (f p.2 * q p.2)
        ∂(volume.prod volume) := by
  have hQ : ∀ y, |q y| ≤ Q := fun y => by rw [abs_of_nonneg (hq0 y)]; exact hqQ y
  set h : (E d) → ℝ := fun x => f x * q x with hhdef
  have hhm : AEStronglyMeasurable h volume := hfm.mul hqi.aestronglyMeasurable
  -- `fq ∈ L¹`: `|f| q ≤ (f² q + q)/2`
  have hh : Integrable h := by
    refine Integrable.mono' ((hf2.add hqi).div_const 2) hhm
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [hhdef, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq0 x), Pi.add_apply]
    have h1 : |f x| ≤ (f x ^ 2 + 1) / 2 := by
      nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)]
    have := mul_le_mul_of_nonneg_right h1 (hq0 x)
    linarith
  -- Schur: `|h(x) h(y)| K ≤ (A(x,y) + A(y,x))/2`, `A(x,y) = f(x)² q(x) · K q(y)`
  have hA : Integrable (fun p : (E d) × (E d) =>
      f p.1 ^ 2 * q p.1 * (‖p.1 - p.2‖ ^ (-s) * q p.2)) (volume.prod volume) :=
    integrable_prod_riesz hd hs.le hsd hf2 hqi hQ
  have hA' : Integrable (fun p : (E d) × (E d) =>
      f p.2 ^ 2 * q p.2 * (‖p.2 - p.1‖ ^ (-s) * q p.1)) (volume.prod volume) := hA.swap
  have hH : Integrable (fun p : (E d) × (E d) => h p.1 * h p.2 * ‖p.1 - p.2‖ ^ (-s))
      (volume.prod volume) := by
    refine Integrable.mono' ((hA.add hA').div_const 2)
      (aestronglyMeasurable_riesz_prod hhm) (Filter.Eventually.of_forall fun p => ?_)
    have hk0 : 0 ≤ ‖p.1 - p.2‖ ^ (-s) := Real.rpow_nonneg (norm_nonneg _) _
    have hq1 := hq0 p.1
    have hq2 := hq0 p.2
    simp only [hhdef, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0, abs_of_nonneg hq1,
      abs_of_nonneg hq2, Pi.add_apply, norm_sub_rev p.2 p.1]
    have hab : |f p.1| * |f p.2| ≤ (f p.1 ^ 2 + f p.2 ^ 2) / 2 := by
      nlinarith [sq_nonneg (|f p.1| - |f p.2|), sq_abs (f p.1), sq_abs (f p.2)]
    have hw : 0 ≤ q p.1 * q p.2 * ‖p.1 - p.2‖ ^ (-s) := mul_nonneg (mul_nonneg hq1 hq2) hk0
    have := mul_le_mul_of_nonneg_right hab hw
    nlinarith
  have heq : (fun p : (E d) × (E d) =>
      f p.1 * q p.1 * (b * ‖p.1 - p.2‖ ^ (-s)) * (f p.2 * q p.2)) =
      fun p => b * (h p.1 * h p.2 * ‖p.1 - p.2‖ ^ (-s)) := by
    funext p; simp only [hhdef]; ring
  rw [heq]
  refine ⟨hH.const_mul b, ?_⟩
  rw [integral_const_mul]
  exact mul_nonneg hb (riesz_kernel_psd_prod hd hs hh hH)

/-- **`pr:euclidean-bulk#riesz-kernel-positive-definite`**, literal `L²(σ)` form: with
`σ = q dx` (`q` measurable, `0 ≤ q ≤ Q`, `q ∈ L¹`), the kernel `G(x−y) = b|x−y|^{-s}` is
positive semidefinite on `L²(σ)`: for `f ∈ L²(σ)` (represented by a Lebesgue-a.e. measurable
function), `f(x) G(x−y) f(y)` is `σ⊗σ`-integrable with nonnegative integral. -/
theorem riesz_kernel_psd_L2 (hd : 1 ≤ d) {s b : ℝ} (hs : 0 < s) (hsd : s < d)
    (hb : 0 ≤ b) {q : (E d) → ℝ} (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) {Q : ℝ}
    (hqQ : ∀ x, q x ≤ Q) (hqi : Integrable q) {f : (E d) → ℝ}
    (hfm : AEStronglyMeasurable f volume)
    (hf : MemLp f 2 (volume.withDensity fun x => ENNReal.ofReal (q x))) :
    Integrable (fun p : (E d) × (E d) => f p.1 * (b * ‖p.1 - p.2‖ ^ (-s)) * f p.2)
        ((volume.withDensity fun x => ENNReal.ofReal (q x)).prod
          (volume.withDensity fun x => ENNReal.ofReal (q x))) ∧
      0 ≤ ∫ p : (E d) × (E d), f p.1 * (b * ‖p.1 - p.2‖ ^ (-s)) * f p.2
        ∂((volume.withDensity fun x => ENNReal.ofReal (q x)).prod
          (volume.withDensity fun x => ENNReal.ofReal (q x))) := by
  set qn : (E d) → ℝ≥0 := fun x => Real.toNNReal (q x) with hqn
  have hqnm : Measurable qn := hqm.real_toNNReal
  have hqn' : ∀ x, (qn x : ℝ) = q x := fun x => Real.coe_toNNReal _ (hq0 x)
  have hσ : (volume.withDensity fun x => ENNReal.ofReal (q x)) =
      volume.withDensity fun x => ((qn x : ℝ≥0) : ℝ≥0∞) := rfl
  have hprod : (volume.withDensity fun x => ENNReal.ofReal (q x)).prod
      (volume.withDensity fun x => ENNReal.ofReal (q x)) =
      (volume.prod volume).withDensity
        fun z : (E d) × (E d) => ((qn z.1 * qn z.2 : ℝ≥0) : ℝ≥0∞) := by
    rw [hσ, prod_withDensity hqnm.coe_nnreal_ennreal hqnm.coe_nnreal_ennreal]
    simp only [ENNReal.coe_mul]
  have hpm : Measurable fun z : (E d) × (E d) => qn z.1 * qn z.2 :=
    (hqnm.comp measurable_fst).mul (hqnm.comp measurable_snd)
  -- `f ∈ L²(σ)` gives `∫ f² q < ∞`
  have hf2 : Integrable (fun x => f x ^ 2 * q x) := by
    have hfσ : AEStronglyMeasurable f (volume.withDensity fun x => ENNReal.ofReal (q x)) :=
      hfm.mono_ac (withDensity_absolutelyContinuous _ _)
    have h1 := (memLp_two_iff_integrable_sq hfσ).1 hf
    rw [hσ, integrable_withDensity_iff_integrable_smul hqnm] at h1
    refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, hqn']
    ring
  obtain ⟨hI, hP⟩ := riesz_kernel_psd_density hd hs hsd hb hq0 hqQ hqi hfm hf2
  have heq : (fun z : (E d) × (E d) => (qn z.1 * qn z.2) • (f z.1 * (b * ‖z.1 - z.2‖ ^ (-s)) *
      f z.2)) = fun z => f z.1 * q z.1 * (b * ‖z.1 - z.2‖ ^ (-s)) * (f z.2 * q z.2) := by
    funext z
    simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, hqn']
    ring
  rw [hprod, integrable_withDensity_iff_integrable_smul hpm,
    integral_withDensity_eq_integral_smul hpm, heq]
  exact ⟨hI, hP⟩

/-- **Consumer form** (the body of the E-11 premise `RieszKernelPSD d s b` with `rieszConv`,
`rieszG` unfolded): for bounded integrable `h`, `0 ≤ ∫ h(x) (∫ b|x−y|^{-s} h(y) dy) dx`.
Covers `0 ≤ s < d` (the case `s = 0` is `b (∫ h)² ≥ 0`). -/
theorem riesz_kernel_psd_bounded (hd : 1 ≤ d) {s b : ℝ} (hs0 : 0 ≤ s) (hsd : s < d)
    (hb : 0 ≤ b) :
    ∀ h : (E d) → ℝ, Measurable h → Integrable h → (∃ C, ∀ x, |h x| ≤ C) →
      0 ≤ ∫ x, h x * ∫ y, b * ‖x - y‖ ^ (-s) * h y := by
  intro h _ hh ⟨C, hC⟩
  rcases hs0.lt_or_eq with hs | hs
  · have hP := integrable_prod_riesz hd hs.le hsd hh hh hC
    have hH : Integrable (fun p : (E d) × (E d) => h p.1 * h p.2 * ‖p.1 - p.2‖ ^ (-s))
        (volume.prod volume) := by
      refine hP.congr (Filter.Eventually.of_forall fun p => ?_)
      simp only; ring
    have hiter : ∫ x, h x * ∫ y, b * ‖x - y‖ ^ (-s) * h y =
        ∫ p : (E d) × (E d), b * (h p.1 * h p.2 * ‖p.1 - p.2‖ ^ (-s))
          ∂(volume.prod volume) := by
      rw [integral_prod _ (hH.const_mul b)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only
      rw [← integral_const_mul]
      congr 1; funext y; ring
    rw [hiter, integral_const_mul]
    exact mul_nonneg hb (riesz_kernel_psd_prod hd hs hh hH)
  · subst hs
    simp only [neg_zero, Real.rpow_zero, mul_one]
    rw [integral_const_mul, integral_mul_const]
    nlinarith [sq_nonneg (∫ x, h x)]

end RieszPoincare.EuclidKernelPSD
