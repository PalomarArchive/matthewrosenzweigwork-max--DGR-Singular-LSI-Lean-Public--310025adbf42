module

public import Mathlib
public import UniformLSI.Lib.Sparse.Hess
public import UniformLSI.Lib.Sparse.Count

/-!
# Mollification on the torus at scale `δ`

`mol δ G x = ∫ ρ_δ(w) G(x - w) dw` with `ρ_δ(w) = δ^{-d} ρ_1(w/δ)` a normalized bump of radius `δ`.
In the chart it is a convolution, hence smooth, with `|∇ mol δ G| ≤ C δ⁻¹ sup |G|`, and it equals
`G` where `G` is constant on the `δ`-ball.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff Convolution

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Mobile UniformLSI.Lib.PosSplit

noncomputable section

variable {d : ℕ}

/-- The unit bump. -/
def bump1 (d : ℕ) : ContDiffBump (0 : Eucl d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The normalized unit bump `ρ_1`. -/
def rho1 (d : ℕ) : Eucl d → ℝ := (bump1 d).normed volume

/-- `ρ_δ(w) = δ^{-d} ρ_1(δ⁻¹ w)`. -/
def rhoS (d : ℕ) (δ : ℝ) (w : Eucl d) : ℝ := δ⁻¹ ^ d * rho1 d (δ⁻¹ • w)

/-- The mollification of a torus function at scale `δ`. -/
def mol (δ : ℝ) (G : Torus d → ℝ) (x : Torus d) : ℝ :=
  ∫ w, rhoS d δ w * G (x - liftE d w)

theorem rho1_nonneg (w : Eucl d) : 0 ≤ rho1 d w := (bump1 d).nonneg_normed w

theorem rho1_eq_zero {w : Eucl d} (hw : 1 ≤ ‖w‖) : rho1 d w = 0 := by
  have h := (bump1 d).support_normed_eq (μ := (volume : Measure (Eucl d)))
  by_contra hne
  have hmem : w ∈ Function.support (rho1 d) := hne
  unfold rho1 at hmem
  rw [h, Metric.mem_ball, dist_zero_right] at hmem
  exact absurd hmem (not_lt.2 (by simpa [bump1] using hw))

theorem contDiff_rho1 : ContDiff ℝ ∞ (rho1 d) := (bump1 d).contDiff_normed

theorem integral_rho1 : ∫ w, rho1 d w = 1 := (bump1 d).integral_normed

theorem rhoS_nonneg {δ : ℝ} (hδ : 0 < δ) (w : Eucl d) : 0 ≤ rhoS d δ w := by
  unfold rhoS
  exact mul_nonneg (pow_nonneg (inv_nonneg.2 hδ.le) _) (rho1_nonneg _)

theorem rhoS_eq_zero {δ : ℝ} (hδ : 0 < δ) {w : Eucl d} (hw : δ ≤ ‖w‖) : rhoS d δ w = 0 := by
  unfold rhoS
  rw [rho1_eq_zero, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ), inv_mul_eq_div, le_div_iff₀ hδ,
    one_mul]
  exact hw

theorem contDiff_rhoS (δ : ℝ) : ContDiff ℝ ∞ (rhoS d δ) := by
  unfold rhoS
  exact contDiff_const.mul (contDiff_rho1.comp (contDiff_const_smul _))

theorem hasCompactSupport_rhoS {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (rhoS d δ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Eucl d) δ) fun w hw => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
  exact rhoS_eq_zero hδ hw.le

theorem integral_rhoS {δ : ℝ} (hδ : 0 < δ) : ∫ w, rhoS d δ w = 1 := by
  unfold rhoS
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ hδ.le, integral_rho1,
    finrank_euclideanSpace_fin, smul_eq_mul, mul_one, inv_pow, inv_mul_cancel₀]
  exact pow_ne_zero _ hδ.ne'

theorem integrable_rhoS {δ : ℝ} (hδ : 0 < δ) : Integrable (rhoS d δ) :=
  (contDiff_rhoS δ).continuous.integrable_of_hasCompactSupport (hasCompactSupport_rhoS hδ)

theorem hasFDerivAt_rhoS {δ : ℝ} (w : Eucl d) :
    HasFDerivAt (rhoS d δ) ((δ⁻¹ ^ d * δ⁻¹) • fderiv ℝ (rho1 d) (δ⁻¹ • w)) w := by
  have h1 : HasFDerivAt (fun w : Eucl d => δ⁻¹ • w) (δ⁻¹ • ContinuousLinearMap.id ℝ (Eucl d)) w :=
    (hasFDerivAt_id w).const_smul δ⁻¹
  have h2 := ((contDiff_rho1 (d := d)).differentiable (by simp) (δ⁻¹ • w)).hasFDerivAt.comp w h1
  have h3 := h2.const_mul (δ⁻¹ ^ d)
  have h4 : (δ⁻¹ ^ d * δ⁻¹) • fderiv ℝ (rho1 d) (δ⁻¹ • w) = δ⁻¹ ^ d •
      (fderiv ℝ (rho1 d) (δ⁻¹ • w)).comp (δ⁻¹ • ContinuousLinearMap.id ℝ (Eucl d)) := by
    ext v
    simp [smul_eq_mul]
    ring
  rw [h4]
  exact h3

theorem fderiv_rhoS {δ : ℝ} (w : Eucl d) :
    fderiv ℝ (rhoS d δ) w = (δ⁻¹ ^ d * δ⁻¹) • fderiv ℝ (rho1 d) (δ⁻¹ • w) :=
  (hasFDerivAt_rhoS w).fderiv

/-- `∫ |∇ρ_1|`. -/
def C1 (d : ℕ) : ℝ := ∫ w, ‖fderiv ℝ (rho1 d) w‖

theorem C1_nonneg : 0 ≤ C1 d := integral_nonneg fun _ => norm_nonneg _

theorem integral_norm_fderiv_rhoS {δ : ℝ} (hδ : 0 < δ) :
    ∫ w, ‖fderiv ℝ (rhoS d δ) w‖ = δ⁻¹ * C1 d := by
  simp_rw [fderiv_rhoS, norm_smul, Real.norm_eq_abs]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg _ (fun w => ‖fderiv ℝ (rho1 d) w‖) hδ.le,
    finrank_euclideanSpace_fin, smul_eq_mul, C1, abs_of_nonneg (by positivity)]
  have : δ ^ d ≠ 0 := pow_ne_zero _ hδ.ne'
  field_simp
  rw [one_div, inv_pow, inv_mul_cancel₀ this, one_mul]

theorem integrable_norm_fderiv_rhoS {δ : ℝ} (hδ : 0 < δ) :
    Integrable fun w => ‖fderiv ℝ (rhoS d δ) w‖ := by
  have hc : Continuous (fderiv ℝ (rhoS d δ)) := (contDiff_rhoS δ).continuous_fderiv (by simp)
  exact (hc.norm.integrable_of_hasCompactSupport ((hasCompactSupport_rhoS hδ).fderiv (𝕜 := ℝ)).norm)

theorem continuous_liftE : Continuous (liftE d) := by
  unfold liftE liftTorus
  exact continuous_pi fun j =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))

theorem chartFn_mol (δ : ℝ) (G : Torus d → ℝ) :
    chartFn (mol δ G) = rhoS d δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] chartFn G := by
  funext v
  simp only [chartFn, mol, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    liftE_sub]

theorem locallyIntegrable_of_bdd {F : Eucl d → ℝ} (hm : Measurable F) {M : ℝ}
    (hb : ∀ w, |F w| ≤ M) : LocallyIntegrable F volume := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  have : IsFiniteMeasure (volume.restrict (Metric.ball x 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  exact Integrable.of_bound hm.aestronglyMeasurable M
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hb w)

theorem integrable_rhoS_mul {δ : ℝ} (hδ : 0 < δ) {F : Eucl d → ℝ} (hm : Measurable F) {M : ℝ}
    (hb : ∀ w, |F w| ≤ M) : Integrable fun w => rhoS d δ w * F w := by
  refine (integrable_rhoS hδ).mul_bdd hm.aestronglyMeasurable (c := M)
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]; exact hb w

theorem contDiff_chartFn_mol {δ : ℝ} (hδ : 0 < δ) {G : Torus d → ℝ} (hG : Measurable G) {M : ℝ}
    (hb : ∀ y, |G y| ≤ M) : ContDiff ℝ ∞ (chartFn (mol δ G)) := by
  rw [chartFn_mol]
  exact (hasCompactSupport_rhoS hδ).contDiff_convolution_left _ (contDiff_rhoS δ)
    (locallyIntegrable_of_bdd (hG.comp continuous_liftE.measurable) fun w => hb _)

theorem norm_fderiv_mol_le {δ : ℝ} (hδ : 0 < δ) {G : Torus d → ℝ} (hG : Measurable G) {M : ℝ}
    (hb : ∀ y, |G y| ≤ M) (v : Eucl d) :
    ‖fderiv ℝ (chartFn (mol δ G)) v‖ ≤ δ⁻¹ * C1 d * M := by
  have hgm : Measurable (chartFn G) := hG.comp continuous_liftE.measurable
  have hloc := locallyIntegrable_of_bdd hgm (M := M) fun w => hb _
  rw [chartFn_mol, ((hasCompactSupport_rhoS hδ).hasFDerivAt_convolution_left _
    ((contDiff_rhoS δ).of_le (by simp)) hloc v).fderiv, convolution_def]
  have h1 : ∀ (A : Eucl d →L[ℝ] ℝ) (b : ℝ),
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL (Eucl d) A b = b • A := by
    intro A b
    ext x
    simp [ContinuousLinearMap.precompL, mul_comm]
  refine (norm_integral_le_of_norm_le ((integrable_norm_fderiv_rhoS hδ).mul_const M)
    (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
  · rw [h1, norm_smul, mul_comm]
    have h2 : ‖chartFn G (v - t)‖ ≤ M := by rw [Real.norm_eq_abs]; exact hb _
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  · rw [integral_mul_const, integral_norm_fderiv_rhoS hδ]

theorem mol_nonneg {δ : ℝ} (hδ : 0 < δ) {G : Torus d → ℝ} (h0 : ∀ y, 0 ≤ G y) (x : Torus d) :
    0 ≤ mol δ G x :=
  integral_nonneg fun w => mul_nonneg (rhoS_nonneg hδ w) (h0 _)

theorem mol_le_one {δ : ℝ} (hδ : 0 < δ) {G : Torus d → ℝ} (hG : Measurable G)
    (h0 : ∀ y, 0 ≤ G y) (h1 : ∀ y, G y ≤ 1) (x : Torus d) : mol δ G x ≤ 1 := by
  have hm : Measurable fun w => G (x - liftE d w) :=
    hG.comp (measurable_const.sub continuous_liftE.measurable)
  calc mol δ G x ≤ ∫ w, rhoS d δ w := by
        refine integral_mono (integrable_rhoS_mul hδ hm (M := 1) fun w => ?_) (integrable_rhoS hδ)
          fun w => ?_
        · rw [abs_of_nonneg (h0 _)]; exact h1 _
        · exact mul_le_of_le_one_right (rhoS_nonneg hδ w) (h1 _)
    _ = 1 := integral_rhoS hδ

/-- Locality: if `G = c` on the open `δ`-ball around `x`, then `mol δ G x = c`. -/
theorem mol_eq_of_ball {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) {G : Torus d → ℝ} {x : Torus d}
    {c : ℝ} (h : ∀ y, torusDist (y - x) < δ → G y = c) : mol δ G x = c := by
  have e : ∀ w, rhoS d δ w * G (x - liftE d w) = rhoS d δ w * c := by
    intro w
    by_cases hw : δ ≤ ‖w‖
    · rw [rhoS_eq_zero hδ hw, zero_mul, zero_mul]
    · push Not at hw
      rw [h]
      rw [sub_sub_cancel_left, PosSplit.torusDist_neg, torusDist_liftE (hw.le.trans hδ2)]
      exact hw
  unfold mol
  simp_rw [e]
  rw [integral_mul_const, integral_rhoS hδ, one_mul]

theorem measurable_mol_param {α : Type*} [MeasurableSpace α] {δ : ℝ} (G : α → Torus d → ℝ)
    (hG : Measurable fun p : α × Torus d => G p.1 p.2) :
    Measurable fun p : α × Torus d => mol δ (G p.1) p.2 := by
  have hF : Measurable fun q : (α × Torus d) × Eucl d =>
      rhoS d δ q.2 * G q.1.1 (q.1.2 - liftE d q.2) :=
    ((contDiff_rhoS δ).continuous.measurable.comp measurable_snd).mul
      (hG.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub
          (continuous_liftE.measurable.comp measurable_snd))))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

end

end UniformLSI.Lib.Sparse
