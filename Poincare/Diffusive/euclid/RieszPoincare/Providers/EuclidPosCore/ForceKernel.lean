import RieszPoincare.Providers.EuclidPosCore.Mollify
import RieszPoincare.Providers.EuclidLimFirst.ThetaPair

/-!
# The Riesz force kernel and its smoothings

* `kG s b z = −bs|z|^{−s−2} z = ∇g(z)` (`z ≠ 0`), `‖kG z‖ = bs|z|^{−s−1}`;
* `gR s b r z = b(|z|²+r²)^{−s/2}` (smooth, `≤ g`, `→ g`), with gradient
  `kR s b r z = −bs(|z|²+r²)^{−s/2−1} z`, `‖kR z‖ ≤ bs|z|^{−s−1}`, `‖kR z‖ ≤ bs r^{−s−1}`;
* oddness and `∫_{B₁} kR = 0`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidLimFirst

variable {d : ℕ}

/-- `∇g(z) = −bs|z|^{−s−2} z`. -/
noncomputable def kG (s b : ℝ) (z : OneParticle d) : OneParticle d :=
  (-(b * s) * ‖z‖ ^ (-s - 2)) • z

/-- The smoothed kernel `gR(z) = b(|z|²+r²)^{−s/2}`. -/
noncomputable def gR (s b r : ℝ) (z : OneParticle d) : ℝ := b * (‖z‖ ^ 2 + r ^ 2) ^ (-s / 2)

/-- Its gradient `kR(z) = −bs(|z|²+r²)^{−s/2−1} z`. -/
noncomputable def kR (s b r : ℝ) (z : OneParticle d) : OneParticle d :=
  (-(b * s) * (‖z‖ ^ 2 + r ^ 2) ^ (-s / 2 - 1)) • z

lemma gradient_rieszG_eq_kG (s b : ℝ) {z : OneParticle d} (hz : z ≠ 0) :
    gradient (rieszG s b) z = kG s b z := gradient_rieszG s b hz

lemma kG_neg (s b : ℝ) (z : OneParticle d) : kG s b (-z) = -kG s b z := by
  simp [kG, norm_neg, smul_neg]

lemma kR_neg (s b r : ℝ) (z : OneParticle d) : kR s b r (-z) = -kR s b r z := by
  simp [kR, norm_neg, smul_neg]

lemma kR_zero (s b r : ℝ) : kR s b r (0 : OneParticle d) = 0 := by simp [kR]

lemma sq_rpow_eq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ 2) ^ a = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma norm_kG {s b : ℝ} (hs : 0 < s) (hb : 0 < b) {z : OneParticle d} (hz : z ≠ 0) :
    ‖kG s b z‖ = b * s * ‖z‖ ^ (-s - 1) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [kG, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < b * s),
    abs_of_pos (Real.rpow_pos_of_pos hz' _), mul_assoc, ← Real.rpow_add_one hz'.ne']
  ring_nf

/-- `(|z|²+r²)^a |z| ≤ |z|^{2a+1}` for `a ≤ 0`. -/
lemma rpow_add_sq_mul_le {a r : ℝ} (ha : a ≤ 0) {z : OneParticle d} (hz : z ≠ 0) :
    (‖z‖ ^ 2 + r ^ 2) ^ a * ‖z‖ ≤ ‖z‖ ^ (2 * a + 1) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : (‖z‖ ^ 2 + r ^ 2) ^ a ≤ (‖z‖ ^ 2) ^ a :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg r]) ha
  rw [sq_rpow_eq hz'.le, Real.rpow_add_one hz'.ne'] at *
  exact mul_le_mul_of_nonneg_right h1 hz'.le

lemma norm_kR_le {s b r : ℝ} (hs : 0 < s) (hb : 0 < b) (z : OneParticle d) :
    ‖kR s b r z‖ ≤ b * s * ‖z‖ ^ (-s - 1) := by
  by_cases hz : z = 0
  · subst hz; simp [kR_zero]; positivity
  rw [kR, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < b * s),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := rpow_add_sq_mul_le (r := r) (a := -s / 2 - 1) (by linarith) hz
  have e : 2 * (-s / 2 - 1) + 1 = -s - 1 := by ring
  rwa [e] at this

lemma norm_kG_le {s b : ℝ} (hs : 0 < s) (hb : 0 < b) (z : OneParticle d) :
    ‖kG s b z‖ ≤ b * s * ‖z‖ ^ (-s - 1) := by
  by_cases hz : z = 0
  · subst hz; simp [kG]; positivity
  exact (norm_kG hs hb hz).le

lemma norm_kR_le_bdd {s b r : ℝ} (hs : 0 < s) (hb : 0 < b) (hr : 0 < r) (z : OneParticle d) :
    ‖kR s b r z‖ ≤ b * s * r ^ (-s - 1) := by
  rw [kR, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < b * s),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set B := ‖z‖ ^ 2 + r ^ 2
  have hB : r ^ 2 ≤ B := by simp only [B]; nlinarith [sq_nonneg ‖z‖]
  have hBp : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hz : ‖z‖ ≤ B ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by simp only [B]; nlinarith [sq_nonneg r])
  calc B ^ (-s / 2 - 1) * ‖z‖ ≤ B ^ (-s / 2 - 1) * B ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hBp.le _)
    _ = B ^ ((-s - 1) / 2) := by rw [← Real.rpow_add hBp]; ring_nf
    _ ≤ (r ^ 2) ^ ((-s - 1) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hB (by linarith)
    _ = r ^ (-s - 1) := by rw [sq_rpow_eq hr.le]; ring_nf

lemma norm_kR_le_one {s b r : ℝ} (hs : 0 < s) (hb : 0 < b) {z : OneParticle d}
    (hz : 1 ≤ ‖z‖) : ‖kR s b r z‖ ≤ b * s := by
  refine (norm_kR_le hs hb z).trans ?_
  have : ‖z‖ ^ (-s - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz (by linarith)
  have h0 : 0 < b * s := by positivity
  nlinarith

lemma norm_kG_le_one {s b : ℝ} (hs : 0 < s) (hb : 0 < b) {z : OneParticle d}
    (hz : 1 ≤ ‖z‖) : ‖kG s b z‖ ≤ b * s := by
  refine (norm_kG_le hs hb z).trans ?_
  have : ‖z‖ ^ (-s - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz (by linarith)
  have h0 : 0 < b * s := by positivity
  nlinarith

lemma continuous_kR {s b r : ℝ} (hr : 0 < r) : Continuous (kR (d := d) s b r) := by
  unfold kR
  have h1 : Continuous fun z : OneParticle d => (‖z‖ ^ 2 + r ^ 2) ^ (-s / 2 - 1) :=
    (by fun_prop : Continuous fun z : OneParticle d => ‖z‖ ^ 2 + r ^ 2).rpow_const
      fun z => Or.inl (by positivity)
  exact (continuous_const.mul h1).smul continuous_id

lemma measurable_kG (s b : ℝ) : Measurable (kG (d := d) s b) := by
  unfold kG
  exact (measurable_const.mul (measurable_norm.pow_const _)).smul measurable_id

/-- `kR → kG` as `r → 0`, off the origin. -/
lemma tendsto_kR {s b : ℝ} {z : OneParticle d} (hz : z ≠ 0) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) : Tendsto (fun n => kR s b (r n) z) atTop (𝓝 (kG s b z)) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : Tendsto (fun n => ‖z‖ ^ 2 + r n ^ 2) atTop (𝓝 (‖z‖ ^ 2 + 0 ^ 2)) :=
    tendsto_const_nhds.add (hr.pow 2)
  have h2 := h1.rpow_const (p := -s / 2 - 1) (Or.inl (by positivity))
  simp only [zero_pow two_ne_zero, add_zero] at h2
  rw [sq_rpow_eq hz'.le] at h2
  have e : 2 * (-s / 2 - 1) = -s - 2 := by ring
  rw [e] at h2
  exact ((tendsto_const_nhds.mul h2).smul tendsto_const_nhds)

lemma gR_nonneg {s b r : ℝ} (hb : 0 ≤ b) (z : OneParticle d) : 0 ≤ gR s b r z :=
  mul_nonneg hb (Real.rpow_nonneg (by positivity) _)

lemma gR_le {s b r : ℝ} (hs : 0 < s) (hb : 0 < b) (z : OneParticle d) (hz : z ≠ 0) :
    gR s b r z ≤ rieszG s b z := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  unfold gR rieszG
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  have h1 : (‖z‖ ^ 2 + r ^ 2) ^ (-s / 2) ≤ (‖z‖ ^ 2) ^ (-s / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg r]) (by linarith)
  rw [sq_rpow_eq hz'.le, show 2 * (-s / 2) = -s by ring] at h1
  exact h1

lemma gR_le_bdd {s b r : ℝ} (hs : 0 < s) (hb : 0 < b) (hr : 0 < r) (z : OneParticle d) :
    gR s b r z ≤ b * r ^ (-s) := by
  unfold gR
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  have h1 : (‖z‖ ^ 2 + r ^ 2) ^ (-s / 2) ≤ (r ^ 2) ^ (-s / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg ‖z‖]) (by linarith)
  rw [sq_rpow_eq hr.le, show 2 * (-s / 2) = -s by ring] at h1
  exact h1

lemma continuous_gR {s b r : ℝ} (hr : 0 < r) : Continuous (gR (d := d) s b r) := by
  unfold gR
  exact continuous_const.mul ((by fun_prop : Continuous fun z : OneParticle d =>
    ‖z‖ ^ 2 + r ^ 2).rpow_const fun z => Or.inl (by positivity))

lemma tendsto_gR {s b : ℝ} {z : OneParticle d} (hz : z ≠ 0) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) : Tendsto (fun n => gR s b (r n) z) atTop (𝓝 (rieszG s b z)) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : Tendsto (fun n => ‖z‖ ^ 2 + r n ^ 2) atTop (𝓝 (‖z‖ ^ 2 + 0 ^ 2)) :=
    tendsto_const_nhds.add (hr.pow 2)
  have h2 := h1.rpow_const (p := -s / 2) (Or.inl (by positivity))
  simp only [zero_pow two_ne_zero, add_zero] at h2
  rw [sq_rpow_eq hz'.le] at h2
  have e : 2 * (-s / 2) = -s := by ring
  rw [e] at h2
  exact tendsto_const_nhds.mul h2

/-- The derivative of the smoothed kernel. -/
lemma hasFDerivAt_gR {s b r : ℝ} (hr : 0 < r) (z : OneParticle d) :
    HasFDerivAt (gR s b r) (innerSL ℝ (kR s b r z)) z := by
  have h1 : HasFDerivAt (fun z : OneParticle d => ‖z‖ ^ 2 + r ^ 2)
      (2 • (innerSL ℝ z).comp (ContinuousLinearMap.id ℝ _)) z :=
    ((hasFDerivAt_id z).norm_sq).add_const _
  have h2 := (h1.rpow_const (p := -s / 2) (Or.inl (by positivity))).const_mul b
  refine h2.congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_comp', Pi.smul_apply,
    Function.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, kR,
    real_inner_smul_left]
  ring_nf

lemma fderiv_gR_apply {s b r : ℝ} (hr : 0 < r) (z w : OneParticle d) :
    fderiv ℝ (gR s b r) z w = ⟪kR s b r z, w⟫ := by
  rw [(hasFDerivAt_gR hr z).fderiv, innerSL_apply_apply]

lemma contDiff_gR {s b r : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (gR (d := d) s b r) := by
  unfold gR
  refine contDiff_const.mul ?_
  exact (contDiff_norm_sq ℝ |>.add contDiff_const).rpow_const_of_ne fun z => by positivity

/-- `∫_{B₁} kR = 0` (oddness). -/
lemma integral_ball_kR (s b r : ℝ) :
    ∫ z in ball (0 : OneParticle d) 1, kR s b r z = 0 := by
  have h := integral_neg_eq_self (fun z : OneParticle d => (ball (0 : OneParticle d) 1).indicator
    (kR s b r) z) volume
  have e : ∀ z : OneParticle d, (ball (0 : OneParticle d) 1).indicator (kR s b r) (-z) =
      -(ball (0 : OneParticle d) 1).indicator (kR s b r) z := by
    intro z
    by_cases hz : z ∈ ball (0 : OneParticle d) 1
    · have hz' : -z ∈ ball (0 : OneParticle d) 1 := by simpa using hz
      rw [indicator_of_mem hz, indicator_of_mem hz', kR_neg]
    · have hz' : -z ∉ ball (0 : OneParticle d) 1 := by simpa using hz
      rw [indicator_of_notMem hz, indicator_of_notMem hz', neg_zero]
  simp only [e, integral_neg] at h
  rw [← integral_indicator measurableSet_ball]
  set I := ∫ z, (ball (0 : OneParticle d) 1).indicator (kR s b r) z
  have h2 : (2 : ℝ) • I = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    simp
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end RieszPoincare.EuclidPosCore
