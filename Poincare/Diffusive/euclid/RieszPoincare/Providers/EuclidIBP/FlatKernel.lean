import Tablet.Preamble
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The flat Gibbs pair factor `z ↦ exp(-a |z|^{-s})`

For `a > 0`, `s > 0`, the pair Gibbs factor `exp(-a‖z‖^{-s})`, extended by `0` at `z = 0`,
is a `C¹` function on any real inner product space.  This is the analytic fact replacing the
collision cutoff (source L369–L386): the singular force `|z|^{-s-1}` is absorbed by the
Gibbs factor of the same pair, so the *weighted* density is `C¹` across collisions.
-/

open Filter Topology Set

namespace RieszPoincare.EuclidIBP

/-- One-variable profile: `0` for `u ≤ 0`, `exp(-a u^{-q})` for `u > 0`. -/
noncomputable def flatProfile (a q : ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else Real.exp (-a * u ^ (-q))

/-- Its derivative. -/
noncomputable def flatProfileDeriv (a q : ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else Real.exp (-a * u ^ (-q)) * (-a * (-q * u ^ (-q - 1)))

lemma tendsto_flatProfile_right {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    Tendsto (fun u : ℝ => Real.exp (-a * u ^ (-q))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u ^ (-q)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  have h2 : Tendsto (fun u : ℝ => -a * u ^ (-q)) (𝓝[>] 0) atBot :=
    h1.const_mul_atTop_of_neg (by linarith)
  exact Real.tendsto_exp_atBot.comp h2

lemma tendsto_flatProfileDeriv_right {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    Tendsto (fun u : ℝ => Real.exp (-a * u ^ (-q)) * (-a * (-q * u ^ (-q - 1))))
      (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u ^ (-q)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((q + 1) / q) a ha).comp h1
  have h3 := h2.const_mul (a * q)
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul hu.le]
  have : -q * ((q + 1) / q) = -q - 1 := by field_simp; ring
  rw [this]
  ring

lemma flatProfile_hasDerivAt {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (x : ℝ) :
    HasDerivAt (flatProfile a q) (flatProfileDeriv a q x) x := by
  have hne : ∀ y ≠ (0 : ℝ), HasDerivAt (flatProfile a q) (flatProfileDeriv a q y) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with hy | hy
    · have hev : flatProfile a q =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hy] with u (hu : u < 0)
        simp [flatProfile, hu.le]
      have : flatProfileDeriv a q y = 0 := by simp [flatProfileDeriv, hy.le]
      rw [this]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
    · have hev : flatProfile a q =ᶠ[𝓝 y] fun u => Real.exp (-a * u ^ (-q)) := by
        filter_upwards [Ioi_mem_nhds hy] with u (hu : 0 < u)
        simp [flatProfile, not_le.mpr hu]
      have : flatProfileDeriv a q y = Real.exp (-a * y ^ (-q)) * (-a * (-q * y ^ (-q - 1))) := by
        simp [flatProfileDeriv, not_le.mpr hy]
      rw [this]
      have hr : HasDerivAt (fun u : ℝ => u ^ (-q)) (-q * y ^ (-q - 1)) y :=
        Real.hasDerivAt_rpow_const (Or.inl hy.ne')
      exact ((hr.const_mul (-a)).exp).congr_of_eventuallyEq hev
  rcases ne_or_eq x 0 with hx | rfl
  · exact hne x hx
  refine hasDerivAt_of_hasDerivAt_of_ne hne ?_ ?_
  · rw [ContinuousAt, ← nhdsLE_sup_nhdsGT]
    have h0 : flatProfile a q 0 = 0 := by simp [flatProfile]
    rw [h0]
    refine Tendsto.sup ?_ ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : u ≤ 0)
      simp [flatProfile, hu]
    · refine (tendsto_flatProfile_right ha hq).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      simp [flatProfile, not_le.mpr hu]
  · rw [ContinuousAt, ← nhdsLE_sup_nhdsGT]
    have h0 : flatProfileDeriv a q 0 = 0 := by simp [flatProfileDeriv]
    rw [h0]
    refine Tendsto.sup ?_ ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : u ≤ 0)
      simp [flatProfileDeriv, hu]
    · refine (tendsto_flatProfileDeriv_right ha hq).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      simp [flatProfileDeriv, not_le.mpr hu]

lemma continuous_flatProfileDeriv {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    Continuous (flatProfileDeriv a q) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : flatProfileDeriv a q =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with u (hu : u < 0)
      simp [flatProfileDeriv, hu.le]
    exact (continuousAt_const.congr hev.symm)
  · rw [ContinuousAt, ← nhdsLE_sup_nhdsGT]
    have h0 : flatProfileDeriv a q 0 = 0 := by simp [flatProfileDeriv]
    rw [h0]
    refine Tendsto.sup ?_ ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : u ≤ 0)
      simp [flatProfileDeriv, hu]
    · refine (tendsto_flatProfileDeriv_right ha hq).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      simp [flatProfileDeriv, not_le.mpr hu]
  · have hev : flatProfileDeriv a q =ᶠ[𝓝 x]
        fun u => Real.exp (-a * u ^ (-q)) * (-a * (-q * u ^ (-q - 1))) := by
      filter_upwards [Ioi_mem_nhds hx] with u (hu : 0 < u)
      simp [flatProfileDeriv, not_le.mpr hu]
    refine ContinuousAt.congr ?_ hev.symm
    have hc1 : ContinuousAt (fun u : ℝ => u ^ (-q)) x :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')
    have hc2 : ContinuousAt (fun u : ℝ => u ^ (-q - 1)) x :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')
    exact ((continuousAt_const.mul hc1).rexp).mul
      (continuousAt_const.mul (continuousAt_const.mul hc2))

theorem contDiff_flatProfile {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ContDiff ℝ 1 (flatProfile a q) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (flatProfile_hasDerivAt ha hq x).differentiableAt, ?_⟩
  have : deriv (flatProfile a q) = flatProfileDeriv a q :=
    funext fun x => (flatProfile_hasDerivAt ha hq x).deriv
  rw [this]
  exact continuous_flatProfileDeriv ha hq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The flat pair factor `z ↦ exp(-a‖z‖^{-s})` (and `0` at `z = 0`). -/
noncomputable def flatPairFactor (a s : ℝ) (z : E) : ℝ :=
  flatProfile a (s / 2) (‖z‖ ^ 2)

theorem contDiff_flatPairFactor {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ContDiff ℝ 1 (flatPairFactor (E := E) a s) :=
  (contDiff_flatProfile ha (by linarith)).comp (contDiff_norm_sq ℝ)

omit [InnerProductSpace ℝ E] in
lemma flatPairFactor_zero (a s : ℝ) : flatPairFactor (E := E) a s 0 = 0 := by
  simp [flatPairFactor, flatProfile]

omit [InnerProductSpace ℝ E] in
lemma flatPairFactor_of_ne {a s : ℝ} {z : E} (hz : z ≠ 0) :
    flatPairFactor a s z = Real.exp (-a * ‖z‖ ^ (-s)) := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h2 : ¬ (‖z‖ ^ 2 ≤ 0) := not_le.mpr (by positivity)
  simp only [flatPairFactor, flatProfile, h2, if_false]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  congr 1
  push_cast
  ring

omit [InnerProductSpace ℝ E] in
lemma flatPairFactor_nonneg (a s : ℝ) (z : E) : 0 ≤ flatPairFactor a s z := by
  unfold flatPairFactor flatProfile
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

end RieszPoincare.EuclidIBP
