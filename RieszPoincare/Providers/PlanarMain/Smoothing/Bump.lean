module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# One-dimensional mollifiers for `th:planar#directional-smoothing` (L5258–L5270)

* `rho n`: the normalized smooth bump on `ℝ` with radii `1/(8(n+1)) < 1/(4(n+1))` (support in
  `(-1/4, 1/4)`, integral `1`, nonnegative);
* `per n`: its periodization on `𝕋 = ℝ/ℤ`, `per n ↑v = rho n (v - k)` whenever `|v - k| < 3/4`;
  `v ↦ per n ↑v` is smooth and `∫_𝕋 per n = 1`;
* `lineConv n h t = ∫ rho n u · h (t - u) du`, the convolution in the coordinate `t`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution

namespace RieszPoincare.Providers.PlanarMain

/-- The bump of radii `1/(8(n+1)) < 1/(4(n+1))`. -/
noncomputable def bumpR (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (8 * ((n : ℝ) + 1))
  rOut := 1 / (4 * ((n : ℝ) + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith

/-- The normalized mollifier `ρ_n`. -/
noncomputable def rho (n : ℕ) : ℝ → ℝ := (bumpR n).normed volume

lemma rho_nonneg (n : ℕ) (v : ℝ) : 0 ≤ rho n v := (bumpR n).nonneg_normed v

lemma contDiff_rho (n : ℕ) : ContDiff ℝ ∞ (rho n) := (bumpR n).contDiff_normed

lemma hasCompactSupport_rho (n : ℕ) : HasCompactSupport (rho n) :=
  (bumpR n).hasCompactSupport_normed

lemma integral_rho (n : ℕ) : ∫ v, rho n v = 1 := (bumpR n).integral_normed

lemma bumpR_rOut_le (n : ℕ) : (bumpR n).rOut ≤ 1 / 4 := by
  show 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / 4
  have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  gcongr; linarith

lemma rho_eq_zero (n : ℕ) {v : ℝ} (hv : 1 / 4 ≤ |v|) : rho n v = 0 := by
  have : v ∉ Function.support (rho n) := by
    rw [rho, (bumpR n).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
    exact (bumpR_rOut_le n).trans hv
  simpa using this

lemma deriv_rho_eq_zero (n : ℕ) {v : ℝ} (hv : 1 / 2 ≤ |v|) : deriv (rho n) v = 0 := by
  have : v ∉ Function.support (deriv (rho n)) := by
    intro h
    have h1 := support_deriv_subset h
    rw [rho, (bumpR n).tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
    linarith [bumpR_rOut_le n]
  simpa using this

/-- The periodization of `ρ_n` on the circle (representatives in `[-1/2, 1/2)`). -/
noncomputable def per (n : ℕ) (θ : UnitAddCircle) : ℝ :=
  rho n (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) θ : ℝ)

lemma per_nonneg (n : ℕ) (θ : UnitAddCircle) : 0 ≤ per n θ := rho_nonneg n _

lemma measurable_per (n : ℕ) : Measurable (per n) :=
  (contDiff_rho n).continuous.measurable.comp
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) (-(1 / 2))).measurable)

/-- `per n ↑v = ρ_n (v - k)` for every integer `k` with `|v - k| < 3/4`. -/
lemma per_coe (n : ℕ) (v : ℝ) (k : ℤ) (hk : |v - k| < 3 / 4) :
    per n (v : UnitAddCircle) = rho n (v - k) := by
  set w : ℝ := (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (v : UnitAddCircle) : ℝ) with hw
  have hwI := (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (v : UnitAddCircle)).2
  have hwv : ((w : ℝ) : UnitAddCircle) = (v : UnitAddCircle) := AddCircle.coe_equivIco
  obtain ⟨k', hk'⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hwv)
  simp only [zsmul_eq_mul, mul_one] at hk'
  have hwk : w = v - k' := by linarith
  show rho n w = rho n (v - k)
  by_cases hkk : k' = k
  · rw [hwk, hkk]
  · have h1 : (1 : ℝ) ≤ |(k' : ℝ) - k| := by
      have : (1 : ℤ) ≤ |k' - k| := Int.one_le_abs (sub_ne_zero.2 hkk)
      exact_mod_cast this
    have hwabs : |w| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [hwI.1, hwI.2]
    rw [rho_eq_zero n (v := w), rho_eq_zero n (v := v - k)]
    · have : |(k' : ℝ) - k| ≤ |v - k| + |w| := by
        rw [hwk]
        calc |(k' : ℝ) - k| = |(v - k) - (v - k')| := by ring_nf
          _ ≤ |v - k| + |v - k'| := abs_sub _ _
      linarith
    · have : |(k' : ℝ) - k| ≤ |v - k| + |w| := by
        rw [hwk]
        calc |(k' : ℝ) - k| = |(v - k) - (v - k')| := by ring_nf
          _ ≤ |v - k| + |v - k'| := abs_sub _ _
      linarith

lemma contDiff_per_coe (n : ℕ) : ContDiff ℝ ∞ (fun v : ℝ => per n (v : UnitAddCircle)) := by
  rw [contDiff_iff_contDiffAt]
  intro v₀
  set k₀ := round v₀
  have h0 : |v₀ - k₀| ≤ 1 / 2 := abs_sub_round v₀
  have hev : (fun v : ℝ => rho n (v - k₀)) =ᶠ[𝓝 v₀] fun v : ℝ => per n (v : UnitAddCircle) := by
    filter_upwards [Metric.ball_mem_nhds v₀ (show (0 : ℝ) < 1 / 4 by norm_num)] with v hv
    rw [Metric.mem_ball, Real.dist_eq] at hv
    refine (per_coe n v k₀ ?_).symm
    calc |v - k₀| = |(v - v₀) + (v₀ - k₀)| := by ring_nf
      _ ≤ |v - v₀| + |v₀ - k₀| := abs_add_le _ _
      _ < 3 / 4 := by linarith
  exact ((contDiff_rho n).comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
    hev.symm

lemma continuous_per_coe (n : ℕ) : Continuous fun v : ℝ => per n (v : UnitAddCircle) :=
  (contDiff_per_coe n).continuous

/-- `∫_𝕋 per n = 1`. -/
lemma integral_per (n : ℕ) : ∫ θ : UnitAddCircle, per n θ = 1 := by
  rw [← UnitAddCircle.integral_preimage (-(1 / 2)) (per n)]
  have h1 : ∀ v ∈ Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1), per n (v : UnitAddCircle) = rho n v := by
    intro v hv
    have := per_coe n v 0 (by
      simp only [Int.cast_zero, sub_zero, abs_lt]; constructor <;> linarith [hv.1, hv.2])
    simpa using this
  rw [setIntegral_congr_fun measurableSet_Ioc h1]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).trans (integral_rho n)
  refine rho_eq_zero n ?_
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at hv
  rw [le_abs]
  rcases hv with hv | hv
  · right; linarith
  · left; linarith

/-- Translates of `per n` also have integral `1`. -/
lemma integral_per_sub (n : ℕ) (τ : UnitAddCircle) :
    ∫ θ : UnitAddCircle, per n (τ - θ) = 1 := by
  rw [integral_sub_left_eq_self (fun θ => per n θ) volume τ, integral_per]

/-! ### Convolution along a line -/

/-- `lineConv n h t = ∫ ρ_n(u) h(t - u) du`. -/
noncomputable def lineConv (n : ℕ) (h : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u, rho n u * h (t - u)

lemma lineConv_eq_convolution (n : ℕ) (h : ℝ → ℝ) :
    lineConv n h = (rho n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) := by
  funext t
  simp only [lineConv, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

lemma contDiff_lineConv (n : ℕ) {h : ℝ → ℝ} (hh : LocallyIntegrable h volume) :
    ContDiff ℝ ∞ (lineConv n h) := by
  rw [lineConv_eq_convolution]
  exact (hasCompactSupport_rho n).contDiff_convolution_left _
    ((contDiff_rho n).of_le (by exact_mod_cast le_top)) hh

lemma hasDerivAt_lineConv (n : ℕ) {h : ℝ → ℝ} (hh : LocallyIntegrable h volume) (t : ℝ) :
    HasDerivAt (lineConv n h) (∫ u, deriv (rho n) u * h (t - u)) t := by
  rw [lineConv_eq_convolution]
  have := (hasCompactSupport_rho n).hasDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((contDiff_rho n).of_le (by exact_mod_cast le_top)) hh t
  simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using this

lemma integrable_rho_mul (n : ℕ) {g : ℝ → ℝ} (hg : Measurable g) {c : ℝ}
    (hc : ∀ v, |g v| ≤ c) : Integrable (fun u => rho n u * g u) :=
  ((bumpR n).integrable_normed (μ := volume)).mul_bdd hg.aestronglyMeasurable
    (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hc v)

lemma lineConv_mem_Icc (n : ℕ) {h : ℝ → ℝ} (hhm : Measurable h) {lo hi : ℝ}
    (hb : ∀ v, lo ≤ h v ∧ h v ≤ hi) (t : ℝ) : lo ≤ lineConv n h t ∧ lineConv n h t ≤ hi := by
  have hhm' : Measurable fun u => h (t - u) := hhm.comp (measurable_const.sub measurable_id)
  have hc : ∀ v, |h (t - v)| ≤ max |lo| |hi| := fun v => by
    rw [abs_le]; constructor
    · linarith [neg_abs_le lo, le_max_left |lo| |hi|, (hb (t - v)).1]
    · linarith [le_abs_self hi, le_max_right |lo| |hi|, (hb (t - v)).2]
  have hint := integrable_rho_mul n hhm' hc
  have hρi : Integrable (rho n) := (bumpR n).integrable_normed
  constructor
  · calc lo = ∫ u, rho n u * lo := by rw [integral_mul_const, integral_rho, one_mul]
      _ ≤ lineConv n h t := integral_mono (hρi.mul_const lo) hint fun u =>
          mul_le_mul_of_nonneg_left (hb (t - u)).1 (rho_nonneg n u)
  · calc lineConv n h t ≤ ∫ u, rho n u * hi := integral_mono hint (hρi.mul_const hi) fun u =>
          mul_le_mul_of_nonneg_left (hb (t - u)).2 (rho_nonneg n u)
      _ = hi := by rw [integral_mul_const, integral_rho, one_mul]

/-- Lebesgue differentiation: `ρ_n ⋆ h → h` a.e. for locally integrable `h`. -/
lemma ae_tendsto_lineConv {h : ℝ → ℝ} (hh : LocallyIntegrable h volume) :
    ∀ᵐ t, Tendsto (fun n => lineConv n h t) atTop (𝓝 (h t)) := by
  have hφ : Tendsto (fun n => (bumpR n).rOut) atTop (𝓝 0) := by
    show Tendsto (fun n : ℕ => 1 / (4 * ((n : ℝ) + 1))) atTop (𝓝 0)
    have : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    exact this.inv_tendsto_atTop.congr fun n => by simp [one_div]
  have h'φ : ∀ᶠ n in atTop, (bumpR n).rOut ≤ 2 * (bumpR n).rIn :=
    Eventually.of_forall fun n => by
      show 1 / (4 * ((n : ℝ) + 1)) ≤ 2 * (1 / (8 * ((n : ℝ) + 1)))
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp; linarith
  have := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) hφ h'φ hh
  filter_upwards [this] with t ht
  simpa only [lineConv_eq_convolution, rho] using ht

lemma periodic_deriv_of_periodic {f : ℝ → ℝ} (hf : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro x
  have := deriv_comp_add_const (f := f) (a := (1 : ℝ)) (x := x)
  rw [← this]
  congr 1
  funext y
  exact hf y

/-- The periodized test `v ↦ per n ↑(t₀ - v)`. -/
lemma deriv_per_sub (n : ℕ) (t₀ v : ℝ) (hv : |t₀ - v| < 3 / 4) :
    deriv (fun w : ℝ => per n ((t₀ - w : ℝ) : UnitAddCircle)) v = -deriv (rho n) (t₀ - v) := by
  have hev : (fun w : ℝ => per n ((t₀ - w : ℝ) : UnitAddCircle)) =ᶠ[𝓝 v]
      fun w => rho n (t₀ - w) := by
    have hopen : IsOpen {w : ℝ | |t₀ - w| < 3 / 4} :=
      isOpen_lt (continuous_const.sub continuous_id).abs continuous_const
    filter_upwards [hopen.mem_nhds hv] with w hw
    have := per_coe n (t₀ - w) 0 (by simpa using hw)
    simpa using this
  rw [hev.deriv_eq, deriv_comp_const_sub]

lemma periodic_per_sub (n : ℕ) (t₀ : ℝ) :
    Function.Periodic (fun w : ℝ => per n ((t₀ - w : ℝ) : UnitAddCircle)) 1 := by
  intro w
  simp only
  congr 1
  rw [show t₀ - (w + 1) = (t₀ - w) - 1 by ring]
  have := AddCircle.coe_add_period (1 : ℝ) (t₀ - w - 1)
  rw [sub_add_cancel] at this
  exact this.symm

/-- **Derivative of the line convolution as a pairing with the periodized test**:
`∫ ρ_n'(u) h(t₀ - u) du = -∫₀¹ h(v) ∂_v[per_n(t₀ - v)] dv` for `1`-periodic `h`. -/
lemma integral_deriv_rho_mul (n : ℕ) {h : ℝ → ℝ} (hper : Function.Periodic h 1) (t₀ : ℝ) :
    ∫ u, deriv (rho n) u * h (t₀ - u) =
      -∫ v in (0 : ℝ)..1, h v * deriv (fun w : ℝ => per n ((t₀ - w : ℝ) : UnitAddCircle)) v := by
  set φ := fun w : ℝ => per n ((t₀ - w : ℝ) : UnitAddCircle) with hφ
  have h1 : ∫ u, deriv (rho n) u * h (t₀ - u) = ∫ v, deriv (rho n) (t₀ - v) * h v := by
    have := integral_sub_left_eq_self (fun v => deriv (rho n) (t₀ - v) * h v)
      (volume : Measure ℝ) t₀
    simp only [sub_sub_cancel] at this
    exact this
  have h2 : ∫ v, deriv (rho n) (t₀ - v) * h v =
      ∫ v in Ioc (t₀ - 1 / 2) (t₀ - 1 / 2 + 1), deriv (rho n) (t₀ - v) * h v := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    rw [deriv_rho_eq_zero n, zero_mul]
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hv
    rw [le_abs]
    rcases hv with hv | hv
    · left; linarith
    · right; linarith
  have h3 : ∫ v in Ioc (t₀ - 1 / 2) (t₀ - 1 / 2 + 1), deriv (rho n) (t₀ - v) * h v =
      ∫ v in Ioc (t₀ - 1 / 2) (t₀ - 1 / 2 + 1), -(h v * deriv φ v) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    rw [hφ, deriv_per_sub n t₀ v (by
      rw [abs_lt]; constructor <;> linarith [hv.1, hv.2])]
    ring
  have hFper : Function.Periodic (fun v => h v * deriv φ v) 1 :=
    hper.mul (periodic_deriv_of_periodic (periodic_per_sub n t₀))
  rw [h1, h2, h3, integral_neg, ← intervalIntegral.integral_of_le (by linarith),
    hFper.intervalIntegral_add_eq (t₀ - 1 / 2) 0, zero_add]

end RieszPoincare.Providers.PlanarMain
