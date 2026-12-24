module

public import RieszPoincare.Providers.PlanarMain.Smoothing.Line
public import RieszPoincare.Providers.PlanarMain.Smoothing.Bump
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import RieszPoincare.Providers.TorusKernel.KernelRegularity

@[expose] public section

/-!
# The smoothed backgrounds of `th:planar#directional-smoothing` (L5190–L5194, L5258–L5268)

For a bounded measurable `b = log q` on `𝕋^d` and a coordinate `j`:
* `bconv j n b x = ∫ ρ_n(u) b(x[j ↦ x_j - u]) du` (convolution of `log q` in `t = x_j` only);
  on every line it is `lineConv n (b on the line)`, hence smooth in `t`, with the same bounds;
* `qconv j n b = e^{bconv} / ∫ e^{bconv}` (the normalized `q_ε`, L5262);
* `sigmaConv σ n t = ∫ per_n(t - θ) dσ(θ)`, the smoothed measure, of mass `σ(𝕋)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace RieszPoincare.Providers.PlanarMain

lemma continuous_coe_circle : Continuous ((↑) : ℝ → UnitAddCircle) :=
  AddCircle.continuous_mk' 1

lemma measurable_coe_circle : Measurable ((↑) : ℝ → UnitAddCircle) :=
  continuous_coe_circle.measurable

variable {d : ℕ} (j : Fin d)

/-- The restriction of `b` to the line through `y` in direction `j`, as a `1`-periodic function. -/
def lineOf (b : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d)) (v : ℝ) : ℝ :=
  b (Function.update y j (v : UnitAddCircle))

/-- Convolution of `b` in the coordinate `j`. -/
noncomputable def bconv (n : ℕ) (b : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  ∫ u, rho n u * b (Function.update x j (x j - (u : UnitAddCircle)))

lemma bconv_line (n : ℕ) (b : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d)) (t : ℝ) :
    bconv j n b (Function.update y j (t : UnitAddCircle)) = lineConv n (lineOf j b y) t := by
  unfold bconv lineConv lineOf
  congr 1
  funext u
  rw [Function.update_self, Function.update_idem, ← AddCircle.coe_sub]

lemma bconv_eq_line (n : ℕ) (b : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) (t : ℝ)
    (ht : (t : UnitAddCircle) = x j) : bconv j n b x = lineConv n (lineOf j b x) t := by
  have hx : Function.update x j (t : UnitAddCircle) = x := by
    rw [ht, Function.update_eq_self]
  rw [← bconv_line, hx]

lemma periodic_lineOf (b : UnitAddTorus (Fin d) → ℝ) (y : UnitAddTorus (Fin d)) :
    Function.Periodic (lineOf j b y) 1 := by
  intro v
  simp only [lineOf, AddCircle.coe_add_period]

lemma measurable_lineOf {b : UnitAddTorus (Fin d) → ℝ} (hb : Measurable b)
    (y : UnitAddTorus (Fin d)) : Measurable (lineOf j b y) := by
  unfold lineOf
  refine hb.comp ?_
  exact (measurable_update_line j).comp (measurable_const.prodMk measurable_coe_circle)

lemma locallyIntegrable_lineOf {b : UnitAddTorus (Fin d) → ℝ} (hb : Measurable b) {c : ℝ}
    (hc : ∀ x, |b x| ≤ c) (y : UnitAddTorus (Fin d)) :
    LocallyIntegrable (lineOf j b y) volume := by
  have : MemLp (lineOf j b y) ⊤ volume :=
    memLp_top_of_bound (measurable_lineOf j hb y).aestronglyMeasurable c
      (ae_of_all _ fun v => by rw [Real.norm_eq_abs]; exact hc _)
  exact this.locallyIntegrable le_top

lemma measurable_bconv (n : ℕ) {b : UnitAddTorus (Fin d) → ℝ} (hb : Measurable b) :
    Measurable (bconv j n b) := by
  unfold bconv
  have hm : Measurable fun p : UnitAddTorus (Fin d) × ℝ =>
      rho n p.2 * b (Function.update p.1 j (p.1 j - (p.2 : UnitAddCircle))) := by
    refine ((contDiff_rho n).continuous.measurable.comp measurable_snd).mul (hb.comp ?_)
    have hc : Continuous fun p : UnitAddTorus (Fin d) × ℝ =>
        Function.update p.1 j (p.1 j - (p.2 : UnitAddCircle)) := by
      refine continuous_pi fun i => ?_
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self]
        exact ((continuous_apply i).comp continuous_fst).sub
          (continuous_coe_circle.comp continuous_snd)
      · simp only [Function.update_of_ne hij]
        exact (continuous_apply i).comp continuous_fst
    exact hc.measurable
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma bconv_mem_Icc (n : ℕ) {b : UnitAddTorus (Fin d) → ℝ} (hb : Measurable b) {lo hi : ℝ}
    (hbd : ∀ x, lo ≤ b x ∧ b x ≤ hi) (x : UnitAddTorus (Fin d)) :
    lo ≤ bconv j n b x ∧ bconv j n b x ≤ hi := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : UnitAddCircle) = x j := QuotientAddGroup.mk_surjective (x j)
  rw [bconv_eq_line j n b x t ht]
  exact lineConv_mem_Icc n (measurable_lineOf j hb x) (fun v => hbd _) t

/-! ### The normalized smoothed background -/

/-- Normalizer `∫ e^{bconv}`. -/
noncomputable def Zc (n : ℕ) (b : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  ∫ x, Real.exp (bconv j n b x)

/-- The smoothed background `q_ε = e^{b_ε} / ∫ e^{b_ε}` (L5262). -/
noncomputable def qconv (n : ℕ) (b : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  Real.exp (bconv j n b x) / Zc j n b

section Bounds

variable {b : UnitAddTorus (Fin d) → ℝ} (hb : Measurable b) {lo hi : ℝ}
  (hbd : ∀ x, lo ≤ b x ∧ b x ≤ hi)
include hb hbd

lemma Zc_mem_Icc (n : ℕ) : Real.exp lo ≤ Zc j n b ∧ Zc j n b ≤ Real.exp hi := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have hm : Measurable fun x => Real.exp (bconv j n b x) := (measurable_bconv j n hb).exp
  have hbd' := bconv_mem_Icc j n hb hbd
  have hint : Integrable (fun x => Real.exp (bconv j n b x))
      (volume : Measure (UnitAddTorus (Fin d))) :=
    Integrable.mono' (integrable_const (Real.exp hi)) hm.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact Real.exp_le_exp.2 (hbd' x).2)
  constructor
  · calc Real.exp lo = ∫ _x : UnitAddTorus (Fin d), Real.exp lo := by simp
      _ ≤ Zc j n b := integral_mono (integrable_const _) hint fun x =>
          Real.exp_le_exp.2 (hbd' x).1
  · calc Zc j n b ≤ ∫ _x : UnitAddTorus (Fin d), Real.exp hi :=
          integral_mono hint (integrable_const _) fun x => Real.exp_le_exp.2 (hbd' x).2
      _ = Real.exp hi := by simp

lemma Zc_pos (n : ℕ) : 0 < Zc j n b := (Real.exp_pos lo).trans_le (Zc_mem_Icc j hb hbd n).1

lemma qconv_mem_Icc (n : ℕ) (x : UnitAddTorus (Fin d)) :
    Real.exp lo / Real.exp hi ≤ qconv j n b x ∧ qconv j n b x ≤ Real.exp hi / Real.exp lo := by
  have hZ := Zc_mem_Icc j hb hbd n
  have hbx := bconv_mem_Icc j n hb hbd x
  have hZ0 : 0 < Zc j n b := Zc_pos j hb hbd n
  unfold qconv
  constructor
  · exact div_le_div₀ (Real.exp_nonneg _) (Real.exp_le_exp.2 hbx.1) hZ0 hZ.2
  · exact div_le_div₀ (Real.exp_nonneg _) (Real.exp_le_exp.2 hbx.2) (Real.exp_pos _) hZ.1

omit hbd in
lemma measurable_qconv (n : ℕ) : Measurable (qconv j n b) :=
  ((measurable_bconv j n hb).exp).div_const _

lemma integral_qconv (n : ℕ) : ∫ x, qconv j n b x = 1 := by
  unfold qconv
  rw [integral_div]
  exact div_self (Zc_pos j hb hbd n).ne'

lemma contDiff_qconv_line (n : ℕ) (y : UnitAddTorus (Fin d)) :
    ContDiff ℝ ∞ (fun t : ℝ => qconv j n b (Function.update y j (t : UnitAddCircle))) := by
  have hc : ∀ x, |b x| ≤ max |lo| |hi| := fun x => by
    rw [abs_le]; constructor
    · linarith [neg_abs_le lo, le_max_left |lo| |hi|, (hbd x).1]
    · linarith [le_abs_self hi, le_max_right |lo| |hi|, (hbd x).2]
  have hl := contDiff_lineConv n (locallyIntegrable_lineOf j hb hc y)
  unfold qconv
  simp_rw [bconv_line]
  exact (Real.contDiff_exp.comp hl).div_const _

lemma deriv_log_qconv_line (n : ℕ) (y : UnitAddTorus (Fin d)) (t : ℝ) :
    deriv (fun t : ℝ => Real.log (qconv j n b (Function.update y j (t : UnitAddCircle)))) t =
      ∫ u, deriv (rho n) u * lineOf j b y (t - u) := by
  have hc : ∀ x, |b x| ≤ max |lo| |hi| := fun x => by
    rw [abs_le]; constructor
    · linarith [neg_abs_le lo, le_max_left |lo| |hi|, (hbd x).1]
    · linarith [le_abs_self hi, le_max_right |lo| |hi|, (hbd x).2]
  have hZ0 : 0 < Zc j n b := Zc_pos j hb hbd n
  have hfun : (fun t : ℝ => Real.log (qconv j n b (Function.update y j (t : UnitAddCircle)))) =
      fun t => lineConv n (lineOf j b y) t - Real.log (Zc j n b) := by
    funext t
    unfold qconv
    rw [bconv_line, Real.log_div (Real.exp_pos _).ne' hZ0.ne', Real.log_exp]
  rw [hfun]
  exact ((hasDerivAt_lineConv n (locallyIntegrable_lineOf j hb hc y) t).sub_const _).deriv

end Bounds

/-! ### The smoothed measure -/

/-- `σ_ε(t) = ∫ per_n(t - θ) dσ(θ)`. -/
noncomputable def sigmaConv (σ : Measure UnitAddCircle) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ θ, per n ((t : UnitAddCircle) - θ) ∂σ

lemma sigmaConv_nonneg (σ : Measure UnitAddCircle) (n : ℕ) (t : ℝ) : 0 ≤ sigmaConv σ n t :=
  integral_nonneg fun θ => per_nonneg n _

lemma sigmaConv_periodic (σ : Measure UnitAddCircle) (n : ℕ) :
    Function.Periodic (sigmaConv σ n) 1 := by
  intro t
  simp only [sigmaConv, AddCircle.coe_add_period]

lemma exists_bound_per (n : ℕ) : ∃ C, ∀ θ, |per n θ| ≤ C := by
  obtain ⟨C, hC⟩ := (contDiff_rho n).continuous.bounded_above_of_compact_support
    (hasCompactSupport_rho n)
  exact ⟨C, fun θ => by rw [← Real.norm_eq_abs]; exact hC _⟩

lemma measurable_per_sub (n : ℕ) :
    Measurable fun p : ℝ × UnitAddCircle => per n ((p.1 : UnitAddCircle) - p.2) :=
  (measurable_per n).comp ((continuous_coe_circle.comp continuous_fst).sub
    continuous_snd).measurable

lemma continuous_sigmaConv (σ : Measure UnitAddCircle) [IsFiniteMeasure σ] (n : ℕ) :
    Continuous (sigmaConv σ n) := by
  obtain ⟨C, hC⟩ := exists_bound_per n
  refine continuous_of_dominated (bound := fun _ => C) (fun t => ?_)
    (fun t => ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hC _) (integrable_const C)
    (ae_of_all _ fun θ => ?_)
  · exact ((measurable_per n).comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
  · obtain ⟨θ', rfl⟩ := QuotientAddGroup.mk_surjective θ
    have : (fun t : ℝ => per n ((t : UnitAddCircle) - (θ' : UnitAddCircle))) =
        fun t => per n ((t - θ' : ℝ) : UnitAddCircle) := by
      funext t; rw [AddCircle.coe_sub]
    rw [this]
    exact (continuous_per_coe n).comp (continuous_id.sub continuous_const)

lemma integral_sigmaConv (σ : Measure UnitAddCircle) [IsFiniteMeasure σ] (n : ℕ) :
    ∫ t in (0 : ℝ)..1, sigmaConv σ n t = (σ Set.univ).toReal := by
  obtain ⟨C, hC⟩ := exists_bound_per n
  rw [intervalIntegral.integral_of_le zero_le_one]
  unfold sigmaConv
  have hint : Integrable (Function.uncurry fun (t : ℝ) (θ : UnitAddCircle) =>
      per n ((t : UnitAddCircle) - θ)) ((volume.restrict (Ioc (0 : ℝ) 1)).prod σ) :=
    Integrable.mono' (integrable_const C) (measurable_per_sub n).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC _)
  rw [integral_integral_swap hint]
  have hin : ∀ θ : UnitAddCircle, ∫ t in Ioc (0 : ℝ) 1, per n ((t : UnitAddCircle) - θ) = 1 := by
    intro θ
    have := UnitAddCircle.integral_preimage 0 (fun τ => per n (τ - θ))
    rw [zero_add] at this
    rw [this, integral_sub_right_eq_self (fun τ => per n τ) θ, integral_per]
  simp_rw [hin]
  rw [integral_const, smul_eq_mul, mul_one, Measure.real]

/-! ### The smoothed directional inequality (L5190–L5194) -/

/-- Convolving `log q` and `σ` in `t` by the same kernel preserves `o ∂_t log q ≥ -σ`: on a line
where the frozen distributional hypothesis holds and `log q = b` a.e., the smoothed background
satisfies `o ∂_t log q_ε ≥ -σ_ε` pointwise. -/
lemma neg_sigmaConv_le_deriv (n : ℕ) {b q : UnitAddTorus (Fin d) → ℝ} (hb : Measurable b)
    {lo hi : ℝ} (hbd : ∀ x, lo ≤ b x ∧ b x ≤ hi) (y : UnitAddTorus (Fin d)) (o : ℝ)
    (σ : Measure UnitAddCircle)
    (hyp : ∀ φ : UnitAddCircle → ℝ, ContDiff ℝ ∞ (fun t : ℝ => φ (t : UnitAddCircle)) →
      (∀ t, 0 ≤ φ t) →
      -(∫ t, φ t ∂σ) ≤
        -o * ∫ t in (0 : ℝ)..1, Real.log (q (Function.update y j (t : UnitAddCircle))) *
          deriv (fun t : ℝ => φ (t : UnitAddCircle)) t)
    (heq : ∀ᵐ v : ℝ, Real.log (q (Function.update y j (v : UnitAddCircle))) =
      b (Function.update y j (v : UnitAddCircle))) (t₀ : ℝ) :
    -sigmaConv σ n t₀ ≤
      o * deriv (fun t : ℝ => Real.log (qconv j n b (Function.update y j (t : UnitAddCircle)))) t₀ := by
  set φ : UnitAddCircle → ℝ := fun θ => per n ((t₀ : UnitAddCircle) - θ) with hφ
  have hφc : (fun t : ℝ => φ (t : UnitAddCircle)) =
      fun t : ℝ => per n ((t₀ - t : ℝ) : UnitAddCircle) := by
    funext t; simp only [hφ, AddCircle.coe_sub]
  have hφs : ContDiff ℝ ∞ (fun t : ℝ => φ (t : UnitAddCircle)) := by
    rw [hφc]; exact (contDiff_per_coe n).comp (contDiff_const.sub contDiff_id)
  have H := hyp φ hφs (fun θ => per_nonneg n _)
  rw [hφc] at H
  have hcongr : ∫ t in (0 : ℝ)..1, Real.log (q (Function.update y j (t : UnitAddCircle))) *
        deriv (fun t : ℝ => per n ((t₀ - t : ℝ) : UnitAddCircle)) t =
      ∫ t in (0 : ℝ)..1, lineOf j b y t *
        deriv (fun t : ℝ => per n ((t₀ - t : ℝ) : UnitAddCircle)) t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [heq] with v hv _
    rw [hv]; rfl
  rw [hcongr] at H
  rw [deriv_log_qconv_line j hb hbd n y t₀,
    integral_deriv_rho_mul n (periodic_lineOf j b y) t₀]
  have hσ : sigmaConv σ n t₀ = ∫ t, φ t ∂σ := rfl
  rw [hσ]
  linarith

/-! ### Convergence of the smoothing (L5262–L5266) -/

lemma ae_tendsto_bconv {b : UnitAddTorus (Fin d) → ℝ} (hb : Measurable b) {c : ℝ}
    (hc : ∀ x, |b x| ≤ c) :
    ∀ᵐ x, Tendsto (fun n => bconv j n b x) atTop (𝓝 (b x)) := by
  have hP : MeasurableSet {x | Tendsto (fun n => bconv j n b x - b x) atTop (𝓝 0)} :=
    measurableSet_tendsto (𝓝 0) fun n => (measurable_bconv j n hb).sub hb
  have h := ae_of_ae_line j hP (ae_of_all _ fun y => by
    have hmy : Measurable fun θ : UnitAddCircle => Function.update y j θ :=
      (measurable_update_line j).comp (measurable_const.prodMk measurable_id)
    refine ae_circle_of_ae_real (hmy hP) ?_
    filter_upwards [ae_tendsto_lineConv (locallyIntegrable_lineOf j hb hc y)] with v hv
    simp only [mem_setOf_eq, bconv_line]
    exact tendsto_sub_nhds_zero_iff.2 hv)
  filter_upwards [h] with x hx
  exact tendsto_sub_nhds_zero_iff.1 hx

lemma ae_tendsto_qconv {b : UnitAddTorus (Fin d) → ℝ} (hb : Measurable b) {lo hi : ℝ}
    (hbd : ∀ x, lo ≤ b x ∧ b x ≤ hi) :
    ∀ᵐ x, Tendsto (fun n => qconv j n b x) atTop
      (𝓝 (Real.exp (b x) / ∫ y, Real.exp (b y))) := by
  have hc : ∀ x, |b x| ≤ max |lo| |hi| := fun x => by
    rw [abs_le]; constructor
    · linarith [neg_abs_le lo, le_max_left |lo| |hi|, (hbd x).1]
    · linarith [le_abs_self hi, le_max_right |lo| |hi|, (hbd x).2]
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have hconv := ae_tendsto_bconv j hb hc
  have hZ : Tendsto (fun n => Zc j n b) atTop (𝓝 (∫ y, Real.exp (b y))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp hi)
      (fun n => (measurable_bconv j n hb).exp.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.2 (bconv_mem_Icc j n hb hbd x).2
    · filter_upwards [hconv] with x hx
      exact (Real.continuous_exp.tendsto _).comp hx
  have hZ0 : 0 < ∫ y, Real.exp (b y) := by
    have hint : Integrable (fun y => Real.exp (b y)) (volume : Measure (UnitAddTorus (Fin d))) :=
      Integrable.mono' (integrable_const (Real.exp hi)) hb.exp.aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact Real.exp_le_exp.2 (hbd x).2)
    calc (0 : ℝ) < ∫ _y : UnitAddTorus (Fin d), Real.exp lo := by simp [Real.exp_pos]
      _ ≤ _ := integral_mono (integrable_const _) hint fun x => Real.exp_le_exp.2 (hbd x).1
  filter_upwards [hconv] with x hx
  exact ((Real.continuous_exp.tendsto _).comp hx).div hZ hZ0.ne'

end RieszPoincare.Providers.PlanarMain
