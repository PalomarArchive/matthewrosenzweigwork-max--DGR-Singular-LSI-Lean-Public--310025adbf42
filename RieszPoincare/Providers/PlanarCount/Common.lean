module

public import Tablet.CoordinateGradient
public import Tablet.SmoothCore
public import RieszPoincare.Providers.TorusIBP.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Function.Floor
public import RieszPoincare.Providers.PlanarMain.Count.JumpIBP

@[expose] public section

/-!
# Shared counting infrastructure (App. B, `lm:count#ibp-justification`)

* `lineCfg X i k θ`: the configuration `X` with the `k`-th coordinate of particle `i` replaced by
  `θ`;
* `integral_eq_integral_circle_line`, `lintegral_eq_lintegral_circle_line`: Fubini split of
  `Configuration d N` along one coordinate `(i, k)` (resampling form:
  `∫ F = ∫_X ∫_{𝕋} F (lineCfg X i k θ) dθ`), proved by translation invariance of Haar measure;
* `integral_eq_integral_line`: the same with the inner integral over `u ∈ [0,1]` in an oriented
  parametrization `θ = o u`, `o = ±1`.
-/

set_option autoImplicit false

open MeasureTheory Set intervalIntegral
open scoped ENNReal

namespace RieszPoincare.Providers.PlanarCount

variable {d N : ℕ}

/-- `X` with the `k`-th coordinate of particle `i` replaced by `θ`. -/
def lineCfg (X : Configuration d N) (i : Fin N) (k : Fin d) (θ : UnitAddCircle) :
    Configuration d N :=
  Function.update X i (Function.update (X i) k θ)

/-- The translation vector moving coordinate `(i, k)` by `θ`. -/
def lineVec (i : Fin N) (k : Fin d) (θ : UnitAddCircle) : Configuration d N :=
  Pi.single i (Pi.single k θ)

lemma add_lineVec (X : Configuration d N) (i : Fin N) (k : Fin d) (θ : UnitAddCircle) :
    X + lineVec i k θ = lineCfg X i k (X i k + θ) := by
  funext j m
  by_cases hj : j = i
  · subst hj
    by_cases hm : m = k
    · subst hm; simp [lineVec, lineCfg]
    · simp [lineVec, lineCfg, hm]
  · simp [lineVec, lineCfg, hj]

lemma lineCfg_lineCfg (X : Configuration d N) (i : Fin N) (k : Fin d) (θ θ' : UnitAddCircle) :
    lineCfg (lineCfg X i k θ) i k θ' = lineCfg X i k θ' := by
  simp [lineCfg]

lemma lineCfg_apply_self (X : Configuration d N) (i : Fin N) (k : Fin d) (θ : UnitAddCircle) :
    lineCfg X i k θ i = Function.update (X i) k θ := by
  simp [lineCfg]

lemma lineCfg_apply_ne (X : Configuration d N) {i j : Fin N} (k : Fin d) (θ : UnitAddCircle)
    (h : j ≠ i) : lineCfg X i k θ j = X j := by
  simp [lineCfg, h]

lemma continuous_lineVec (i : Fin N) (k : Fin d) :
    Continuous (lineVec (d := d) (N := N) i k) := by
  unfold lineVec
  refine continuous_pi fun j => continuous_pi fun m => ?_
  by_cases hj : j = i
  · subst hj
    by_cases hm : m = k
    · subst hm; simp only [Pi.single_eq_same]; exact continuous_id
    · simpa [hm] using continuous_const
  · simpa [hj] using continuous_const

lemma measurable_lineVec (i : Fin N) (k : Fin d) :
    Measurable (lineVec (d := d) (N := N) i k) := by
  unfold lineVec
  refine Measurable.of_eval fun j => Measurable.of_eval fun m => ?_
  by_cases hj : j = i
  · subst hj
    by_cases hm : m = k
    · subst hm; simp only [Pi.single_eq_same]; exact measurable_id
    · simpa [hm] using (measurable_const : Measurable (fun _ : UnitAddCircle => (0 : UnitAddCircle)))
  · simpa [hj] using (measurable_const : Measurable (fun _ : UnitAddCircle => (0 : UnitAddCircle)))

lemma measurable_lineCfg_uncurry (i : Fin N) (k : Fin d) :
    Measurable (fun p : UnitAddCircle × Configuration d N => lineCfg p.2 i k p.1) := by
  unfold lineCfg
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    refine Measurable.of_eval fun m => ?_
    by_cases hm : m = k
    · subst hm; simpa using measurable_fst
    · simp only [Function.update_of_ne hm]
      exact (measurable_pi_apply m).comp ((measurable_pi_apply j).comp measurable_snd)
  · simp only [Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp measurable_snd

/-- **Fubini split along one coordinate** (resampling form), Bochner integrals. -/
theorem integral_eq_integral_circle_line {F : Configuration d N → ℝ} (hFm : Measurable F)
    (hF : Integrable F) (i : Fin N) (k : Fin d) :
    ∫ X, F X = ∫ X, ∫ θ : UnitAddCircle, F (lineCfg X i k θ) := by
  -- translation invariance in `X` for each `θ`
  have hinv : ∀ θ : UnitAddCircle, ∫ X, F (lineVec i k θ + X) = ∫ X, F X := fun θ =>
    integral_add_left_eq_self F (lineVec i k θ)
  have hmeas : Measurable (fun p : UnitAddCircle × Configuration d N => F (lineVec i k p.1 + p.2)) :=
    hFm.comp (((measurable_lineVec i k).comp measurable_fst).add measurable_snd)
  have hint : Integrable (fun p : UnitAddCircle × Configuration d N => F (lineVec i k p.1 + p.2))
      ((volume : Measure UnitAddCircle).prod (volume : Measure (Configuration d N))) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun θ => hF.comp_add_left (lineVec i k θ)
    · have : (fun θ : UnitAddCircle => ∫ X, ‖F (lineVec i k θ + X)‖) = fun _ => ∫ X, ‖F X‖ := by
        funext θ; exact integral_add_left_eq_self (fun X => ‖F X‖) (lineVec i k θ)
      rw [this]; exact integrable_const _
  calc ∫ X, F X = ∫ θ : UnitAddCircle, ∫ X, F (lineVec i k θ + X) := by
        simp only [hinv, MeasureTheory.integral_const, smul_eq_mul]
        simp [Measure.real, AddCircle.measure_univ]
    _ = ∫ X, ∫ θ : UnitAddCircle, F (lineVec i k θ + X) := integral_integral_swap hint
    _ = ∫ X, ∫ θ : UnitAddCircle, F (lineCfg X i k θ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
        simp only [add_comm (lineVec i k _) X, add_lineVec]
        exact integral_add_left_eq_self (fun θ => F (lineCfg X i k θ)) (X i k)

/-- **Fubini split along one coordinate** (resampling form), lower Lebesgue integrals. -/
theorem lintegral_eq_lintegral_circle_line {F : Configuration d N → ℝ≥0∞} (hFm : Measurable F)
    (i : Fin N) (k : Fin d) :
    ∫⁻ X, F X = ∫⁻ X, ∫⁻ θ : UnitAddCircle, F (lineCfg X i k θ) := by
  have hmeas : Measurable (fun p : UnitAddCircle × Configuration d N => F (lineVec i k p.1 + p.2)) :=
    hFm.comp (((measurable_lineVec i k).comp measurable_fst).add measurable_snd)
  calc ∫⁻ X, F X = ∫⁻ θ : UnitAddCircle, ∫⁻ X, F (lineVec i k θ + X) := by
        have hinv : ∀ θ : UnitAddCircle, ∫⁻ X, F (lineVec i k θ + X) = ∫⁻ X, F X := fun θ =>
          lintegral_add_left_eq_self F (lineVec i k θ)
        simp only [hinv, lintegral_const]
        simp [AddCircle.measure_univ]
    _ = ∫⁻ X, ∫⁻ θ : UnitAddCircle, F (lineVec i k θ + X) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ X, ∫⁻ θ : UnitAddCircle, F (lineCfg X i k θ) := by
        refine lintegral_congr fun X => ?_
        simp only [add_comm (lineVec i k _) X, add_lineVec]
        exact lintegral_add_left_eq_self (fun θ => F (lineCfg X i k θ)) (X i k)

/-- A circle integral as an integral over `u ∈ [0,1]` in the parametrization `θ = o u`. -/
theorem integral_circle_eq_interval {h : UnitAddCircle → ℝ} (o : ℝ) (ho : o = 1 ∨ o = -1) :
    ∫ θ : UnitAddCircle, h θ = ∫ u in (0 : ℝ)..1, h ((o * u : ℝ) : UnitAddCircle) := by
  have h01 := UnitAddCircle.intervalIntegral_preimage 0 h
  simp only [zero_add] at h01
  rcases ho with rfl | rfl
  · simpa using h01.symm
  · have hper : Function.Periodic (fun u : ℝ => h (u : UnitAddCircle)) 1 := by
      intro u; simp
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun u : ℝ => h (u : UnitAddCircle))
    simp only [neg_mul, one_mul]
    rw [this, ← h01]
    have h2 := hper.intervalIntegral_add_eq (-1) 0
    simp only [zero_add, neg_add_cancel] at h2
    simpa using h2.symm

/-- **Fubini split along one coordinate**, inner integral over `u ∈ [0,1]`, `θ = o u`. -/
theorem integral_eq_integral_line {F : Configuration d N → ℝ} (hFm : Measurable F)
    (hF : Integrable F) (i : Fin N) (k : Fin d) (o : ℝ) (ho : o = 1 ∨ o = -1) :
    ∫ X, F X = ∫ X, ∫ u in (0 : ℝ)..1, F (lineCfg X i k ((o * u : ℝ) : UnitAddCircle)) := by
  rw [integral_eq_integral_circle_line hFm hF i k]
  exact integral_congr_ae (Filter.Eventually.of_forall fun X =>
    integral_circle_eq_interval (h := fun θ => F (lineCfg X i k θ)) o ho)

/-! ### One-dimensional integration by parts against a velocity with positive jumps -/

lemma intervalIntegrable_sawtooth (c : ℝ) :
    IntervalIntegrable (fun u : ℝ => 1 / 2 - Int.fract (u - c)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_ ?_
  · exact (measurable_const.sub (measurable_fract (R := ℝ) |>.comp
      (measurable_id.sub measurable_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => ?_
    have h0 := Int.fract_nonneg (u - c)
    have h1 := Int.fract_lt_one (u - c)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

/-- **1D IBP, absolutely continuous part.** `Φ, a` are `C¹` and `1`-periodic; `G` is continuous
with `G 0 = G 1` and derivative `G'` off a countable set. -/
theorem integral_deriv_mul_ac {Φ a G G' : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦp : Function.Periodic Φ 1) (ha : ContDiff ℝ 1 a) (hap : Function.Periodic a 1)
    (hG : Continuous G) (hG01 : G 0 = G 1) {S : Set ℝ} (hS : S.Countable)
    (hGd : ∀ x ∈ Ioo (0 : ℝ) 1 \ S, HasDerivAt G (G' x) x)
    (hG'i : IntervalIntegrable G' volume 0 1) :
    ∫ u in (0 : ℝ)..1, deriv Φ u * (a u * G u) =
      -∫ u in (0 : ℝ)..1, Φ u * (deriv a u * G u + a u * G' u) := by
  have hdΦ : ∀ u, HasDerivAt Φ (deriv Φ u) u := fun u =>
    (hΦ.differentiable one_ne_zero u).hasDerivAt
  have hda : ∀ u, HasDerivAt a (deriv a u) u := fun u =>
    (ha.differentiable one_ne_zero u).hasDerivAt
  have hcΦ' : Continuous (deriv Φ) := hΦ.continuous_deriv le_rfl
  have hca' : Continuous (deriv a) := ha.continuous_deriv le_rfl
  have i1 : IntervalIntegrable (fun u => deriv Φ u * (a u * G u)) volume 0 1 :=
    (hcΦ'.mul (ha.continuous.mul hG)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun u => Φ u * (deriv a u * G u + a u * G' u)) volume 0 1 := by
    have he : (fun u => Φ u * (deriv a u * G u + a u * G' u)) =
        fun u => Φ u * deriv a u * G u + (Φ u * a u) * G' u := by funext u; ring
    rw [he]
    exact ((hΦ.continuous.mul hca').mul hG).intervalIntegrable _ _ |>.add
      (hG'i.continuousOn_mul (hΦ.continuous.mul ha.continuous).continuousOn)
  have key := integral_eq_of_hasDerivAt_off_countable_of_le (fun u => Φ u * (a u * G u))
    (fun u => deriv Φ u * (a u * G u) + Φ u * (deriv a u * G u + a u * G' u)) zero_le_one hS
    ((hΦ.continuous.mul (ha.continuous.mul hG)).continuousOn)
    (fun x hx => by
      refine ((hdΦ x).mul ((hda x).mul (hGd x hx))).congr_deriv ?_
      simp only [Pi.mul_apply])
    (i1.add i2)
  have h1 : Φ 1 = Φ 0 := by simpa using hΦp 0
  have h2 : a 1 = a 0 := by simpa using hap 0
  rw [intervalIntegral.integral_add i1 i2, h1, h2, hG01, sub_self] at key
  linarith

/-- **1D IBP against one positive jump** `t ↦ 1/2 - {t - c}` (a.e. slope `-1`, jump `+1` at `c`),
weighted by `a ≥ 0`; the jump term `Φ(c) a(c) ≥ 0` is discarded. -/
theorem integral_deriv_mul_jump_le {Φ a : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦp : Function.Periodic Φ 1) (ha : ContDiff ℝ 1 a) (hap : Function.Periodic a 1)
    (hΦ0 : ∀ u, 0 ≤ Φ u) (ha0 : ∀ u, 0 ≤ a u) (c : ℝ) :
    ∫ u in (0 : ℝ)..1, deriv Φ u * (a u * (1 / 2 - Int.fract (u - c))) ≤
      -∫ u in (0 : ℝ)..1, Φ u * (deriv a u * (1 / 2 - Int.fract (u - c)) - a u) := by
  set S : ℝ → ℝ := fun u => 1 / 2 - Int.fract (u - c) with hSdef
  have hSi : IntervalIntegrable S volume 0 1 := intervalIntegrable_sawtooth c
  have hcΦ' : Continuous (deriv Φ) := hΦ.continuous_deriv le_rfl
  have hca' : Continuous (deriv a) := ha.continuous_deriv le_rfl
  have hh : ContDiff ℝ 1 (fun u => Φ u * a u) := hΦ.mul ha
  have hhp : Function.Periodic (fun u => Φ u * a u) 1 := fun u => by simp [hΦp u, hap u]
  have hdh : deriv (fun u => Φ u * a u) = fun u => deriv Φ u * a u + Φ u * deriv a u := by
    funext u
    exact ((hΦ.differentiable one_ne_zero u).hasDerivAt.mul
      (ha.differentiable one_ne_zero u).hasDerivAt).deriv
  have hj := RieszPoincare.Providers.PlanarMain.integral_deriv_mul_sawtooth hh hhp c
  rw [hdh] at hj
  have iA : IntervalIntegrable (fun u => deriv Φ u * a u * S u) volume 0 1 :=
    hSi.continuousOn_mul (hcΦ'.mul ha.continuous).continuousOn
  have iB : IntervalIntegrable (fun u => Φ u * deriv a u * S u) volume 0 1 :=
    hSi.continuousOn_mul (hΦ.continuous.mul hca').continuousOn
  have iC : IntervalIntegrable (fun u => Φ u * a u) volume 0 1 :=
    (hΦ.continuous.mul ha.continuous).intervalIntegrable _ _
  have e1 : ∫ u in (0 : ℝ)..1, (deriv Φ u * a u + Φ u * deriv a u) * S u =
      (∫ u in (0 : ℝ)..1, deriv Φ u * a u * S u) + ∫ u in (0 : ℝ)..1, Φ u * deriv a u * S u := by
    rw [← intervalIntegral.integral_add iA iB]; congr 1; funext u; ring
  have e2 : ∫ u in (0 : ℝ)..1, Φ u * (deriv a u * S u - a u) =
      (∫ u in (0 : ℝ)..1, Φ u * deriv a u * S u) - ∫ u in (0 : ℝ)..1, Φ u * a u := by
    rw [← intervalIntegral.integral_sub iB iC]; congr 1; funext u; ring
  have e3 : ∫ u in (0 : ℝ)..1, deriv Φ u * (a u * S u) =
      ∫ u in (0 : ℝ)..1, deriv Φ u * a u * S u := by congr 1; funext u; ring
  have hpos : 0 ≤ Φ c * a c := mul_nonneg (hΦ0 c) (ha0 c)
  change ∫ u in (0 : ℝ)..1, deriv Φ u * (a u * S u) ≤ -∫ u in (0 : ℝ)..1, Φ u * (deriv a u * S u - a u)
  rw [e2, e3]
  change ∫ u in (0 : ℝ)..1, (deriv Φ u * a u + Φ u * deriv a u) * S u = _ - _ at hj
  rw [e1] at hj
  linarith

/-- **1D IBP against `a · (G + w ∑_{j ∈ s} (1/2 - {· - c_j}))`**: `G` is the absolutely
continuous part (continuous, `G 0 = G 1`, derivative `G'` off a countable set), the sawtooth
terms carry the positive jumps; with `Φ ≥ 0`, `a ≥ 0`, `w ≥ 0`,
`∫₀¹ Φ' V ≤ -∫₀¹ Φ (a' W + a (G' - w #s))`. -/
theorem integral_deriv_mul_velocity_le {ι : Type*} {Φ a G G' : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦp : Function.Periodic Φ 1) (ha : ContDiff ℝ 1 a) (hap : Function.Periodic a 1)
    (hΦ0 : ∀ u, 0 ≤ Φ u) (ha0 : ∀ u, 0 ≤ a u)
    (hG : Continuous G) (hG01 : G 0 = G 1) {S : Set ℝ} (hS : S.Countable)
    (hGd : ∀ x ∈ Ioo (0 : ℝ) 1 \ S, HasDerivAt G (G' x) x)
    (hG'i : IntervalIntegrable G' volume 0 1) (w : ℝ) (hw : 0 ≤ w) (s : Finset ι)
    (c : ι → ℝ) :
    ∫ u in (0 : ℝ)..1, deriv Φ u *
        (a u * (G u + w * ∑ j ∈ s, (1 / 2 - Int.fract (u - c j)))) ≤
      -∫ u in (0 : ℝ)..1, Φ u *
        (deriv a u * (G u + w * ∑ j ∈ s, (1 / 2 - Int.fract (u - c j))) +
          a u * (G' u - w * s.card)) := by
  have hcΦ' : Continuous (deriv Φ) := hΦ.continuous_deriv le_rfl
  have hca' : Continuous (deriv a) := ha.continuous_deriv le_rfl
  have hSi := intervalIntegrable_sawtooth
  have iJ : ∀ j ∈ s, IntervalIntegrable
      (fun u => deriv Φ u * (a u * (1 / 2 - Int.fract (u - c j)))) volume 0 1 := fun j _ => by
    have := (hSi (c j)).continuousOn_mul (hcΦ'.mul ha.continuous).continuousOn
    refine this.congr fun u _ => ?_
    simp only [Pi.mul_apply]; ring
  have iJ' : ∀ j ∈ s, IntervalIntegrable
      (fun u => Φ u * (deriv a u * (1 / 2 - Int.fract (u - c j)) - a u)) volume 0 1 := fun j _ => by
    have h1 := (hSi (c j)).continuousOn_mul (hΦ.continuous.mul hca').continuousOn
    have h2 := (hΦ.continuous.mul ha.continuous).intervalIntegrable (μ := volume) 0 1
    refine (h1.sub h2).congr fun u _ => ?_
    simp only [Pi.mul_apply]; ring
  have iG : IntervalIntegrable (fun u => deriv Φ u * (a u * G u)) volume 0 1 :=
    (hcΦ'.mul (ha.continuous.mul hG)).intervalIntegrable _ _
  have iG' : IntervalIntegrable (fun u => Φ u * (deriv a u * G u + a u * G' u)) volume 0 1 := by
    have he : (fun u => Φ u * (deriv a u * G u + a u * G' u)) =
        fun u => Φ u * deriv a u * G u + (Φ u * a u) * G' u := by funext u; ring
    rw [he]
    exact ((hΦ.continuous.mul hca').mul hG).intervalIntegrable _ _ |>.add
      (hG'i.continuousOn_mul (hΦ.continuous.mul ha.continuous).continuousOn)
  have iS : IntervalIntegrable (fun u => w * ∑ j ∈ s,
      deriv Φ u * (a u * (1 / 2 - Int.fract (u - c j)))) volume 0 1 :=
    ((IntervalIntegrable.sum s iJ).const_mul w).congr fun u _ => by simp [Finset.sum_apply]
  have iS' : IntervalIntegrable (fun u => w * ∑ j ∈ s,
      Φ u * (deriv a u * (1 / 2 - Int.fract (u - c j)) - a u)) volume 0 1 :=
    ((IntervalIntegrable.sum s iJ').const_mul w).congr fun u _ => by simp [Finset.sum_apply]
  have eL : ∫ u in (0 : ℝ)..1, deriv Φ u *
        (a u * (G u + w * ∑ j ∈ s, (1 / 2 - Int.fract (u - c j)))) =
      (∫ u in (0 : ℝ)..1, deriv Φ u * (a u * G u)) +
        w * ∑ j ∈ s, ∫ u in (0 : ℝ)..1, deriv Φ u * (a u * (1 / 2 - Int.fract (u - c j))) := by
    rw [← intervalIntegral.integral_finset_sum iJ, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add iG iS]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [← Finset.mul_sum]; ring
  have eR : ∫ u in (0 : ℝ)..1, Φ u *
        (deriv a u * (G u + w * ∑ j ∈ s, (1 / 2 - Int.fract (u - c j))) +
          a u * (G' u - w * s.card)) =
      (∫ u in (0 : ℝ)..1, Φ u * (deriv a u * G u + a u * G' u)) +
        w * ∑ j ∈ s, ∫ u in (0 : ℝ)..1,
          Φ u * (deriv a u * (1 / 2 - Int.fract (u - c j)) - a u) := by
    rw [← intervalIntegral.integral_finset_sum iJ', ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add iG' iS']
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [eL, eR, integral_deriv_mul_ac hΦ hΦp ha hap hG hG01 hS hGd hG'i]
  have hsum : ∑ j ∈ s, ∫ u in (0 : ℝ)..1, deriv Φ u * (a u * (1 / 2 - Int.fract (u - c j))) ≤
      ∑ j ∈ s, -∫ u in (0 : ℝ)..1, Φ u * (deriv a u * (1 / 2 - Int.fract (u - c j)) - a u) :=
    Finset.sum_le_sum fun j _ => integral_deriv_mul_jump_le hΦ hΦp ha hap hΦ0 ha0 (c j)
  rw [Finset.sum_neg_distrib] at hsum
  nlinarith [mul_le_mul_of_nonneg_left hsum hw]

end RieszPoincare.Providers.PlanarCount
