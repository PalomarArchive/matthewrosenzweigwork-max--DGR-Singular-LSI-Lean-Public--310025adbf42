module

/-
Positivity of the heat quadratic form on `𝕋^d` (heat-subordination route to
`prop:periodic-bulk#kernel-facts`, App. A L4357–L4358, L4512–L4515):
for `t > 0` and `f ∈ L¹`,
`∫∫ f(x) (H_t(x-y) - 1) f(y) = ∫ (H_{t/2} f)² - (∫ f)² ≥ 0`
(semigroup `H_t = H_{t/2} * H_{t/2}`, evenness, `∫ H = 1`, Jensen).
-/
public import RieszPoincare.Providers.PeriodicBulk.HeatBounds
public import RieszPoincare.Providers.TorusKernel.KernelRegularity
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory ProbabilityTheory

variable {d : ℕ}

local notation "𝕋" => UnitAddTorus (Fin d)

lemma heat_bounded (u : ℝ) (hu : 0 < u) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : 𝕋, |HeatKernel d u x| ≤ B := by
  have hc := (HeatKernelFacts d u hu).1
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hc.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x => (by
    have := hC x (Set.mem_univ x); rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _))⟩

lemma integral_heat_sub (u : ℝ) (hu : 0 < u) (x : 𝕋) :
    ∫ v, HeatKernel d u (x - v) = 1 := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure 𝕋) x).integral_comp'
    (f := MeasurableEquiv.subLeft x) (HeatKernel d u)
  exact h.trans (HeatKernelFacts d u hu).2.2.2.1

/-- The smoothed function `φ(v) = ∫ f(x) H_u(x - v) dx`. -/
noncomputable def heatSmooth (u : ℝ) (f : 𝕋 → ℝ) (v : 𝕋) : ℝ := ∫ x, f x * HeatKernel d u (x - v)

theorem heat_quadratic_nonneg (t : ℝ) (ht : 0 < t) (f : 𝕋 → ℝ) (hfm : Measurable f)
    (hf : Integrable f) :
    0 ≤ ∫ p : 𝕋 × 𝕋, f p.1 * (HeatKernel d t (p.1 - p.2) - 1) * f p.2
      ∂((volume : Measure 𝕋).prod volume) := by
  haveI := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set u := t / 2
  have hu : 0 < u := by positivity
  obtain ⟨B, hB0, hB⟩ := heat_bounded (d := d) u hu
  obtain ⟨Bt, hBt0, hBt⟩ := heat_bounded (d := d) t ht
  have hHm : ∀ r, 0 < r → Measurable (HeatKernel d r) := fun r hr =>
    (HeatKernelFacts d r hr).1.measurable
  have hsub : Measurable fun p : 𝕋 × 𝕋 => p.1 - p.2 := measurable_fst.sub measurable_snd
  have hff : Integrable (fun p : 𝕋 × 𝕋 => f p.1 * f p.2) (volume.prod volume) :=
    hf.mul_prod hf
  -- integrability of `f(x) H(x - y) f(y)` for a bounded `H`
  have hbdd : ∀ (K : 𝕋 × 𝕋 → ℝ), Measurable K → (∀ p, |K p| ≤ Bt) →
      Integrable (fun p : 𝕋 × 𝕋 => f p.1 * K p * f p.2) (volume.prod volume) := by
    intro K hK hKB
    refine (hff.abs.const_mul Bt).mono
      (((hfm.comp measurable_fst).mul hK).mul (hfm.comp measurable_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (mul_nonneg hBt0 (abs_nonneg _)), abs_mul]
    have := hKB p
    nlinarith [abs_nonneg (f p.1), abs_nonneg (f p.2), mul_nonneg (abs_nonneg (f p.1))
      (abs_nonneg (f p.2))]
  have hI1 := hbdd (fun p => HeatKernel d t (p.1 - p.2)) ((hHm t ht).comp hsub)
    (fun p => hBt _)
  -- split off the constant
  have hsplit : ∫ p : 𝕋 × 𝕋, f p.1 * (HeatKernel d t (p.1 - p.2) - 1) * f p.2
        ∂((volume : Measure 𝕋).prod volume) =
      ∫ p : 𝕋 × 𝕋, f p.1 * HeatKernel d t (p.1 - p.2) * f p.2 ∂((volume : Measure 𝕋).prod volume) -
        ∫ p : 𝕋 × 𝕋, f p.1 * f p.2 ∂((volume : Measure 𝕋).prod volume) := by
    rw [← integral_sub hI1 hff]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only; ring
  have hmean : ∫ p : 𝕋 × 𝕋, f p.1 * f p.2 ∂((volume : Measure 𝕋).prod volume) =
      (∫ x, f x) ^ 2 := by
    rw [integral_prod_mul f f, sq]
  -- semigroup: `H_t(x - y) = ∫ H_u(x - v) H_u(v - y) dv`
  have hsemi : ∀ x y : 𝕋, HeatKernel d t (x - y) =
      ∫ v, HeatKernel d u (x - v) * HeatKernel d u (v - y) := by
    intro x y
    have h := (HeatKernelFacts d u hu).2.2.2.2.2 u hu (x - y)
    rw [show u + u = t by simp [u]] at h
    have h2 := (Measure.measurePreserving_sub_left (volume : Measure 𝕋) x).integral_comp'
      (f := MeasurableEquiv.subLeft x) (fun w => HeatKernel d u w * HeatKernel d u (x - y - w))
    rw [← h, HeatSemigroup, ← h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    show HeatKernel d u (x - v) * HeatKernel d u (x - y - (x - v)) = _
    congr 2
    abel
  have heven : ∀ z : 𝕋, HeatKernel d u (-z) = HeatKernel d u z := (HeatKernelFacts d u hu).2.2.1
  -- triple integrand on `((x, y), v)`
  set F : (𝕋 × 𝕋) × 𝕋 → ℝ := fun q =>
    f q.1.1 * HeatKernel d u (q.1.1 - q.2) * (HeatKernel d u (q.2 - q.1.2) * f q.1.2)
  have hFm : Measurable F :=
    ((hfm.comp (measurable_fst.comp measurable_fst)).mul ((hHm u hu).comp
      ((measurable_fst.comp measurable_fst).sub measurable_snd))).mul
      (((hHm u hu).comp (measurable_snd.sub (measurable_snd.comp measurable_fst))).mul
        (hfm.comp (measurable_snd.comp measurable_fst)))
  have hFint : Integrable F ((volume.prod volume).prod volume) := by
    refine (((hff.abs.const_mul (B ^ 2)).mul_prod (integrable_const (1 : ℝ)))).mono
      hFm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    simp only [F, Real.norm_eq_abs, mul_one]
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg B) (abs_nonneg _)), abs_mul, abs_mul, abs_mul,
      abs_mul]
    have h1 := hB (q.1.1 - q.2); have h2 := hB (q.2 - q.1.2)
    have h12 := mul_le_mul h1 h2 (abs_nonneg _) hB0
    have hx := abs_nonneg (f q.1.1); have hy := abs_nonneg (f q.1.2)
    calc |f q.1.1| * |HeatKernel d u (q.1.1 - q.2)| * (|HeatKernel d u (q.2 - q.1.2)| * |f q.1.2|)
        = (|HeatKernel d u (q.1.1 - q.2)| * |HeatKernel d u (q.2 - q.1.2)|) *
          (|f q.1.1| * |f q.1.2|) := by ring
      _ ≤ (B * B) * (|f q.1.1| * |f q.1.2|) := by gcongr
      _ = B ^ 2 * (|f q.1.1| * |f q.1.2|) := by ring
  -- `φ(v)`
  set φ : 𝕋 → ℝ := heatSmooth u f
  have hA : ∫ p : 𝕋 × 𝕋, f p.1 * HeatKernel d t (p.1 - p.2) * f p.2
        ∂((volume : Measure 𝕋).prod volume) =
      ∫ p : 𝕋 × 𝕋, (∫ v : 𝕋, F (p, v)) ∂((volume : Measure 𝕋).prod volume) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [F]
    rw [hsemi, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only; ring
  have hD : ∀ v : 𝕋, ∫ p : 𝕋 × 𝕋, F (p, v) ∂((volume : Measure 𝕋).prod volume) = φ v ^ 2 := by
    intro v
    simp only [F]
    rw [integral_prod_mul (fun x => f x * HeatKernel d u (x - v))
      (fun y => HeatKernel d u (v - y) * f y), sq]
    congr 1
    simp only [φ, heatSmooth]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [← heven (v - y), neg_sub, mul_comm]
  have hquad : ∫ p : 𝕋 × 𝕋, f p.1 * HeatKernel d t (p.1 - p.2) * f p.2
      ∂((volume : Measure 𝕋).prod volume) = ∫ v, φ v ^ 2 := by
    rw [hA, ← integral_prod F hFint, integral_prod_symm F hFint]
    exact integral_congr_ae (Filter.Eventually.of_forall hD)
  -- `∫ φ = ∫ f`
  have hG : Integrable (fun q : 𝕋 × 𝕋 => f q.2 * HeatKernel d u (q.2 - q.1))
      (volume.prod volume) := by
    refine (((integrable_const (1 : ℝ)).mul_prod hf.abs).const_mul B).mono
      ((hfm.comp measurable_snd).mul ((hHm u hu).comp (measurable_snd.sub
        measurable_fst))).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    simp only [Real.norm_eq_abs, one_mul]
    rw [abs_of_nonneg (mul_nonneg hB0 (abs_nonneg _)), abs_mul]
    have := hB (q.2 - q.1)
    nlinarith [abs_nonneg (f q.2), abs_nonneg (HeatKernel d u (q.2 - q.1))]
  have hint_phi : ∫ v, φ v = ∫ x, f x := by
    simp only [φ, heatSmooth]
    have := integral_integral_swap (μ := (volume : Measure 𝕋)) (ν := (volume : Measure 𝕋))
      (f := fun v x => f x * HeatKernel d u (x - v)) hG
    rw [this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [integral_const_mul, integral_heat_sub u hu x, mul_one]
  -- `φ` is bounded and measurable
  have hφm : Measurable φ :=
    (((hfm.comp measurable_snd).mul ((hHm u hu).comp (measurable_snd.sub
      measurable_fst))).stronglyMeasurable.integral_prod_right').measurable
  have hφb : ∀ v, |φ v| ≤ B * ∫ x, |f x| := by
    intro v
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hf.abs.const_mul B) (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [abs_mul]
    have := hB (x - v)
    nlinarith [abs_nonneg (f x), abs_nonneg (HeatKernel d u (x - v))]
  have hφL2 : MemLp φ 2 volume :=
    MemLp.of_bound hφm.aestronglyMeasurable (B * ∫ x, |f x|)
      (Filter.Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hφb v)
  have hvar := variance_nonneg φ (volume : Measure 𝕋)
  rw [variance_eq_sub hφL2, hint_phi] at hvar
  rw [hsplit, hmean, hquad]
  simpa [Pi.pow_apply] using hvar

end RieszPoincare.Providers.PeriodicBulk
