module

/-
The conditional replacement gap written against the *unnormalized* tagged density
(App. A, L4443–L4474). For a density `0 ≤ t ≤ 1` on a probability space `(E, σ)` with
`Z = ∫ t dσ > 0`, the constrained tagged law is `ν = Z⁻¹ t σ` (`tiltMeas`). With a symmetric
missing-rate kernel `0 ≤ R ≤ 1` of row mass `∫ t(z) R(x,z) dσ(z) ≤ δ Z` (i.e. `≤ δ` in `ν`),
`δ ≤ 1/4` and `z₀ ≤ Z`, the conditional gap `conditional_replacement_gap` gives

  `(z₀/4) ∫ t(x) ∫ t(z) (1 - R)(φ(z) - φ(x))² ≤ ∫ t(x) (∫ t(z)(1 - R)(φ(z) - φ(x)))²`,

which is the integrand form of `eq:periodic-bulk-diagonal` for one label and one `Y`.
-/
public import RieszPoincare.Providers.PeriodicBulk.ConditionalGap
public import RieszPoincare.Providers.PeriodicBulk.OperatorFormulas

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory ProbabilityTheory

section Tilted

variable {E : Type*} [MeasurableSpace E] (σ : Measure E) [IsProbabilityMeasure σ]
  (t : E → ℝ)

/-- The normalized tilted law `ν = Z⁻¹ t σ`, `Z = ∫ t dσ` (the constrained tagged law
`ν*_Y`, L4443). -/
noncomputable def tiltMeas : Measure E :=
  ENNReal.ofReal (∫ x, t x ∂σ)⁻¹ • σ.withDensity (fun x => ENNReal.ofReal (t x))

variable {t} (htm : Measurable t) (ht0 : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1)

include htm ht0 ht1 in
lemma integrable_tilt : Integrable t σ :=
  (integrable_const (1 : ℝ)).mono htm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ht0 x), abs_one]; exact ht1 x)

omit [IsProbabilityMeasure σ] in
include htm ht0 in
lemma integral_tiltMeas (h : E → ℝ) :
    ∫ x, h x ∂(tiltMeas σ t) = (∫ x, t x ∂σ)⁻¹ * ∫ x, t x * h x ∂σ := by
  rw [tiltMeas, integral_smul_measure, integral_withDensity_ofReal _ htm ht0,
    ENNReal.toReal_ofReal (inv_nonneg.2 (integral_nonneg ht0)), smul_eq_mul]

include htm ht0 ht1 in
lemma tiltMeas_isProb (hZ : 0 < ∫ x, t x ∂σ) : IsProbabilityMeasure (tiltMeas σ t) := by
  constructor
  rw [tiltMeas, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_tilt σ htm ht0 ht1)
      (Filter.Eventually.of_forall ht0), smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hZ.le), inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

omit [IsProbabilityMeasure σ] in
include htm ht0 in
lemma integrable_tiltMeas_iff (hZ : 0 < ∫ x, t x ∂σ) (h : E → ℝ) :
    Integrable h (tiltMeas σ t) ↔ Integrable (fun x => t x * h x) σ := by
  rw [tiltMeas, integrable_smul_measure (by simpa using hZ) ENNReal.ofReal_ne_top,
    integrable_withDensity_ofReal _ htm ht0]

include htm ht0 ht1 in
/-- **Tilted conditional gap** (integrand form of `eq:periodic-bulk-diagonal` for one label
and one exterior configuration). -/
theorem tilted_gap (R : E → E → ℝ) (hRm : Measurable fun q : E × E => R q.1 q.2)
    (hRsym : ∀ x z, R x z = R z x) (hR0 : ∀ x z, 0 ≤ R x z) (hR1 : ∀ x z, R x z ≤ 1)
    (δ z₀ : ℝ) (hδ : δ ≤ 1 / 4) (hZ : 0 < ∫ x, t x ∂σ) (hz : z₀ ≤ ∫ x, t x ∂σ)
    (hrow : ∀ x, ∫ z, t z * R x z ∂σ ≤ δ * ∫ x, t x ∂σ)
    (φ : E → ℝ) (hφm : Measurable φ) (hφ2 : Integrable (fun x => t x * φ x ^ 2) σ) :
    z₀ / 4 * ∫ x, t x * ∫ z, t z * ((1 - R x z) * (φ z - φ x) ^ 2) ∂σ ∂σ ≤
      ∫ x, t x * (∫ z, t z * ((1 - R x z) * (φ z - φ x)) ∂σ) ^ 2 ∂σ := by
  set Z := ∫ x, t x ∂σ with hZdef
  set ν := tiltMeas σ t
  have : IsProbabilityMeasure ν := tiltMeas_isProb σ htm ht0 ht1 hZ
  have hint : ∀ h : E → ℝ, ∫ x, h x ∂ν = Z⁻¹ * ∫ x, t x * h x ∂σ :=
    integral_tiltMeas σ htm ht0
  have hZne : Z ≠ 0 := hZ.ne'
  have hφ2ν : Integrable (fun x => φ x ^ 2) ν :=
    (integrable_tiltMeas_iff σ htm ht0 hZ _).2 hφ2
  have hrowν : ∀ x, ∫ z, R x z ∂ν ≤ δ := by
    intro x
    rw [hint]
    calc Z⁻¹ * ∫ z, t z * R x z ∂σ ≤ Z⁻¹ * (δ * Z) :=
          mul_le_mul_of_nonneg_left (hrow x) (inv_nonneg.2 hZ.le)
      _ = δ := by field_simp
  obtain ⟨hvar, hgap⟩ := conditional_replacement_gap ν hφm hφ2ν R hRm hRsym hR0 hR1 δ hrowν Z hZ.le
  -- the generator in `σ`-form
  have hgen : ∀ x, condGen ν (fun x z => Z * (1 - R x z)) φ x =
      ∫ z, t z * ((1 - R x z) * (φ z - φ x)) ∂σ := by
    intro x
    rw [condGen, hint]
    have : (fun z => t z * (Z * (1 - R x z) * (φ z - φ x))) =
        fun z => Z * (t z * ((1 - R x z) * (φ z - φ x))) := by funext z; ring
    rw [this, integral_const_mul]; field_simp
  have hB : ∫ x, t x * (∫ z, t z * ((1 - R x z) * (φ z - φ x)) ∂σ) ^ 2 ∂σ =
      Z * ∫ x, condGen ν (fun x z => Z * (1 - R x z)) φ x ^ 2 ∂ν := by
    rw [hint]
    simp_rw [hgen]
    field_simp
  -- the form in `σ`-form
  set K : E × E → ℝ := fun q => (1 - R q.1 q.2) * (φ q.2 - φ q.1) ^ 2
  have hKi : Integrable K (ν.prod ν) := by
    refine integrable_prod_quad ν hφm hφ2ν (fun x z => 1 - R x z) (measurable_const.sub hRm) 1
      (fun x z => by rw [abs_le]; constructor <;> linarith [hR0 x z, hR1 x z]) _
      (((hφm.comp measurable_snd).sub (hφm.comp measurable_fst)).pow_const 2) (fun q => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (φ q.1), abs_nonneg (φ q.2), sq_nonneg (φ q.1 + φ q.2),
      mul_nonneg (abs_nonneg (φ q.1)) (abs_nonneg (φ q.2))]
  have hinner : ∀ x, ∫ z, t z * ((1 - R x z) * (φ z - φ x) ^ 2) ∂σ =
      Z * ∫ z, K (x, z) ∂ν := by
    intro x
    rw [hint, mul_inv_cancel_left₀ hZne]
  have hA : ∫ x, t x * ∫ z, t z * ((1 - R x z) * (φ z - φ x) ^ 2) ∂σ ∂σ =
      2 * Z * condForm ν (fun x z => Z * (1 - R x z)) φ := by
    simp_rw [hinner]
    have h1 : ∫ x, t x * (Z * ∫ z, K (x, z) ∂ν) ∂σ = Z * (Z * ∫ x, ∫ z, K (x, z) ∂ν ∂ν) := by
      rw [hint]
      have : (fun x => t x * (Z * ∫ z, K (x, z) ∂ν)) = fun x => Z * (t x * ∫ z, K (x, z) ∂ν) := by
        funext x; ring
      rw [this, integral_const_mul]; field_simp
    rw [h1, ← integral_prod K hKi, condForm]
    have : (fun q : E × E => Z * (1 - R q.1 q.2) * (φ q.2 - φ q.1) ^ 2) = fun q => Z * K q := by
      funext q; simp only [K]; ring
    rw [this, integral_const_mul]; ring
  rw [hA, hB]
  have hJ0 : 0 ≤ condForm ν (fun x z => Z * (1 - R x z)) φ :=
    mul_nonneg (by norm_num) (integral_nonneg fun q =>
      mul_nonneg (mul_nonneg hZ.le (by linarith [hR1 q.1 q.2])) (sq_nonneg _))
  have hc : z₀ / 2 ≤ Z * (1 - 2 * δ) := by nlinarith
  have := mul_le_mul_of_nonneg_right hc hJ0
  have h2 : z₀ / 2 * condForm ν (fun x z => Z * (1 - R x z)) φ ≤
      ∫ x, condGen ν (fun x z => Z * (1 - R x z)) φ x ^ 2 ∂ν := this.trans hgap
  nlinarith

end Tilted

end RieszPoincare.Providers.PeriodicBulk
