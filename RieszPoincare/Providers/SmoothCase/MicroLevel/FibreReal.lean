module

public import Mathlib
public import Tablet.NormalizedTilt

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum#unconditioning`: the fibre inequality (L1507–L1516)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart; helpers with distinct names).

* `fibre_real`: on a fibre with unnormalised weight `V` on `E`, if the conditional Poincaré
  bound `∫_E (F - m)² V ≤ K ∫_E Gr V` (`m` the conditional mean) and the conditional probability
  bound `∫_{E ∩ A} V ≤ p ∫_E V` hold, then
  `∫_{E∩A} F² V ≤ 2K ∫_E Gr V + 2p ∫_E F² V` — the squared-mass inequality
  `E_ν[f² 1_A] ≤ 2 Var_ν f + 2 ν(A) E_ν[f²]` (L1507–L1514) applied at the data, unnormalised.
* `lintegral_tilt_indicator_le`: a real inequality between `∫_E φᵢ V` transfers to the
  lintegrals against the normalised tilt `NormalizedTilt μ V` (the Gibbs conditional).
-/

open MeasureTheory

namespace RieszPoincare.Providers.SmoothCase.MicroLevel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma integrable_of_abs_le [IsFiniteMeasure μ] {φ : Ω → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ x, |φ x| ≤ M) : Integrable φ μ :=
  Integrable.of_bound hφ.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)

lemma abs_sq_mul_le {F V : ℝ} {MF MV : ℝ} (hF : |F| ≤ MF) (hV0 : 0 ≤ V) (hV : V ≤ MV) :
    |F ^ 2 * V| ≤ MF ^ 2 * MV := by
  rw [abs_mul, abs_of_nonneg hV0, abs_pow]
  have h1 : |F| ^ 2 ≤ MF ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hF 2
  have h2 : 0 ≤ MF ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg |F|]

/-- **Fibre inequality** (squared-mass inequality at permitted data, L1507–L1516). -/
theorem fibre_real [IsFiniteMeasure μ] {E A : Set Ω} (hE : MeasurableSet E)
    (hA : MeasurableSet A) {F V Gr : Ω → ℝ} (hF : Measurable F) (hV : Measurable V)
    (hGr : Measurable Gr) {MF MV MG : ℝ} (hFb : ∀ x, |F x| ≤ MF) (hV0 : ∀ x, 0 ≤ V x)
    (hVb : ∀ x, V x ≤ MV) (hG0 : ∀ x, 0 ≤ Gr x) (hGb : ∀ x, Gr x ≤ MG) {K p : ℝ} (hp : 0 ≤ p)
    (hP : ∫ x in E, (F x - (∫ y in E, F y * V y ∂μ) / (∫ y in E, V y ∂μ)) ^ 2 * V x ∂μ ≤
      K * ∫ x in E, Gr x * V x ∂μ)
    (hAp : ∫ x in E ∩ A, V x ∂μ ≤ p * ∫ x in E, V x ∂μ) :
    ∫ x in E ∩ A, F x ^ 2 * V x ∂μ ≤
      2 * K * ∫ x in E, Gr x * V x ∂μ + 2 * p * ∫ x in E, F x ^ 2 * V x ∂μ := by
  set Z := ∫ y in E, V y ∂μ with hZ
  set I := ∫ y in E, F y * V y ∂μ with hI
  set Q := ∫ y in E, F y ^ 2 * V y ∂μ with hQ
  set m := I / Z with hm
  have iV : Integrable V μ := integrable_of_abs_le hV fun x => by
    rw [abs_of_nonneg (hV0 x)]; exact hVb x
  have iFV : Integrable (fun x => F x * V x) μ := by
    refine integrable_of_abs_le (hF.mul hV) (M := |MF| * MV) fun x => ?_
    rw [abs_mul, abs_of_nonneg (hV0 x)]
    exact mul_le_mul ((hFb x).trans (le_abs_self _)) (hVb x) (hV0 x) (abs_nonneg _)
  have iF2V : Integrable (fun x => F x ^ 2 * V x) μ :=
    integrable_of_abs_le ((hF.pow_const 2).mul hV) fun x => abs_sq_mul_le (hFb x) (hV0 x) (hVb x)
  have hexp : ∫ x in E, (F x - m) ^ 2 * V x ∂μ = Q - 2 * m * I + m ^ 2 * Z := by
    have e : (fun x => (F x - m) ^ 2 * V x) =
        fun x => (F x ^ 2 * V x - (2 * m) * (F x * V x)) + m ^ 2 * V x := by
      funext x; ring
    have i1 : Integrable (fun x => F x ^ 2 * V x - (2 * m) * (F x * V x)) (μ.restrict E) :=
      (iF2V.sub (iFV.const_mul (2 * m))).integrableOn
    have i2 : Integrable (fun x => m ^ 2 * V x) (μ.restrict E) :=
      (iV.const_mul (m ^ 2)).integrableOn
    have i3 : Integrable (fun x => (2 * m) * (F x * V x)) (μ.restrict E) :=
      (iFV.const_mul (2 * m)).integrableOn
    rw [e, integral_add i1 i2, integral_sub iF2V.integrableOn i3, integral_const_mul,
      integral_const_mul]
  have hQ0 : 0 ≤ Q := setIntegral_nonneg hE fun x _ => mul_nonneg (sq_nonneg _) (hV0 x)
  have hvar0 : 0 ≤ ∫ x in E, (F x - m) ^ 2 * V x ∂μ :=
    setIntegral_nonneg hE fun x _ => mul_nonneg (sq_nonneg _) (hV0 x)
  have hmZ : m ^ 2 * Z ≤ Q := by
    by_cases hZ0 : Z = 0
    · rw [hZ0, mul_zero]; exact hQ0
    · have hmI : m * Z = I := by rw [hm]; field_simp
      have : Q - 2 * m * I + m ^ 2 * Z = Q - m ^ 2 * Z := by rw [← hmI]; ring
      linarith [hexp ▸ hvar0]
  have hZ0 : 0 ≤ Z := setIntegral_nonneg hE fun x _ => hV0 x
  -- pointwise `F² ≤ 2 (F - m)² + 2 m²`
  have hpt : ∀ x, F x ^ 2 * V x ≤ 2 * ((F x - m) ^ 2 * V x) + 2 * m ^ 2 * V x := fun x => by
    have h : F x ^ 2 ≤ 2 * (F x - m) ^ 2 + 2 * m ^ 2 := by nlinarith [sq_nonneg (F x - 2 * m)]
    nlinarith [hV0 x]
  have iD : Integrable (fun x => (F x - m) ^ 2 * V x) μ := by
    have e : (fun x => (F x - m) ^ 2 * V x) =
        fun x => (F x ^ 2 * V x - (2 * m) * (F x * V x)) + m ^ 2 * V x := by
      funext x; ring
    rw [e]; exact (iF2V.sub (iFV.const_mul _)).add (iV.const_mul _)
  have hEA : MeasurableSet (E ∩ A) := hE.inter hA
  calc ∫ x in E ∩ A, F x ^ 2 * V x ∂μ
      ≤ ∫ x in E ∩ A, (2 * ((F x - m) ^ 2 * V x) + 2 * m ^ 2 * V x) ∂μ :=
        setIntegral_mono_on iF2V.integrableOn
          ((iD.const_mul 2).add (iV.const_mul _)).integrableOn hEA fun x _ => hpt x
    _ = 2 * ∫ x in E ∩ A, (F x - m) ^ 2 * V x ∂μ + 2 * m ^ 2 * ∫ x in E ∩ A, V x ∂μ := by
        have i1 : Integrable (fun x => 2 * ((F x - m) ^ 2 * V x)) (μ.restrict (E ∩ A)) :=
          (iD.const_mul 2).integrableOn
        have i2 : Integrable (fun x => 2 * m ^ 2 * V x) (μ.restrict (E ∩ A)) :=
          (iV.const_mul _).integrableOn
        rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
    _ ≤ 2 * ∫ x in E, (F x - m) ^ 2 * V x ∂μ + 2 * m ^ 2 * (p * Z) := by
        have h1 : ∫ x in E ∩ A, (F x - m) ^ 2 * V x ∂μ ≤ ∫ x in E, (F x - m) ^ 2 * V x ∂μ :=
          setIntegral_mono_set iD.integrableOn
            (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hV0 x))
            (Filter.Eventually.of_forall Set.inter_subset_left)
        have h2 : 2 * m ^ 2 * ∫ x in E ∩ A, V x ∂μ ≤ 2 * m ^ 2 * (p * Z) :=
          mul_le_mul_of_nonneg_left hAp (by positivity)
        linarith
    _ ≤ 2 * K * ∫ x in E, Gr x * V x ∂μ + 2 * p * Q := by
        have h3 : 2 * m ^ 2 * (p * Z) ≤ 2 * p * Q := by
          have := mul_le_mul_of_nonneg_left hmZ hp
          nlinarith
        nlinarith [hP]

/-- **Transfer to the Gibbs conditional**: a real inequality `∫_E φ₁ V ≤ ∫_E φ₂ V` between
nonnegative bounded tests gives the same inequality of `E`-restricted lintegrals against the
normalised tilt `NormalizedTilt μ V`. -/
theorem lintegral_tilt_indicator_le [IsFiniteMeasure μ] {V : Ω → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {MV : ℝ} (hVb : ∀ x, V x ≤ MV) {E : Set Ω} (hE : MeasurableSet E)
    {φ₁ φ₂ : Ω → ℝ} (h₁ : Measurable φ₁) (h₂ : Measurable φ₂) (h₁0 : ∀ x, 0 ≤ φ₁ x)
    (h₂0 : ∀ x, 0 ≤ φ₂ x) {M₁ M₂ : ℝ} (h₁b : ∀ x, φ₁ x ≤ M₁) (h₂b : ∀ x, φ₂ x ≤ M₂)
    (hle : ∫ x in E, φ₁ x * V x ∂μ ≤ ∫ x in E, φ₂ x * V x ∂μ) :
    ∫⁻ x, E.indicator (fun x => ENNReal.ofReal (φ₁ x)) x ∂(NormalizedTilt μ V) ≤
      ∫⁻ x, E.indicator (fun x => ENNReal.ofReal (φ₂ x)) x ∂(NormalizedTilt μ V) := by
  set Z := ∫ y, V y ∂μ
  have hρ : Measurable fun x => ENNReal.ofReal (V x / Z) :=
    ENNReal.measurable_ofReal.comp (hV.div_const _)
  have key : ∀ (φ : Ω → ℝ), Measurable φ → (∀ x, 0 ≤ φ x) → ∀ M, (∀ x, φ x ≤ M) →
      ∫⁻ x, E.indicator (fun x => ENNReal.ofReal (φ x)) x ∂(NormalizedTilt μ V) =
        ENNReal.ofReal Z⁻¹ * ENNReal.ofReal (∫ x in E, φ x * V x ∂μ) := by
    intro φ hφ hφ0 M hφb
    have hiφ : Integrable (fun x => φ x * V x) μ := by
      refine integrable_of_abs_le (hφ.mul hV) (M := |M| * MV) fun x => ?_
      rw [abs_mul, abs_of_nonneg (hV0 x), abs_of_nonneg (hφ0 x)]
      exact mul_le_mul ((hφb x).trans (le_abs_self _)) (hVb x) (hV0 x) (abs_nonneg _)
    have hmi : Measurable (E.indicator fun x => ENNReal.ofReal (φ x)) :=
      (ENNReal.measurable_ofReal.comp hφ).indicator hE
    show ∫⁻ x, E.indicator (fun x => ENNReal.ofReal (φ x)) x
        ∂(μ.withDensity fun x => ENNReal.ofReal (V x / Z)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hρ hmi]
    have e : ∀ x, ((fun x => ENNReal.ofReal (V x / Z)) * E.indicator
        (fun x => ENNReal.ofReal (φ x))) x =
        ENNReal.ofReal Z⁻¹ * E.indicator (fun x => ENNReal.ofReal (φ x * V x)) x := by
      intro x
      simp only [Pi.mul_apply, Set.indicator]
      split_ifs
      · rw [div_eq_mul_inv, mul_comm (V x), ENNReal.ofReal_mul' (hV0 x),
          ENNReal.ofReal_mul (hφ0 x)]
        ring
      · simp
    simp_rw [e]
    have hmi' : Measurable (E.indicator fun x => ENNReal.ofReal (φ x * V x)) :=
      (ENNReal.measurable_ofReal.comp (hφ.mul hV)).indicator hE
    rw [lintegral_const_mul _ hmi',
      lintegral_indicator hE, ofReal_integral_eq_lintegral_ofReal hiφ.integrableOn
        (Filter.Eventually.of_forall fun x => mul_nonneg (hφ0 x) (hV0 x))]
  rw [key φ₁ h₁ h₁0 M₁ h₁b, key φ₂ h₂ h₂0 M₂ h₂b]
  gcongr

end RieszPoincare.Providers.SmoothCase.MicroLevel
