module

public import Tablet.ProbabilityMapCompat

public import RieszPoincare.Providers.SmoothCase.Macro.Cells

@[expose] public section

set_option autoImplicit false

/-!
# The law of the empirical measure under `f_N² P` (`eq:macrobnd#empirical-limit-extraction`)

INTERNAL PROVIDER DEFINITIONS AND LEMMAS (source L654–L659): the squared-test law
`sqLaw f P = f² P`, the law `empLaw` of `μ_N` under it as a point of `𝒫(𝒫(𝕋^d))`, the identity
`∫ F d(empLaw) = E_P[f² F(μ_N)]`, and the compactness extraction
`exists_subseq_tendsto_empLaw` (Prokhorov: `𝒫(𝕋^d)` is compact metrizable, hence so is
`𝒫(𝒫(𝕋^d))`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace RieszPoincare.Providers.SmoothCase.Macro

open RieszPoincare.Providers.PeriodicBulk

variable {d n : ℕ}

/-- The squared-test law `f² P`. -/
noncomputable def sqLaw (f : Configuration d n → ℝ) (P : Measure (Configuration d n)) :
    Measure (Configuration d n) :=
  P.withDensity fun X => ((f X ^ 2).toNNReal : ℝ≥0∞)

theorem sqLaw_apply (f : Configuration d n → ℝ) (P : Measure (Configuration d n))
    {S : Set (Configuration d n)} (hS : MeasurableSet S) :
    sqLaw f P S = ∫⁻ X in S, ENNReal.ofReal (f X ^ 2) ∂P :=
  withDensity_apply _ hS

/-- `∫_S f² dP = (f² P)(S)` for measurable `S` and square-integrable `f`. -/
theorem setIntegral_sq_eq_sqLaw (f : Configuration d n → ℝ) (P : Measure (Configuration d n))
    (hf : Integrable (fun X => f X ^ 2) P) {S : Set (Configuration d n)} (hS : MeasurableSet S) :
    ∫ X in S, f X ^ 2 ∂P = (sqLaw f P S).toReal := by
  rw [sqLaw_apply f P hS, ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn
    (Eventually.of_forall fun X => sq_nonneg (f X)), ENNReal.toReal_ofReal
    (setIntegral_nonneg hS fun X _ => sq_nonneg (f X))]

theorem isProbabilityMeasure_sqLaw (f : Configuration d n → ℝ) (P : Measure (Configuration d n))
    (hf : Integrable (fun X => f X ^ 2) P) (h1 : ∫ X, f X ^ 2 ∂P = 1) :
    IsProbabilityMeasure (sqLaw f P) := by
  constructor
  rw [sqLaw_apply f P MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun X => sq_nonneg (f X)), h1,
    ENNReal.ofReal_one]

/-- The law of the empirical measure `μ_N` under `f² P`, as a point of `𝒫(𝒫(𝕋^d))`. -/
noncomputable def empLaw (f : Configuration d n → ℝ) (P : Measure (Configuration d n))
    [IsProbabilityMeasure (sqLaw f P)] : ProbabilityMeasure (EmpSpace d) :=
  ⟨(sqLaw f P).map emp, Measure.isProbabilityMeasure_map measurable_emp.aemeasurable⟩

theorem empLaw_apply (f : Configuration d n → ℝ) (P : Measure (Configuration d n))
    [IsProbabilityMeasure (sqLaw f P)] {S : Set (EmpSpace d)} (hS : MeasurableSet S) :
    ((empLaw f P : ProbabilityMeasure (EmpSpace d)) : Measure (EmpSpace d)) S =
      sqLaw f P (emp ⁻¹' S) :=
  Measure.map_apply measurable_emp hS

/-- `∫ F d(law of μ_N under f² P) = E_P[f² F(μ_N)]`. -/
theorem integral_empLaw (f : Configuration d n → ℝ) (hfm : Measurable f)
    (P : Measure (Configuration d n)) [IsProbabilityMeasure (sqLaw f P)]
    (F : EmpSpace d →ᵇ ℝ) :
    ∫ μ, F μ ∂((empLaw f P : ProbabilityMeasure (EmpSpace d)) : Measure (EmpSpace d)) =
      ∫ X, f X ^ 2 * F (emp X) ∂P := by
  show ∫ μ, F μ ∂((sqLaw f P).map emp) = _
  rw [integral_map measurable_emp.aemeasurable F.continuous.aestronglyMeasurable, sqLaw,
    integral_withDensity_eq_integral_smul ((hfm.pow_const 2).real_toNNReal)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (sq_nonneg (f X))]

/-- **`eq:macrobnd#empirical-limit-extraction`** (L654–L659): every sequence in the compact
metrizable space `𝒫(𝒫(𝕋^d))` has a convergent subsequence. -/
theorem exists_subseq_tendsto (Λ : ℕ → ProbabilityMeasure (EmpSpace d)) :
    ∃ Q : ProbabilityMeasure (EmpSpace d), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (Λ ∘ φ) atTop (𝓝 Q) :=
  CompactSpace.tendsto_subseq Λ

end RieszPoincare.Providers.SmoothCase.Macro
