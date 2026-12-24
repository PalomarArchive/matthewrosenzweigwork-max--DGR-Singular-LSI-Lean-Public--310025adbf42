module

public import RieszPoincare.Providers.SmoothCase.Defs
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

set_option autoImplicit false

/-!
# Empirical measures on `𝕋^d` (`eq:macrobnd#empirical-limit-extraction`, L654–L659)

INTERNAL PROVIDER DEFINITIONS (no frozen counterpart), citing the source
`Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, Section `sec:macro`:

* `EmpSpace d` — the space `𝒫(𝕋^d)` of probability measures on `𝕋^d` with the topology of weak
  convergence and its Borel σ-algebra (a type synonym of `ProbabilityMeasure (𝕋^d)`, so that the
  Borel σ-algebra of the weak topology is used instead of the Giry σ-algebra).  It is compact and
  metrizable (Prokhorov, L656–L657: "the compact space of probabilities on `𝕋^d`").
* `empMeasure X = N⁻¹ ∑_i δ_{x_i}` and `emp X : EmpSpace d` (L655), continuous in `X`.
* `empMeasure_cell`: the empirical mass of a level-`j` dyadic cell is `cellCount / N`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace RieszPoincare.Providers.SmoothCase.Macro

open RieszPoincare.Providers.PeriodicBulk

/-- `𝒫(𝕋^d)` with the weak topology and its Borel σ-algebra. -/
def EmpSpace (d : ℕ) : Type := ProbabilityMeasure (UnitAddTorus (Fin d))

variable {d : ℕ}

noncomputable instance : TopologicalSpace (EmpSpace d) :=
  inferInstanceAs (TopologicalSpace (ProbabilityMeasure (UnitAddTorus (Fin d))))

noncomputable instance : MeasurableSpace (EmpSpace d) := borel _

instance : BorelSpace (EmpSpace d) := ⟨rfl⟩

instance : CompactSpace (EmpSpace d) :=
  inferInstanceAs (CompactSpace (ProbabilityMeasure (UnitAddTorus (Fin d))))

instance : TopologicalSpace.MetrizableSpace (EmpSpace d) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (ProbabilityMeasure (UnitAddTorus (Fin d))))

instance : TopologicalSpace.SeparableSpace (EmpSpace d) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (EmpSpace d)
  infer_instance

/-- The underlying measure of a point of `EmpSpace d`. -/
noncomputable def EmpSpace.toMeasure (μ : EmpSpace d) : Measure (UnitAddTorus (Fin d)) :=
  ProbabilityMeasure.toMeasure (Ω := UnitAddTorus (Fin d)) μ

instance (μ : EmpSpace d) : IsProbabilityMeasure μ.toMeasure :=
  (show ProbabilityMeasure (UnitAddTorus (Fin d)) from μ).2

/-! ### The empirical measure -/

section Empirical

variable {n : ℕ}

/-- The empirical measure `μ_N = N⁻¹ ∑_i δ_{x_i}` (L655). -/
noncomputable def empMeasure (X : Fin n → UnitAddTorus (Fin d)) : Measure (UnitAddTorus (Fin d)) :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (X i)

theorem empMeasure_apply (X : Fin n → UnitAddTorus (Fin d)) {S : Set (UnitAddTorus (Fin d))}
    (hS : MeasurableSet S) :
    empMeasure X S = (n : ℝ≥0∞)⁻¹ * ∑ i, S.indicator 1 (X i) := by
  simp only [empMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ hS, smul_eq_mul]

theorem empMeasure_univ (hn : n ≠ 0) (X : Fin n → UnitAddTorus (Fin d)) :
    empMeasure X univ = 1 := by
  rw [empMeasure_apply X MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)

theorem isProbabilityMeasure_empMeasure (hn : n ≠ 0) (X : Fin n → UnitAddTorus (Fin d)) :
    IsProbabilityMeasure (empMeasure X) :=
  ⟨empMeasure_univ hn X⟩

/-- The empirical measure as a probability measure (for `n = 0` an arbitrary one). -/
noncomputable def empPM (X : Fin n → UnitAddTorus (Fin d)) : ProbabilityMeasure (UnitAddTorus (Fin d)) :=
  if hn : n = 0 then ⟨Measure.dirac 0, inferInstance⟩
  else ⟨empMeasure X, isProbabilityMeasure_empMeasure hn X⟩

/-- The empirical measure as a point of `EmpSpace d`. -/
noncomputable def emp (X : Fin n → UnitAddTorus (Fin d)) : EmpSpace d := empPM X

theorem empPM_of_ne (hn : n ≠ 0) (X : Fin n → UnitAddTorus (Fin d)) :
    empPM X = ⟨empMeasure X, isProbabilityMeasure_empMeasure hn X⟩ := by
  unfold empPM
  exact dif_neg hn

theorem emp_toMeasure (hn : n ≠ 0) (X : Fin n → UnitAddTorus (Fin d)) :
    (emp X).toMeasure = empMeasure X := by
  show ProbabilityMeasure.toMeasure (empPM X) = _
  rw [empPM_of_ne hn]
  rfl

theorem integral_empMeasure (X : Fin n → UnitAddTorus (Fin d))
    (F : UnitAddTorus (Fin d) →ᵇ ℝ) :
    ∫ x, F x ∂(empMeasure X) = (n : ℝ)⁻¹ * ∑ i, F (X i) := by
  rw [empMeasure, integral_smul_measure, integral_finsetSum_measure
    (fun i _ => (F.integrable (Measure.dirac (X i))))]
  simp [integral_dirac]

theorem continuous_empPM :
    Continuous (empPM : (Fin n → UnitAddTorus (Fin d)) → ProbabilityMeasure _) := by
  by_cases hn : n = 0
  · subst hn
    have : (empPM : (Fin 0 → UnitAddTorus (Fin d)) → ProbabilityMeasure _) =
        fun _ => ⟨Measure.dirac 0, inferInstance⟩ := by
      funext X; exact dif_pos rfl
    rw [this]; exact continuous_const
  · rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    intro F
    have : (fun X : Fin n → UnitAddTorus (Fin d) =>
        ∫ ω, F ω ∂((empPM X : ProbabilityMeasure (UnitAddTorus (Fin d))) :
          Measure (UnitAddTorus (Fin d)))) = fun X => (n : ℝ)⁻¹ * ∑ i, F (X i) := by
      funext X
      rw [← integral_empMeasure X F, ← emp_toMeasure hn X]
      rfl
    rw [this]
    fun_prop

theorem continuous_emp : Continuous (emp : (Fin n → UnitAddTorus (Fin d)) → EmpSpace d) :=
  continuous_empPM

theorem measurable_emp : Measurable (emp : (Fin n → UnitAddTorus (Fin d)) → EmpSpace d) :=
  continuous_emp.measurable

end Empirical

end RieszPoincare.Providers.SmoothCase.Macro
