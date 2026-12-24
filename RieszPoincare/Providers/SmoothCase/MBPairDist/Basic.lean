module

public import RieszPoincare.Providers.SmoothCase.MacroBnd.Interfaces

@[expose] public section

set_option autoImplicit false

/-!
# Basic facts on smooth fields on `𝕋^d` (support for `MBPairDist`)

* functions read through the representative `torusRep` of a continuous lift are measurable and
  bounded;
* a smooth field `v` (`SmoothField v`) is measurable and bounded, and so is `torusDiv v`;
* smooth fields form a submodule, and `torusDiv` is linear on it.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MBPairDist

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase.MacroBnd
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

theorem measurable_comp_torusRep {Y : Type*} [NormedAddCommGroup Y] [MeasurableSpace Y]
    [BorelSpace Y] {F : (E d) → Y} (hF : Continuous F) :
    Measurable (fun x : UnitAddTorus (Fin d) => F (torusRep d x)) :=
  hF.measurable.comp (torusRep_measurable d)

theorem exists_bound_comp_torusRep {Y : Type*} [NormedAddCommGroup Y] {F : (E d) → Y}
    (hF : Continuous F) : ∃ M, 0 ≤ M ∧ ∀ x : UnitAddTorus (Fin d), ‖F (torusRep d x)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (unitBox_compact d).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun x => (hM _ (torusRep_mem_unitBox d x)).trans
    (le_max_left _ _)⟩

theorem field_eq_lift (v : UnitAddTorus (Fin d) → E d) (x : UnitAddTorus (Fin d)) :
    v x = v (torusProj d (torusRep d x)) := by rw [torusProj_torusRep]

theorem sf_measurable {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    Measurable v := by
  have h := measurable_comp_torusRep (d := d) (ContDiff.continuous hv)
  convert h using 1
  funext x
  exact field_eq_lift v x

theorem sf_exists_bound {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    ∃ M, 0 ≤ M ∧ ∀ x, ‖v x‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_comp_torusRep (d := d) (ContDiff.continuous hv)
  exact ⟨M, hM0, fun x => by rw [field_eq_lift v x]; exact hM x⟩

theorem sf_memLp {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v)
    (μ : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ] (p : ENNReal) : MemLp v p μ := by
  obtain ⟨M, -, hM⟩ := (sf_exists_bound hv)
  exact MemLp.of_bound (sf_measurable hv).aestronglyMeasurable M (Eventually.of_forall hM)

theorem sf_component {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) (j : Fin d) :
    ContDiff ℝ ∞ (fun z => v (torusProj d z) j) :=
  contDiff_euclidean.1 hv j

/-- The divergence integrand on the lift. -/
noncomputable def divLift (v : UnitAddTorus (Fin d) → E d) (y : E d) : ℝ :=
  ∑ j, fderiv ℝ (fun z => v (torusProj d z) j) y (EuclideanSpace.single j 1)

theorem torusDiv_eq_divLift (v : UnitAddTorus (Fin d) → E d) (x : UnitAddTorus (Fin d)) :
    torusDiv v x = divLift v (torusRep d x) := rfl

theorem sf_continuous_divLift {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    Continuous (divLift v) := by
  unfold divLift
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((sf_component hv j).continuous_fderiv (by simp)).clm_apply continuous_const

theorem sf_measurable_div {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    Measurable (torusDiv v) :=
  measurable_comp_torusRep (sf_continuous_divLift hv)

theorem sf_exists_bound_div {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    ∃ M, 0 ≤ M ∧ ∀ x, |torusDiv v x| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_comp_torusRep (d := d) (sf_continuous_divLift hv)
  exact ⟨M, hM0, fun x => by rw [torusDiv_eq_divLift, ← Real.norm_eq_abs]; exact hM x⟩

theorem sf_integrable_div {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v)
    (μ : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ] : Integrable (torusDiv v) μ := by
  obtain ⟨M, -, hM⟩ := (sf_exists_bound_div hv)
  exact Integrable.of_bound (sf_measurable_div hv).aestronglyMeasurable M
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)

theorem sf_add {v w : UnitAddTorus (Fin d) → E d} (hv : SmoothField v)
    (hw : SmoothField w) : SmoothField (v + w) := by
  unfold SmoothField at *
  exact ContDiff.add hv hw

theorem sf_smul {v : UnitAddTorus (Fin d) → E d} (c : ℝ) (hv : SmoothField v) :
    SmoothField (c • v) := by
  unfold SmoothField at *
  exact ContDiff.const_smul c hv

theorem sf_zero : SmoothField (0 : UnitAddTorus (Fin d) → E d) := by
  unfold SmoothField
  exact contDiff_const

/-- Smooth fields as a submodule. -/
def smoothFields (d : ℕ) : Submodule ℝ (UnitAddTorus (Fin d) → E d) where
  carrier := {v | SmoothField v}
  add_mem' := fun hv hw => sf_add hv hw
  zero_mem' := sf_zero
  smul_mem' := fun c _ hv => sf_smul c hv

theorem torusDiv_add {v w : UnitAddTorus (Fin d) → E d} (hv : SmoothField v)
    (hw : SmoothField w) (x : UnitAddTorus (Fin d)) :
    torusDiv (v + w) x = torusDiv v x + torusDiv w x := by
  simp only [torusDiv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (fun z => (v + w) (torusProj d z) j) =
      (fun z => v (torusProj d z) j) + (fun z => w (torusProj d z) j) := by
    funext z; simp
  rw [h, fderiv_add ((sf_component hv j).differentiable (by simp) _)
    ((sf_component hw j).differentiable (by simp) _)]
  rfl

theorem torusDiv_smul {v : UnitAddTorus (Fin d) → E d} (c : ℝ) (hv : SmoothField v)
    (x : UnitAddTorus (Fin d)) : torusDiv (c • v) x = c * torusDiv v x := by
  simp only [torusDiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (fun z => (c • v) (torusProj d z) j) = c • (fun z => v (torusProj d z) j) := by
    funext z; simp
  rw [h, fderiv_const_smul ((sf_component hv j).differentiable (by simp) _)]
  rfl

end RieszPoincare.Providers.SmoothCase.MBPairDist
