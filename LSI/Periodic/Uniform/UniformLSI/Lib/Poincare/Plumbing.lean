module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.CoverProj

/-!
# Plumbing: `Config d N ≃ᵐ UnitAddTorus (Fin N × Fin d)`, measure preserving

Reusable lemmas (namespace `UniformLSI.Lib.Poincare`): the product measure `torusMeasure ι` on
`ι → UnitAddCircle`, the measure-preserving equivalence `configEquiv`, and the compatibility
`configEquiv (coverProj y) = fun c => (y c : UnitAddCircle)`.
-/

@[expose] public section

open MeasureTheory

namespace UniformLSI.Lib.Poincare

open UniformLSI

/-- Haar probability measure on `ι → 𝕋` (product of the circle Haar measures); this is the
measure with respect to which `UnitAddTorus.mFourierCoeff` integrates. -/
noncomputable abbrev torusMeasure (ι : Type*) [Fintype ι] : Measure (ι → UnitAddCircle) :=
  Measure.pi fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle)

theorem volume_unitAddCircle : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]; simp

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (torusMeasure ι) := by
  unfold torusMeasure; infer_instance

instance (ι : Type*) [Fintype ι] : (torusMeasure ι).IsAddHaarMeasure := by
  unfold torusMeasure
  have : (AddCircle.haarAddCircle : Measure UnitAddCircle).IsAddHaarMeasure := inferInstance
  infer_instance

/-- The measure-preserving equivalence `Config d N ≃ᵐ ((Fin N × Fin d) → 𝕋)`. -/
def configEquiv (d N : ℕ) : Config d N ≃ᵐ (Fin N × Fin d → UnitAddCircle) :=
  (MeasurableEquiv.curry (Fin N) (Fin d) UnitAddCircle).symm

theorem measurePreserving_configEquiv (d N : ℕ) :
    MeasurePreserving (configEquiv d N) (configHaar d N) (torusMeasure (Fin N × Fin d)) := by
  have h : MeasurePreserving (MeasurableEquiv.curry (Fin N) (Fin d) UnitAddCircle)
      (torusMeasure (Fin N × Fin d)) (configHaar d N) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
    have h := Measure.infinitePi_map_curry
      (fun (_ : Fin N) (_ : Fin d) => (AddCircle.haarAddCircle : Measure UnitAddCircle))
    simp only [Measure.infinitePi_eq_pi] at h
    rw [h]
    rfl
  exact h.symm _

theorem configEquiv_apply (d N : ℕ) (X : Config d N) (c : Fin N × Fin d) :
    configEquiv d N X c = X c.1 c.2 := rfl

theorem configEquiv_coverProj {d N : ℕ} (y : Cover d N) :
    configEquiv d N (coverProj y) = fun c => ((y c : ℝ) : UnitAddCircle) := rfl

theorem integral_configEquiv {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : (Fin N × Fin d → UnitAddCircle) → E) :
    ∫ X, H (configEquiv d N X) ∂configHaar d N = ∫ x, H x ∂torusMeasure (Fin N × Fin d) :=
  (measurePreserving_configEquiv d N).integral_comp' H

end UniformLSI.Lib.Poincare
