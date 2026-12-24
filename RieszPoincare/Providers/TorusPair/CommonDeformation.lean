module

public import RieszPoincare.Providers.TorusIBP.Corollaries
public import RieszPoincare.Providers.TorusKernel.TorusTools

@[expose] public section

/-!
# Common deformations on the torus (`sec:pair#common-deformation`, `eq:first`,
`eq:general-second`, `eq:second`; manuscript L340–L367)

For a spatial field `v : 𝕋^d → ℝ^d` the common deformation is the configuration field
`(v(x_i))_{i}`; `D_v h = ⟨∇_{X_N} h, (v(x_i))_i⟩ = ∑_i v(x_i)·∇_i h` and
`div_{X_N} D_v = ∑_i div v(x_i)`.  The torus forms of `eq:first`, `eq:general-second`
and `eq:second` are derived as corollaries of the audited `torus_ibp_first` and
`torus_general_second` (canonical law of the periodic Riesz kernel; the collision
cutoff `sec:pair#collision-cutoff` is discharged inside those providers).
-/

open MeasureTheory
open scoped ContDiff

namespace RieszPoincare.Providers.TorusPair

open RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel RieszPoincareDraft

variable {d N : ℕ}

/-- The configuration field `(v(x_i))_{i=1}^N` of a spatial field `v`. -/
noncomputable def commonField (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Configuration d N) : EuclideanSpace ℝ (Fin N × Fin d) :=
  WithLp.toLp 2 (fun ij => v (X ij.1) ij.2)

/-- The common deformation derivative `D_v h = ⟨∇_{X_N} h, (v(x_i))_i⟩`. -/
noncomputable def commonDeriv (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : Configuration d N → ℝ) (X : Configuration d N) : ℝ :=
  inner ℝ (CoordinateGradient h X) (commonField v X)

/-- Divergence of a spatial field on the torus (computed on the periodic lift). -/
noncomputable def torusDiv (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ j, fderiv ℝ (fun z => v (torusProj d z) j) (torusRep d x) (EuclideanSpace.single j 1)

/-- `div_{X_N} D_v = ∑_i div v(x_i)`. -/
noncomputable def commonDiv (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Configuration d N) : ℝ :=
  ∑ i, torusDiv v (X i)

lemma commonField_lift_apply (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (ij : Fin N × Fin d) :
    (fun y : LiftSpace d N => commonField v (ConfigurationLift d N y) ij) =
      (fun z => v (torusProj d z) ij.2) ∘ labelProj d N ij.1 := rfl

lemma contDiff_commonField_lift {n : WithTop ℕ∞}
    {v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContDiff ℝ n (fun z => v (torusProj d z))) :
    ContDiff ℝ n (fun y : LiftSpace d N => commonField v (ConfigurationLift d N y)) := by
  refine contDiff_euclidean.2 fun ij => ?_
  rw [commonField_lift_apply]
  exact (contDiff_euclidean.1 hv ij.2).comp (labelProj d N ij.1).contDiff

lemma labelProj_single (i i' : Fin N) (j : Fin d) :
    labelProj d N i (EuclideanSpace.single (i', j) 1) =
      if i' = i then EuclideanSpace.single j 1 else 0 := by
  ext j'
  rw [labelProj_apply]
  by_cases hi : i' = i
  · subst hi; simp [EuclideanSpace.single_apply, Prod.ext_iff]
  · simp [hi, EuclideanSpace.single_apply, Prod.ext_iff, Ne.symm hi]

lemma labelProj_configRep (X : Configuration d N) (i : Fin N) :
    labelProj d N i (configRep d N X) = torusRep d (X i) := rfl

/-- **sec:pair#common-deformation**: `D_v h = ∑_i v(x_i)·∇_i h` and
`div_{X_N} D_v = ∑_i div v(x_i)` (the configuration divergence of the field `(v(x_i))_i`). -/
theorem commonDeformation (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv : Differentiable ℝ (fun z => v (torusProj d z))) :
    (∀ (h : Configuration d N → ℝ) (X : Configuration d N),
      commonDeriv v h X = ∑ i, ∑ j, v (X i) j * CoordinateGradient h X (i, j)) ∧
    (∀ X : Configuration d N,
      ∑ k, CoordinateGradient (fun X => commonField v X k) X k = commonDiv v X) := by
  refine ⟨fun h X => ?_, fun X => ?_⟩
  · simp only [commonDeriv, commonField, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fintype.sum_prod_type]
  · rw [Fintype.sum_prod_type]
    unfold commonDiv torusDiv
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [coordinateGradient_apply, commonField_lift_apply,
      fderiv_comp _ ((differentiable_euclidean.1 hv j) _) (labelProj d N i).differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, labelProj_configRep,
      labelProj_single]
    simp

end RieszPoincare.Providers.TorusPair
