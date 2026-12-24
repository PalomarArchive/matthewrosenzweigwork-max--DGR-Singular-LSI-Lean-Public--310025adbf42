module

public import RieszPoincare.Providers.TorusIBP.SecondOrder

@[expose] public section

/-!
# Corollaries: collisions are `P`-null, `SmoothCore` form, per-coordinate torus IBP
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace RieszPoincare.Providers.TorusIBP

variable {d N : ℕ}

/-- Collisions are null for the canonical law (any kernel, any `q`, `β`; `d ≥ 1`). -/
theorem canonicalLaw_collisionSet (hd : 1 ≤ d) (g q : UnitAddTorus (Fin d) → ℝ) (β : ℝ) :
    CanonicalLaw (N := N) g q β (CollisionSet d N) = 0 := by
  rw [canonicalLaw_eq_withDensity hd]
  exact withDensity_absolutelyContinuous _ _ (volume_collisionSet hd)

lemma contDiff_one_of_smoothCore {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) :
    ContDiff ℝ 1 (fun y => f (ConfigurationLift d N y)) :=
  (show ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) from hf).of_le
    (by exact_mod_cast le_top)

/-- **eq:first on the torus**, `SmoothCore` test functions. -/
theorem torus_ibp_first_smoothCore (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) (q : UnitAddTorus (Fin d) → ℝ) (hq : TorusSmooth q)
    (hq0 : ∀ x, 0 < q x) (f : Configuration d N → ℝ) (hf : f ∈ SmoothCore d N)
    (Y : Configuration d N → EuclideanSpace ℝ (Fin N × Fin d))
    (hY : ContDiff ℝ 1 (fun y => Y (ConfigurationLift d N y))) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
    let U : Configuration d N → ℝ := fun X =>
      -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X
    let divY : Configuration d N → ℝ := fun X => ∑ k, CoordinateGradient (fun X => Y X k) X k
    Integrable (fun X => inner ℝ (CoordinateGradient f X) (Y X)) P ∧
    Integrable (fun X => f X * divY X) P ∧
    Integrable (fun X => f X * inner ℝ (CoordinateGradient U X) (Y X)) P ∧
    ∫ X, inner ℝ (CoordinateGradient f X) (Y X) ∂P =
      -∫ X, f X * (divY X - inner ℝ (CoordinateGradient U X) (Y X)) ∂P :=
  torus_ibp_first hd hs hsd ha hβ q
    ((show ContDiff ℝ ∞ (fun z => q (TorusLift d z)) from hq).of_le
      (by exact_mod_cast le_top)) hq0 f
    (contDiff_one_of_smoothCore hf) Y hY

/-- Per-coordinate integration by parts on the torus configuration space (Haar measure),
in the frozen `CoordinateGradient` convention. -/
theorem torus_ibp_coord {F G : Configuration d N → ℝ}
    (hF : ContDiff ℝ 1 (fun y => F (ConfigurationLift d N y)))
    (hG : ContDiff ℝ 1 (fun y => G (ConfigurationLift d N y))) (k : Fin N × Fin d) :
    ∫ X, CoordinateGradient F X k * G X ∂(volume : Measure (Configuration d N)) =
      -∫ X, F X * CoordinateGradient G X k ∂(volume : Measure (Configuration d N)) := by
  set Ft := fun y => F (ConfigurationLift d N y)
  set Gt := fun y => G (ConfigurationLift d N y)
  set e : LiftSpace d N := EuclideanSpace.single k 1
  have h0 := integral_fderiv_rep_eq_zero (F := fun y => Ft y * Gt y) (hF.mul hG)
    (liftInv_comp_lift (fun X => F X * G X)) e
  have hder : ∀ y, fderiv ℝ (fun y => Ft y * Gt y) y e =
      fderiv ℝ Ft y e * Gt y + Ft y * fderiv ℝ Gt y e := fun y => by
    have hm : HasFDerivAt (fun y => Ft y * Gt y) _ y :=
      (hF.differentiable one_ne_zero y).hasFDerivAt.mul
        (hG.differentiable one_ne_zero y).hasFDerivAt
    rw [hm.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  simp only [hder] at h0
  have i1 : Integrable (fun X => fderiv ℝ Ft (configRep d N X) e * Gt (configRep d N X))
      (volume : Measure (Configuration d N)) :=
    integrable_comp_rep (F := fun y => fderiv ℝ Ft y e * Gt y)
      (((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hG.continuous)
  have i2 : Integrable (fun X => Ft (configRep d N X) * fderiv ℝ Gt (configRep d N X) e)
      (volume : Measure (Configuration d N)) :=
    integrable_comp_rep (F := fun y => Ft y * fderiv ℝ Gt y e)
      (hF.continuous.mul ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  rw [integral_add i1 i2] at h0
  have eF : ∀ X, F X = Ft (configRep d N X) := fun X => by simp [Ft]
  have eG : ∀ X, G X = Gt (configRep d N X) := fun X => by simp [Gt]
  have hL : ∀ X, CoordinateGradient F X k * G X =
      fderiv ℝ Ft (configRep d N X) e * Gt (configRep d N X) := fun X => by
    rw [coordinateGradient_apply, eG X]
  have hR : ∀ X, F X * CoordinateGradient G X k =
      Ft (configRep d N X) * fderiv ℝ Gt (configRep d N X) e := fun X => by
    rw [coordinateGradient_apply, eF X]
  simp only [hL, hR]
  linarith

end RieszPoincare.Providers.TorusIBP
