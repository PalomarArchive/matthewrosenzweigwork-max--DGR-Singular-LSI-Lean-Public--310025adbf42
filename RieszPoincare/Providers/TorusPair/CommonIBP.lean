module

public import RieszPoincare.Providers.TorusPair.CommonDeformation

@[expose] public section

/-!
# `eq:first`, `eq:general-second`, `eq:second` for common deformations on the torus

Corollaries of the audited `torus_ibp_first` / `torus_general_second` (general fields) for the
common-deformation field `(v(x_i))_i`, in the source's `D_v` notation (manuscript L346–L367).
The Gibbs law is the frozen `CanonicalLaw` of the periodic Riesz kernel with reference `q`;
`U = -∑_i log q(x_i) + β H_N` (so `U = β H_N - ∑ b(x_i)` for `q = e^b`).
-/

open MeasureTheory
open scoped ContDiff

namespace RieszPoincare.Providers.TorusPair

open RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel RieszPoincareDraft

variable {d N : ℕ}

lemma commonField_eq (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv : Differentiable ℝ (fun z => v (torusProj d z))) :
    (fun X : Configuration d N => ∑ k, CoordinateGradient (fun X => commonField v X k) X k) =
      commonDiv v :=
  funext fun X => (commonDeformation (N := N) v hv).2 X

lemma coordinateGradient_sq {h : Configuration d N → ℝ}
    (hh : Differentiable ℝ (fun y => h (ConfigurationLift d N y))) (X : Configuration d N) :
    CoordinateGradient (fun X => h X ^ 2) X = (2 * h X) • CoordinateGradient h X := by
  ext k
  rw [coordinateGradient_apply, PiLp.smul_apply, coordinateGradient_apply, smul_eq_mul]
  have hd : HasFDerivAt (fun y => h (ConfigurationLift d N y) ^ 2)
      (h (ConfigurationLift d N (configRep d N X)) •
          fderiv ℝ (fun y => h (ConfigurationLift d N y)) (configRep d N X) +
        h (ConfigurationLift d N (configRep d N X)) •
          fderiv ℝ (fun y => h (ConfigurationLift d N y)) (configRep d N X))
      (configRep d N X) := by
    have hm := (hh (configRep d N X)).hasFDerivAt.mul (hh (configRep d N X)).hasFDerivAt
    have heq : (fun y => h (ConfigurationLift d N y) ^ 2) =
        fun y => h (ConfigurationLift d N y) * h (ConfigurationLift d N y) := funext fun y => sq _
    rw [heq]
    exact hm
  rw [hd.fderiv, lift_configRep]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma commonDeriv_sq {h : Configuration d N → ℝ}
    (hh : Differentiable ℝ (fun y => h (ConfigurationLift d N y)))
    (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) (X : Configuration d N) :
    commonDeriv v (fun X => h X ^ 2) X = 2 * (h X * commonDeriv v h X) := by
  unfold commonDeriv
  rw [coordinateGradient_sq hh, real_inner_smul_left]
  ring

/-- **eq:first** for a common deformation on the torus:
`E_P[h² (div_{X_N} D_v - D_v U)] = -2 E_P[h D_v h]`. -/
theorem common_first (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    (hβ : 0 ≤ β) (q : UnitAddTorus (Fin d) → ℝ)
    (hq : ContDiff ℝ 1 (fun z => q (TorusLift d z))) (hq0 : ∀ x, 0 < q x)
    (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv : ContDiff ℝ 1 (fun z => v (torusProj d z)))
    (h : Configuration d N → ℝ) (hh : ContDiff ℝ 1 (fun y => h (ConfigurationLift d N y))) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
    let U : Configuration d N → ℝ := fun X =>
      -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X
    ∫ X, h X ^ 2 * (commonDiv v X - commonDeriv v U X) ∂P =
      -2 * ∫ X, h X * commonDeriv v h X ∂P := by
  intro P U
  have hh1 : Differentiable ℝ (fun y => h (ConfigurationLift d N y)) :=
    hh.differentiable one_ne_zero
  have hsq : ContDiff ℝ 1 (fun y => (fun X => h X ^ 2) (ConfigurationLift d N y)) := hh.pow 2
  obtain ⟨-, -, -, hI⟩ := torus_ibp_first (N := N) hd hs hsd ha hβ q hq hq0 (fun X => h X ^ 2)
    hsq (commonField v) (contDiff_commonField_lift hv)
  rw [commonField_eq v (hv.differentiable one_ne_zero)] at hI
  have hL : ∀ X, inner ℝ (CoordinateGradient (fun X => h X ^ 2) X) (commonField v X) =
      2 * (h X * commonDeriv v h X) := fun X => commonDeriv_sq hh1 v X
  simp only [hL, integral_const_mul] at hI
  have : ∫ X, h X ^ 2 * (commonDiv v X - commonDeriv v U X) ∂P =
      ∫ X, h X ^ 2 * (commonDiv v X - inner ℝ (CoordinateGradient U X) (commonField v X)) ∂P :=
    rfl
  rw [this]
  linarith

/-- **eq:general-second** for a common deformation on the torus:
`E_P[h²(D_v div_{X_N} D_v - D_v² U)] = E_P[|D_v h|² - |D_v h + h(div_{X_N} D_v - D_v U)|²]
  ≤ E_P[|D_v h|²]`. -/
theorem common_general_second (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) (q : UnitAddTorus (Fin d) → ℝ)
    (hq : ContDiff ℝ 2 (fun z => q (TorusLift d z))) (hq0 : ∀ x, 0 < q x)
    (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv : ContDiff ℝ 2 (fun z => v (torusProj d z)))
    (h : Configuration d N → ℝ) (hh : ContDiff ℝ 1 (fun y => h (ConfigurationLift d N y))) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
    let U : Configuration d N → ℝ := fun X =>
      -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X
    ∫ X, h X ^ 2 * (commonDeriv v (commonDiv v) X - commonDeriv v (commonDeriv v U) X) ∂P =
      ∫ X, commonDeriv v h X ^ 2 ∂P -
        ∫ X, (commonDeriv v h X + h X * (commonDiv v X - commonDeriv v U X)) ^ 2 ∂P ∧
    ∫ X, h X ^ 2 * (commonDeriv v (commonDiv v) X - commonDeriv v (commonDeriv v U) X) ∂P ≤
      ∫ X, commonDeriv v h X ^ 2 ∂P := by
  intro P U
  obtain ⟨-, -, -, h1, h2⟩ := torus_general_second (N := N) hd hs hsd ha hβ q hq hq0 h hh
    (commonField v) (contDiff_commonField_lift hv)
  rw [commonField_eq v (hv.differentiable two_ne_zero)] at h1 h2
  exact ⟨h1, h2⟩

lemma coordinateGradient_zero (X : Configuration d N) :
    CoordinateGradient (fun _ : Configuration d N => (0 : ℝ)) X = 0 := by
  ext k
  rw [coordinateGradient_apply]
  simp

/-- **eq:second** for a divergence-free common deformation on the torus:
`E_P[-h² D_v² U] = E_P[2 h D_v h D_v U - h² (D_v U)²] ≤ E_P[|D_v h|²]`. -/
theorem common_second (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) (q : UnitAddTorus (Fin d) → ℝ)
    (hq : ContDiff ℝ 2 (fun z => q (TorusLift d z))) (hq0 : ∀ x, 0 < q x)
    (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv : ContDiff ℝ 2 (fun z => v (torusProj d z))) (hdiv : ∀ x, torusDiv v x = 0)
    (h : Configuration d N → ℝ) (hh : ContDiff ℝ 1 (fun y => h (ConfigurationLift d N y))) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
    let U : Configuration d N → ℝ := fun X =>
      -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X
    ∫ X, -(h X ^ 2 * commonDeriv v (commonDeriv v U) X) ∂P =
      ∫ X, (2 * h X * commonDeriv v h X * commonDeriv v U X -
        h X ^ 2 * commonDeriv v U X ^ 2) ∂P ∧
    ∫ X, -(h X ^ 2 * commonDeriv v (commonDeriv v U) X) ∂P ≤ ∫ X, commonDeriv v h X ^ 2 ∂P := by
  intro P U
  have hU : commonDeriv v U = fun X => inner ℝ (CoordinateGradient U X) (commonField v X) := rfl
  obtain ⟨-, i2, i3, h1, h2⟩ := torus_general_second (N := N) hd hs hsd ha hβ q hq hq0 h hh
    (commonField v) (contDiff_commonField_lift hv)
  rw [commonField_eq v (hv.differentiable two_ne_zero)] at h1 h2 i3
  have h0 : commonDiv (N := N) v = fun _ => 0 := funext fun X => by
    simp [commonDiv, hdiv]
  rw [h0] at h1 h2 i3
  simp only [coordinateGradient_zero, inner_zero_left, zero_sub] at h1 h2 i3
  have e1 : ∀ X, -(h X ^ 2 * commonDeriv v (commonDeriv v U) X) =
      h X ^ 2 * -inner ℝ (CoordinateGradient (fun X => inner ℝ (CoordinateGradient U X)
        (commonField v X)) X) (commonField v X) := fun X => by
    rw [hU]; simp only [commonDeriv]; ring
  simp only [e1]
  refine ⟨?_, h2⟩
  rw [h1, ← integral_sub i2 i3]
  congr 1
  funext X
  simp only [commonDeriv]
  ring

end RieszPoincare.Providers.TorusPair
