module

public import RieszPoincare.Providers.TorusIBP.Corollaries
public import RieszPoincare.Defs.torusRep

@[expose] public section

/-!
# Common-deformation IBP on the torus (`sec:pair#common-deformation`, `eq:first`,
`eq:general-second`, `eq:second`; source L340–L366)

For a smooth periodic spatial field `v : 𝕋^d → ℝ^d` (smoothness of its lift `v ∘ TorusLift d`)
the common deformation is the configuration field `Y_i = v(x_i)`, `D_v F = ⟪∇F, Y⟫`
(frozen `CoordinateGradient` convention), and `div_{X_N} D_v = Σ_i div v(x_i)`
(`commonField_div`, with `div v` in the same convention: derivative of the lift at the
`[0,1)^d` representative `torusRep`). The three source displays are corollaries of
`TorusIBP.torus_ibp_first` / `TorusIBP.torus_general_second` with this field.
-/

open MeasureTheory
open scoped ContDiff

namespace RieszPoincare.Providers.Misc

open RieszPoincare.Providers.TorusIBP RieszPoincare.Providers.TorusKernel

variable {d N : ℕ}

/-- The common-deformation field `(v(x_i))_{i=1}^N` on configuration space. -/
noncomputable def commonField (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Configuration d N) : EuclideanSpace ℝ (Fin N × Fin d) :=
  WithLp.toLp 2 (fun ij : Fin N × Fin d => v (X ij.1) ij.2)

/-- Divergence of a spatial field on `𝕋^d`, in the frozen convention (derivative of the lift at
the `[0,1)^d` representative). -/
noncomputable def torusDiv (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ j, fderiv ℝ (fun z => v (TorusLift d z) j) (RieszPoincareDraft.torusRep d x)
    (EuclideanSpace.single j 1)

/-- The common deformation derivative `D_v F = Σ_i v(x_i) · ∇_i F`. -/
noncomputable def commonDeriv (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : Configuration d N → ℝ) (X : Configuration d N) : ℝ :=
  inner ℝ (CoordinateGradient F X) (commonField v X)

lemma commonField_lift_apply (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : LiftSpace d N) (ij : Fin N × Fin d) :
    commonField v (ConfigurationLift d N y) ij =
      (fun z => v (TorusLift d z) ij.2) (labelProj d N ij.1 y) := rfl

lemma contDiff_commonField_lift {n : WithTop ℕ∞}
    {v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContDiff ℝ n (fun z => v (TorusLift d z))) :
    ContDiff ℝ n (fun y : LiftSpace d N => commonField v (ConfigurationLift d N y)) := by
  rw [contDiff_piLp]
  intro ij
  simp_rw [commonField_lift_apply]
  exact ((contDiff_piLp_apply (p := 2) (i := ij.2)).comp hv).comp (labelProj d N ij.1).contDiff

/-- **`sec:pair#common-deformation`**: `div_{X_N} (v(x_i))_i = Σ_i div v(x_i)`, both sides in
the frozen `CoordinateGradient` convention. -/
theorem commonField_div {v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : Differentiable ℝ (fun z => v (TorusLift d z))) (X : Configuration d N) :
    ∑ k, CoordinateGradient (fun X => commonField v X k) X k = ∑ i, torusDiv v (X i) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coordinateGradient_apply]
  have hvj : Differentiable ℝ (fun z => v (TorusLift d z) j) :=
    fun z => (contDiff_piLp_apply (p := 2) (i := j) (𝕜 := ℝ) (n := 1)).differentiable
      one_ne_zero _ |>.comp z (hv z)
  have hfun : (fun z : LiftSpace d N => commonField v (ConfigurationLift d N z) (i, j)) =
      (fun z => v (TorusLift d z) j) ∘ labelProj d N i := rfl
  rw [hfun, fderiv_comp _ (hvj _) (labelProj d N i).differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  have hy : labelProj d N i (configRep d N X) = RieszPoincareDraft.torusRep d (X i) := rfl
  have hs : labelProj d N i (EuclideanSpace.single (i, j) 1) = EuclideanSpace.single j 1 := by
    ext j'
    rw [labelProj_apply]
    by_cases hj : j' = j
    · subst hj; simp
    · simp [hj]
  rw [hy, hs]

lemma coordinateGradient_sq {h : Configuration d N → ℝ}
    (hh : Differentiable ℝ (fun y => h (ConfigurationLift d N y))) (X : Configuration d N) :
    CoordinateGradient (fun X => h X ^ 2) X = (2 * h X) • CoordinateGradient h X := by
  ext k
  rw [coordinateGradient_apply, PiLp.smul_apply, coordinateGradient_apply, smul_eq_mul]
  have hd : HasFDerivAt (fun y => h (ConfigurationLift d N y) ^ 2)
      ((2 * h (ConfigurationLift d N (configRep d N X)) ^ 1) •
        fderiv ℝ (fun y => h (ConfigurationLift d N y)) (configRep d N X)) (configRep d N X) := by
    simpa using (hh (configRep d N X)).hasFDerivAt.pow 2
  rw [hd.fderiv, lift_configRep]
  simp

lemma commonDeriv_sq {v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : Configuration d N → ℝ}
    (hh : Differentiable ℝ (fun y => h (ConfigurationLift d N y))) (X : Configuration d N) :
    commonDeriv v (fun X => h X ^ 2) X = 2 * (h X * commonDeriv v h X) := by
  unfold commonDeriv
  rw [coordinateGradient_sq hh, inner_smul_left]
  simp [mul_assoc]

/-- **`eq:first` on the torus** (common deformation `Y_i = v(x_i)`):
`E_P[h²(div_{X_N} D_v - D_v U)] = -2 E_P[h D_v h]`, with `div_{X_N} D_v = Σ_i div v(x_i)`. -/
theorem torus_common_first (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) (q : UnitAddTorus (Fin d) → ℝ)
    (hq : ContDiff ℝ 1 (fun z => q (TorusLift d z))) (hq0 : ∀ x, 0 < q x)
    (h : Configuration d N → ℝ) (hh : ContDiff ℝ 1 (fun y => h (ConfigurationLift d N y)))
    (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv : ContDiff ℝ 1 (fun z => v (TorusLift d z))) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
    let U : Configuration d N → ℝ := fun X =>
      -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X
    let divDv : Configuration d N → ℝ := fun X => ∑ i, torusDiv v (X i)
    Integrable (fun X => h X ^ 2 * (divDv X - commonDeriv v U X)) P ∧
    Integrable (fun X => h X * commonDeriv v h X) P ∧
    ∫ X, h X ^ 2 * (divDv X - commonDeriv v U X) ∂P =
      -2 * ∫ X, h X * commonDeriv v h X ∂P := by
  intro P U divDv
  have hh2 : ContDiff ℝ 1 (fun y => (fun X => h X ^ 2) (ConfigurationLift d N y)) := hh.pow 2
  have hY := contDiff_commonField_lift (N := N) hv
  obtain ⟨i1, i2, i3, heq⟩ := torus_ibp_first hd hs hsd ha hβ q hq hq0 (fun X => h X ^ 2) hh2 (commonField v) hY
  have hdiv : ∀ X : Configuration d N,
      ∑ k, CoordinateGradient (fun X => commonField v X k) X k = divDv X :=
    commonField_div (hv.differentiable one_ne_zero)
  have hsq : ∀ X, inner ℝ (CoordinateGradient (fun X => h X ^ 2) X) (commonField v X) =
      2 * (h X * commonDeriv v h X) := commonDeriv_sq (v := v) (hh.differentiable one_ne_zero)
  simp only [hdiv, hsq] at i1 i2 i3 heq
  have hint : Integrable (fun X => h X ^ 2 * (divDv X - commonDeriv v U X)) P := by
    have := i2.sub i3
    refine this.congr (Filter.Eventually.of_forall fun X => ?_)
    simp only [Pi.sub_apply, commonDeriv, U]; ring
  have hhD : Integrable (fun X => h X * commonDeriv v h X) P := by
    have := i1.const_mul (1 / 2)
    refine this.congr (Filter.Eventually.of_forall fun X => ?_)
    simp only; ring
  refine ⟨hint, hhD, ?_⟩
  rw [integral_const_mul] at heq
  have : ∫ X, h X ^ 2 * (divDv X - commonDeriv v U X) ∂P =
      ∫ X, h X ^ 2 * (divDv X - inner ℝ (CoordinateGradient U X) (commonField v X)) ∂P := rfl
  rw [this]
  linarith

/-- **`eq:general-second` on the torus** (common deformation `Y_i = v(x_i)`):
`E_P[h²(D_v div_{X_N} D_v - D_v² U)] = E_P[|D_v h|²] - E_P[|D_v h + h(div_{X_N} D_v - D_v U)|²]
 ≤ E_P[|D_v h|²]`, with `div_{X_N} D_v = Σ_i div v(x_i)`. -/
theorem torus_common_general_second (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) (q : UnitAddTorus (Fin d) → ℝ)
    (hq : ContDiff ℝ 2 (fun z => q (TorusLift d z))) (hq0 : ∀ x, 0 < q x)
    (h : Configuration d N → ℝ) (hh : ContDiff ℝ 1 (fun y => h (ConfigurationLift d N y)))
    (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv : ContDiff ℝ 2 (fun z => v (TorusLift d z))) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
    let U : Configuration d N → ℝ := fun X =>
      -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X
    let divDv : Configuration d N → ℝ := fun X => ∑ i, torusDiv v (X i)
    Integrable (fun X => h X ^ 2 *
      (commonDeriv v divDv X - commonDeriv v (commonDeriv v U) X)) P ∧
    Integrable (fun X => commonDeriv v h X ^ 2) P ∧
    Integrable (fun X => (commonDeriv v h X + h X * (divDv X - commonDeriv v U X)) ^ 2) P ∧
    ∫ X, h X ^ 2 * (commonDeriv v divDv X - commonDeriv v (commonDeriv v U) X) ∂P =
      ∫ X, commonDeriv v h X ^ 2 ∂P -
        ∫ X, (commonDeriv v h X + h X * (divDv X - commonDeriv v U X)) ^ 2 ∂P ∧
    ∫ X, h X ^ 2 * (commonDeriv v divDv X - commonDeriv v (commonDeriv v U) X) ∂P ≤
      ∫ X, commonDeriv v h X ^ 2 ∂P := by
  intro P U divDv
  have hY := contDiff_commonField_lift (N := N) hv
  have H := torus_general_second hd hs hsd ha hβ q hq hq0 h hh (commonField v) hY
  have hdiv : ∀ X : Configuration d N,
      ∑ k, CoordinateGradient (fun X => commonField v X k) X k = divDv X :=
    commonField_div (hv.differentiable two_ne_zero)
  simp only [hdiv] at H
  exact H

lemma coordinateGradient_zero (X : Configuration d N) :
    CoordinateGradient (fun _ : Configuration d N => (0 : ℝ)) X = 0 := by
  ext k
  rw [coordinateGradient_apply]
  simp

/-- **`eq:second` on the torus** (common deformation, `div v = 0`):
`E_P[-h² D_v² U] = E_P[2 h D_v h D_v U - h² (D_v U)²] ≤ E_P[|D_v h|²]`. -/
theorem torus_common_second (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) (q : UnitAddTorus (Fin d) → ℝ)
    (hq : ContDiff ℝ 2 (fun z => q (TorusLift d z))) (hq0 : ∀ x, 0 < q x)
    (h : Configuration d N → ℝ) (hh : ContDiff ℝ 1 (fun y => h (ConfigurationLift d N y)))
    (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (hv : ContDiff ℝ 2 (fun z => v (TorusLift d z))) (hdiv0 : ∀ x, torusDiv v x = 0) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
    let U : Configuration d N → ℝ := fun X =>
      -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X
    Integrable (fun X => -(h X ^ 2 * commonDeriv v (commonDeriv v U) X)) P ∧
    Integrable (fun X => 2 * h X * commonDeriv v h X * commonDeriv v U X -
      h X ^ 2 * commonDeriv v U X ^ 2) P ∧
    ∫ X, -(h X ^ 2 * commonDeriv v (commonDeriv v U) X) ∂P =
      ∫ X, (2 * h X * commonDeriv v h X * commonDeriv v U X -
        h X ^ 2 * commonDeriv v U X ^ 2) ∂P ∧
    ∫ X, -(h X ^ 2 * commonDeriv v (commonDeriv v U) X) ∂P ≤ ∫ X, commonDeriv v h X ^ 2 ∂P := by
  obtain ⟨i1, i2, i3, heq, hle⟩ :=
    torus_common_general_second (N := N) hd hs hsd ha hβ q hq hq0 h hh v hv
  dsimp only at i1 i2 i3 heq hle ⊢
  have hz' : ∀ X : Configuration d N, ∑ i, torusDiv v (X i) = 0 := fun X => by simp [hdiv0]
  have hcz : ∀ X : Configuration d N, commonDeriv v (fun _ : Configuration d N => (0 : ℝ)) X = 0 :=
    fun X => by simp [commonDeriv, coordinateGradient_zero]
  simp only [hz', hcz] at i1 i3 heq hle
  set DU := commonDeriv v
    (fun X => -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X) with hDU
  set DDU := commonDeriv v (commonDeriv v
    (fun X => -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X)) with hDDU
  have e0 : ∀ X, h X ^ 2 * (0 - DDU X) = -(h X ^ 2 * DDU X) := fun X => by ring
  have hpt : ∀ X, commonDeriv v h X ^ 2 - (commonDeriv v h X + h X * (0 - DU X)) ^ 2 =
      2 * h X * commonDeriv v h X * DU X - h X ^ 2 * DU X ^ 2 := fun X => by ring
  simp only [e0] at i1 heq hle
  have i4 : Integrable (fun X => 2 * h X * commonDeriv v h X * DU X - h X ^ 2 * DU X ^ 2)
      (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) :=
    (i2.sub i3).congr (Filter.Eventually.of_forall fun X => by
      simp only [Pi.sub_apply]; exact hpt X)
  refine ⟨i1, i4, ?_, hle⟩
  rw [heq, ← integral_sub i2 i3]
  exact integral_congr_ae (Filter.Eventually.of_forall fun X => hpt X)

end RieszPoincare.Providers.Misc
