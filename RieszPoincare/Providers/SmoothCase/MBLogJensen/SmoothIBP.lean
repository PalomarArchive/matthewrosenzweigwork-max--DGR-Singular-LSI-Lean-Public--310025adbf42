module

public import RieszPoincare.Providers.SmoothCase.MBLogJensen.LipRep

@[expose] public section

set_option autoImplicit false

/-!
# Integration by parts on `𝕋^d` for `C¹` periodic lifts

For `U : ℝ^d → ℝ` of class `C¹` and `ℤ^d`-periodic, and a smooth field `v` on `𝕋^d`,
`∫ U(x̃) div v = -∫ DU(x̃)(v)`.  Torus analogue of `TorusIBP.integral_fderiv_rep_eq_zero`
(translation invariance + differentiation under the integral).  Infrastructure for
`eq:macrobnd#log-density-H1`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MBLogJensen

open RieszPoincareDraft RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel
open RieszPoincare.Providers.SmoothCase.MacroBnd (HasWeakGrad SmoothField)

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `ℤ^d`-periodicity of a function on `ℝ^d`. -/
def Per {β : Type*} (W : (E d) → β) : Prop := ∀ y k, torusProj d k = 0 → W (y + k) = W y

lemma Per.eq_rep {β : Type*} {W : (E d) → β} (hW : Per W) (y : E d) :
    W y = W (torusRep d (torusProj d y)) := by
  have hk : torusProj d (y - torusRep d (torusProj d y)) = 0 := by
    rw [TorusPair.torusProj_sub, torusProj_torusRep, sub_self]
  have := hW (torusRep d (torusProj d y)) _ hk
  rw [add_sub_cancel] at this
  exact this

lemma per_lift {β : Type*} (w : UnitAddTorus (Fin d) → β) : Per (fun z => w (torusProj d z)) :=
  fun y k hk => by simp only [TorusPair.torusProj_add, hk, add_zero]

lemma Per.fderiv {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] {W : (E d) → β}
    (hW : Per W) : Per (fderiv ℝ W) := fun y k hk => by
  rw [← fderiv_comp_add_right]
  congr 1
  funext z
  exact hW z k hk

lemma Per.exists_bound {β : Type*} [NormedAddCommGroup β] {W : (E d) → β} (hW : Per W)
    (hc : Continuous W) : ∃ C, ∀ y, ‖W y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (unitBox_compact d).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun y => by rw [hW.eq_rep]; exact hC _ (torusRep_mem_unitBox d _)⟩

lemma Per.integrable {W : (E d) → ℝ} (hW : Per W) (hc : Continuous W) :
    Integrable (fun t => W (torusRep d t)) (volume : Measure (UnitAddTorus (Fin d))) := by
  haveI := torus_volume_isProbability d
  obtain ⟨C, hC⟩ := hW.exists_bound hc
  exact Integrable.mono' (integrable_const C)
    (hc.measurable.comp (torusRep_measurable d)).aestronglyMeasurable
    (Eventually.of_forall fun t => hC _)

/-- **Torus fundamental theorem**: `∫_{𝕋^d} ∂_e W(x̃) dx = 0` for `C¹` periodic `W`. -/
theorem integral_fderiv_per_eq_zero {W : (E d) → ℝ} (hF : ContDiff ℝ 1 W) (hinv : Per W)
    (e : E d) : ∫ t, fderiv ℝ W (torusRep d t) e = 0 := by
  haveI := torus_volume_isProbability d
  set Φ : ℝ → ℝ := fun τ => ∫ t, W (torusRep d t + τ • e) with hΦ
  have hconst : ∀ τ, Φ τ = Φ 0 := by
    intro τ
    have hX : ∀ t, W (torusRep d t + τ • e) = W (torusRep d (t + torusProj d (τ • e))) := by
      intro t
      rw [hinv.eq_rep (torusRep d t + τ • e), TorusPair.torusProj_add, torusProj_torusRep]
    simp only [hΦ, hX, zero_smul, add_zero]
    exact integral_add_right_eq_self (fun t => W (torusRep d t)) _
  have hcd : Continuous (fderiv ℝ W) := hF.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hinv.fderiv.exists_bound hcd
  have hdiff : ∀ y, HasFDerivAt W (fderiv ℝ W y) y := fun y =>
    (hF.differentiable one_ne_zero y).hasFDerivAt
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (UnitAddTorus (Fin d)))) (x₀ := (0 : ℝ)) (s := univ) univ_mem
    (F := fun τ t => W (torusRep d t + τ • e))
    (F' := fun τ t => fderiv ℝ W (torusRep d t + τ • e) e)
    (bound := fun _ => C * ‖e‖)
    (Eventually.of_forall fun τ =>
      ((hF.continuous.comp (continuous_add_const (τ • e))).measurable.comp
        (torusRep_measurable d)).aestronglyMeasurable)
    (by simpa using hinv.integrable hF.continuous)
    (((hcd.clm_apply continuous_const).comp (continuous_add_const ((0 : ℝ) • e))).measurable.comp
        (torusRep_measurable d)).aestronglyMeasurable
    (Eventually.of_forall fun t τ _ => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))
    (integrable_const _)
    (Eventually.of_forall fun t τ _ => by
      have h1 : HasDerivAt (fun τ : ℝ => torusRep d t + τ • e) e τ := by
        simpa using ((hasDerivAt_id τ).smul_const e).const_add (torusRep d t)
      exact (hdiff _).comp_hasDerivAt τ h1)
  have h2 : HasDerivAt Φ 0 0 := by
    have : Φ = fun _ => Φ 0 := funext hconst
    rw [this]; exact hasDerivAt_const _ _
  have := key.2.unique h2
  simpa using this

/-- Smooth fields are bounded with bounded divergence, and measurable. -/
lemma smoothField_bounds {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    Measurable v ∧ Measurable (torusDiv v) ∧ (∃ C, ∀ t, ‖v t‖ ≤ C) ∧
      ∃ C, ∀ t, |torusDiv v t| ≤ C := by
  set V : (E d) → E d := fun z => v (torusProj d z) with hV
  have hVc : Continuous V := hv.continuous
  have hVper : Per V := per_lift v
  have hvr : ∀ t, v t = V (torusRep d t) := fun t => by simp [hV, torusProj_torusRep]
  have hdivc : Continuous fun z : E d =>
      ∑ j, fderiv ℝ (fun z => V z j) z (EuclideanSpace.single j 1) := by
    refine continuous_finset_sum _ fun j _ => ?_
    exact ((contDiff_euclidean.1 hv j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdivper : Per fun z : E d =>
      ∑ j, fderiv ℝ (fun z => V z j) z (EuclideanSpace.single j 1) := fun y k hk => by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [((per_lift (fun t => v t j)) : Per fun z => V z j).fderiv y k hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : v = V ∘ torusRep d := funext hvr
    rw [this]; exact hVc.measurable.comp (torusRep_measurable d)
  · exact hdivc.measurable.comp (torusRep_measurable d)
  · obtain ⟨C, hC⟩ := hVper.exists_bound hVc
    exact ⟨C, fun t => by rw [hvr]; exact hC _⟩
  · obtain ⟨C, hC⟩ := hdivper.exists_bound hdivc
    exact ⟨C, fun t => by rw [← Real.norm_eq_abs]; exact hC (torusRep d t)⟩

/-- **Torus integration by parts** for a `C¹` periodic lift `U` and a smooth field `v`. -/
theorem integral_mul_torusDiv {U : (E d) → ℝ} (hU : ContDiff ℝ 1 U) (hUper : Per U)
    {v : UnitAddTorus (Fin d) → E d} (hv : SmoothField v) :
    ∫ t, U (torusRep d t) * torusDiv v t = -∫ t, fderiv ℝ U (torusRep d t) (v t) := by
  set V : (E d) → E d := fun z => v (torusProj d z) with hV
  have hVc : ContDiff ℝ 1 V := hv.of_le (by simp)
  have hVper : Per V := per_lift v
  have hvr : ∀ t, v t = V (torusRep d t) := fun t => by simp [hV, torusProj_torusRep]
  have hVj : ∀ j, ContDiff ℝ 1 fun z => V z j := fun j => contDiff_euclidean.1 hVc j
  set W : Fin d → (E d) → ℝ := fun j z => U z * V z j with hW
  have hWc : ∀ j, ContDiff ℝ 1 (W j) := fun j => hU.mul (hVj j)
  have hWper : ∀ j, Per (W j) := fun j y k hk => by
    simp only [hW, hUper y k hk, hVper y k hk]
  have hz : ∀ j, ∫ t, fderiv ℝ (W j) (torusRep d t) (EuclideanSpace.single j 1) = 0 := fun j =>
    integral_fderiv_per_eq_zero (hWc j) (hWper j) _
  have hUd : ∀ z, DifferentiableAt ℝ U z := fun z => hU.differentiable one_ne_zero z
  have hVd : ∀ j z, DifferentiableAt ℝ (fun z => V z j) z := fun j z =>
    (hVj j).differentiable one_ne_zero z
  have hpt : ∀ z, ∑ j, fderiv ℝ (W j) z (EuclideanSpace.single j 1) =
      fderiv ℝ U z (V z) +
        U z * ∑ j, fderiv ℝ (fun z => V z j) z (EuclideanSpace.single j 1) := by
    intro z
    have h1 : ∀ j, fderiv ℝ (W j) z (EuclideanSpace.single j 1) =
        V z j * fderiv ℝ U z (EuclideanSpace.single j 1) +
          U z * fderiv ℝ (fun z => V z j) z (EuclideanSpace.single j 1) := by
      intro j
      simp only [hW]
      have hd : HasFDerivAt (fun y => U y * V y j)
          (U z • fderiv ℝ (fun z => V z j) z + V z j • fderiv ℝ U z) z :=
        (hUd z).hasFDerivAt.mul (hVd j z).hasFDerivAt
      rw [hd.fderiv]
      simp [smul_eq_mul]
      ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      ← RieszPoincare.Providers.TorusIBP.clm_apply_eq_sum (fderiv ℝ U z) (V z)]
  -- integrability
  have hUc := hU.continuous
  have hFc : Continuous fun z => fderiv ℝ U z (V z) :=
    (hU.continuous_fderiv one_ne_zero).clm_apply hVc.continuous
  have hFper : Per fun z => fderiv ℝ U z (V z) := fun y k hk => by
    simp only [hUper.fderiv y k hk, hVper y k hk]
  have hDc : Continuous fun z : E d =>
      ∑ j, fderiv ℝ (fun z => V z j) z (EuclideanSpace.single j 1) :=
    continuous_finset_sum _ fun j _ =>
      ((hVj j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDper : Per fun z : E d =>
      ∑ j, fderiv ℝ (fun z => V z j) z (EuclideanSpace.single j 1) := fun y k hk => by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [((per_lift (fun t => v t j)) : Per fun z => V z j).fderiv y k hk]
  have hI1 := hFper.integrable hFc
  have hP2 : Per fun z => U z * ∑ j, fderiv ℝ (fun z => V z j) z (EuclideanSpace.single j 1) :=
    fun y k hk => by simp only [hUper y k hk, hDper y k hk]
  have hI2 : Integrable fun t => U (torusRep d t) *
      ∑ j, fderiv ℝ (fun z => V z j) (torusRep d t) (EuclideanSpace.single j 1) :=
    hP2.integrable (hUc.mul hDc)
  have hP3 : ∀ j, Per fun z => fderiv ℝ (W j) z (EuclideanSpace.single j 1) :=
    fun j y k hk => by simp only [(hWper j).fderiv y k hk]
  have hsum0 : ∫ t, ∑ j, fderiv ℝ (W j) (torusRep d t) (EuclideanSpace.single j 1) = 0 := by
    rw [integral_finset_sum _ fun j _ => (hP3 j).integrable
        (((hWc j).continuous_fderiv one_ne_zero).clm_apply continuous_const)]
    exact Finset.sum_eq_zero fun j _ => hz j
  simp_rw [hpt] at hsum0
  rw [integral_add hI1 hI2] at hsum0
  have e1 : ∀ t, torusDiv v t =
      ∑ j, fderiv ℝ (fun z => V z j) (torusRep d t) (EuclideanSpace.single j 1) := fun t => rfl
  simp_rw [e1, hvr]
  linarith

end RieszPoincare.Providers.SmoothCase.MBLogJensen
