module

public import RieszPoincare.Providers.SmoothCase.Defs
public import RieszPoincare.Providers.PeriodicBulk.Assembly2.OneTag

@[expose] public section

set_option autoImplicit false

/-!
# Label permutations (used by `eq:bad#square-symmetrization`, source L314–L330)

* `measurePreserving_relabel`: the labeled Gibbs law `eq:law` is invariant under
  `X ↦ X ∘ σ` (for an even kernel), L319 "permutation invariance".
* `relabel_mem_smoothCore`, `norm_coordinateGradient_relabel`: `v ∘ σ` is a smooth test and
  `|∇(v ∘ σ)|(X) = |∇v|(X ∘ σ)`.
-/

open MeasureTheory Filter Topology
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase

variable {d N : ℕ}

/-- `X ↦ X ∘ σ` as a measurable equivalence. -/
noncomputable def relabelEquiv (σ : Equiv.Perm (Fin N)) :
    Configuration d N ≃ᵐ Configuration d N :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin N => UnitAddTorus (Fin d)) σ.symm

theorem relabelEquiv_apply (σ : Equiv.Perm (Fin N)) (X : Configuration d N) :
    relabelEquiv σ X = X ∘ σ := by
  funext i
  have := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin N => UnitAddTorus (Fin d)) σ.symm X (σ i)
  simpa [relabelEquiv] using this

theorem measurePreserving_relabel_volume (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun X : Configuration d N => X ∘ σ) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin N => UnitAddTorus (Fin d)) σ.symm
  have e : (fun X : Configuration d N => X ∘ σ) = relabelEquiv σ :=
    funext fun X => (relabelEquiv_apply σ X).symm
  rw [e]
  exact h

theorem gibbsWeight_relabel (g q : UnitAddTorus (Fin d) → ℝ) (hg : ∀ x, g (-x) = g x)
    (β : ℝ) (σ : Equiv.Perm (Fin N)) (X : Configuration d N) :
    GibbsWeight g q β (X ∘ σ) = GibbsWeight g q β X := by
  unfold GibbsWeight ProductDensity
  rw [PeriodicBulk.Assembly2.PairEnergy_eq_pairEnergy g hg,
    PeriodicBulk.Assembly2.PairEnergy_eq_pairEnergy g hg, PeriodicBulk.pairEnergy_perm]
  congr 1
  exact Equiv.prod_comp σ (fun i => q (X i))

/-- **Permutation invariance of the labeled law** (L319). -/
theorem measurePreserving_relabel (g q : UnitAddTorus (Fin d) → ℝ) (hg : ∀ x, g (-x) = g x)
    (β : ℝ) (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun X : Configuration d N => X ∘ σ) (CanonicalLaw g q β)
      (CanonicalLaw g q β) := by
  have hmp := measurePreserving_relabel_volume (d := d) σ
  refine ⟨hmp.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hmp.measurable hA, CanonicalLaw, NormalizedTilt,
    withDensity_apply _ hA, withDensity_apply _ (hmp.measurable hA)]
  have e : (relabelEquiv (d := d) σ : Configuration d N → Configuration d N) =
      fun X => X ∘ σ := funext fun X => relabelEquiv_apply σ X
  have hmp' : MeasurePreserving (relabelEquiv (d := d) σ) volume volume := by
    rw [e]; exact hmp
  have h := hmp'.setLIntegral_comp_preimage_emb (relabelEquiv σ).measurableEmbedding
    (fun X => ENNReal.ofReal (GibbsWeight g q β X /
      ∫ Y, GibbsWeight g q β Y ∂(volume : Measure (Configuration d N)))) A
  rw [e] at h
  simp only [gibbsWeight_relabel g q hg] at h
  exact h

theorem integral_relabel (g q : UnitAddTorus (Fin d) → ℝ) (hg : ∀ x, g (-x) = g x)
    (β : ℝ) (σ : Equiv.Perm (Fin N)) (h : Configuration d N → ℝ) :
    ∫ X, h (X ∘ σ) ∂(CanonicalLaw g q β) = ∫ X, h X ∂(CanonicalLaw g q β) := by
  have hmp := measurePreserving_relabel g q hg β σ
  have e : (fun X : Configuration d N => X ∘ σ) = relabelEquiv σ :=
    funext fun X => (relabelEquiv_apply σ X).symm
  rw [e] at hmp
  have := hmp.integral_comp (relabelEquiv σ).measurableEmbedding h
  simpa [relabelEquiv_apply] using this

/-! ### Permutations of the lifted coordinates -/

/-- `(P_σ y)(i, j) = y(σ i, j)`. -/
noncomputable def permLin (σ : Equiv.Perm (Fin N)) :
    EuclideanSpace ℝ (Fin N × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin N × Fin d) where
  toFun y := WithLp.toLp 2 (fun ij => y (σ ij.1, ij.2))
  map_add' y z := by ext ij; simp
  map_smul' c y := by ext ij; simp

noncomputable def permCLM (σ : Equiv.Perm (Fin N)) :
    EuclideanSpace ℝ (Fin N × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin d) :=
  LinearMap.toContinuousLinearMap (permLin σ)

theorem permCLM_apply (σ : Equiv.Perm (Fin N)) (y : EuclideanSpace ℝ (Fin N × Fin d))
    (ij : Fin N × Fin d) : permCLM σ y ij = y (σ ij.1, ij.2) := rfl

theorem lift_permCLM (σ : Equiv.Perm (Fin N)) (y : EuclideanSpace ℝ (Fin N × Fin d)) :
    ConfigurationLift d N (permCLM σ y) = ConfigurationLift d N y ∘ σ := rfl

theorem permCLM_single (σ : Equiv.Perm (Fin N)) (ij : Fin N × Fin d) :
    permCLM σ (EuclideanSpace.single ij (1 : ℝ)) =
      EuclideanSpace.single (σ.symm ij.1, ij.2) (1 : ℝ) := by
  ext kl
  rw [permCLM_apply]
  obtain ⟨k, l⟩ := kl
  obtain ⟨i, j⟩ := ij
  simp only [PiLp.single_apply, Prod.mk.injEq, Equiv.eq_symm_apply]

theorem relabel_mem_smoothCore {v : Configuration d N → ℝ} (hv : v ∈ SmoothCore d N)
    (σ : Equiv.Perm (Fin N)) : (fun X => v (X ∘ σ)) ∈ SmoothCore d N := by
  have hV : ContDiff ℝ ∞ (fun y => v (ConfigurationLift d N y)) := hv
  show ContDiff ℝ ∞ (fun y => v (ConfigurationLift d N y ∘ σ))
  have := hV.comp (permCLM σ).contDiff
  simpa [Function.comp_def, lift_permCLM] using this

/-- `‖∇f‖²` as the sum of the squared lifted partial derivatives. -/
theorem norm_coordinateGradient_sq (f : Configuration d N → ℝ) (X : Configuration d N) :
    ‖CoordinateGradient f X‖ ^ 2 = ∑ ij : Fin N × Fin d,
      (fderiv ℝ (fun z => f (ConfigurationLift d N z))
        (WithLp.toLp 2 (fun ij => (AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2) : ℝ)))
        (EuclideanSpace.single ij 1)) ^ 2 := by
  rw [CoordinateGradient, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- `|∇(v ∘ σ)|²(X) = |∇v|²(X ∘ σ)`. -/
theorem norm_coordinateGradient_relabel {v : Configuration d N → ℝ} (hv : v ∈ SmoothCore d N)
    (σ : Equiv.Perm (Fin N)) (X : Configuration d N) :
    ‖CoordinateGradient (fun Y => v (Y ∘ σ)) X‖ ^ 2 = ‖CoordinateGradient v (X ∘ σ)‖ ^ 2 := by
  have hV : ContDiff ℝ ∞ (fun y => v (ConfigurationLift d N y)) := hv
  set V := fun y => v (ConfigurationLift d N y)
  set y : EuclideanSpace ℝ (Fin N × Fin d) :=
    WithLp.toLp 2 (fun ij => (AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2) : ℝ))
  have hy : permCLM σ y =
      WithLp.toLp 2 (fun ij => (AddCircle.equivIco (1 : ℝ) 0 ((X ∘ σ) ij.1 ij.2) : ℝ)) := rfl
  have hcomp : (fun z => v (ConfigurationLift d N z ∘ σ)) = V ∘ permCLM σ := by
    funext z; rfl
  have hder : ∀ e, fderiv ℝ (fun z => v (ConfigurationLift d N z ∘ σ)) y e =
      fderiv ℝ V (permCLM σ y) (permCLM σ e) := by
    intro e
    rw [hcomp, fderiv_comp y ((hV.differentiable (by simp)) _) (permCLM σ).differentiableAt,
      (permCLM σ).fderiv]
    rfl
  rw [norm_coordinateGradient_sq, norm_coordinateGradient_sq]
  have h2 : ∀ ij : Fin N × Fin d,
      (fderiv ℝ (fun z => v (ConfigurationLift d N z ∘ σ)) y (EuclideanSpace.single ij 1)) ^ 2 =
        (fderiv ℝ V (permCLM σ y) (EuclideanSpace.single (σ.symm ij.1, ij.2) 1)) ^ 2 :=
    fun ij => by rw [hder, permCLM_single]
  refine (Finset.sum_congr rfl fun ij _ => h2 ij).trans ?_
  rw [hy]
  exact Equiv.sum_comp (Equiv.prodCongr σ.symm (Equiv.refl (Fin d)))
    (fun ij => (fderiv ℝ V _ (EuclideanSpace.single ij 1)) ^ 2)

end RieszPoincare.Providers.SmoothCase
