module

public import RieszPoincare.Providers.Misc.BallPoincare.Cube

@[expose] public section

/-!
# Cube Poincaré inequality on `EuclideanSpace ℝ ι`

* `unitCube_poincare`: `∫_Q (f - ∫_Q f)² ≤ ∫_Q ‖∇f‖²` on the unit cube `Q = [0,1]^ι`,
  for every `C¹` function and every finite index type `ι` (constant `1`, independent of `ι`).
* `unitCube_variance_le`: the same statement for `ProbabilityTheory.variance` under the
  uniform probability on `Q`.
-/

set_option autoImplicit false

open MeasureTheory Function Set

namespace RieszPoincare.Providers.CubePoincare

variable {ι : Type*} [Fintype ι]

/-- The closed unit cube `[0,1]^ι` in `EuclideanSpace ℝ ι`. -/
def unitCube (ι : Type*) : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

lemma measurableSet_unitCube : MeasurableSet (unitCube ι) := by
  have : unitCube ι = ⋂ i, (fun x : EuclideanSpace ℝ ι => x i) ⁻¹' Icc (0 : ℝ) 1 := by
    ext x; simp [unitCube]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply i |>.comp (PiLp.continuous_ofLp 2 _).measurable) measurableSet_Icc

/-- Transfer of set integrals over the unit cube to the product of uniform laws on `[0,1]`. -/
lemma setIntegral_unitCube {φ : EuclideanSpace ℝ ι → ℝ} (hφ : Continuous φ) :
    ∫ x in unitCube ι, φ x =
      ∫ x, φ (WithLp.toLp 2 (cubeIncl x)) ∂(Measure.pi fun _ : ι => ν01) := by
  have h1 := (PiLp.volume_preserving_toLp ι).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding φ (unitCube ι)
  have hpre : (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) ⁻¹' unitCube ι =
      Set.univ.pi fun _ : ι => I01 := by
    ext y; simp [unitCube, Pi.le_def, forall_and]
  rw [hpre] at h1
  rw [← h1]
  have hmap : (Measure.pi fun _ : ι => ν01).map cubeIncl =
      (volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun _ : ι => I01) := by
    have := Measure.pi_map_pi (μ := fun _ : ι => ν01) (f := fun _ : ι => (Subtype.val : I01 → ℝ))
      (fun _ => measurable_subtype_coe.aemeasurable)
    rw [show (cubeIncl : (ι → I01) → ι → ℝ) = fun x i => (x i : ℝ) from rfl, this]
    simp only [ν01, map_comap_subtype_coe (measurableSet_Icc : MeasurableSet I01)]
    rw [← Measure.restrict_pi_pi, volume_pi]
  rw [← hmap, integral_map continuous_cubeIncl.measurable.aemeasurable]
  exact (hφ.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable

lemma volume_unitCube : volume (unitCube ι) = 1 := by
  have h := setIntegral_unitCube (ι := ι) (φ := fun _ => (1 : ℝ)) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h
  simp only [Measure.real, Measure.restrict_apply_univ] at h
  exact (ENNReal.toReal_eq_one_iff _).1 h

instance : IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ ι)).restrict (unitCube ι)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩

lemma gradient_apply_eq [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι) (i : ι) :
    gradient f z i = fderiv ℝ f z (EuclideanSpace.single i 1) := by
  have := EuclideanSpace.inner_single_right i (1 : ℝ) (gradient f z)
  simp only [gradient, InnerProductSpace.toDual_symm_apply] at this
  simpa [gradient] using this.symm

lemma norm_gradient_sq [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι) :
    ‖gradient f z‖ ^ 2 = ∑ i, (fderiv ℝ f z (EuclideanSpace.single i 1)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [gradient_apply_eq]

/-- **Neumann Poincaré inequality on the unit cube** `[0,1]^ι`, constant `1`
(independent of the dimension `card ι`). -/
theorem unitCube_poincare [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ 1 f) :
    ∫ x in unitCube ι, (f x - ∫ y in unitCube ι, f y) ^ 2 ≤
      ∫ x in unitCube ι, ‖gradient f x‖ ^ 2 := by
  have hfc : Continuous f := hf.continuous
  have hdf : ∀ z, HasFDerivAt f (fderiv ℝ f z) z :=
    fun z => (hf.differentiable (by norm_num) z).hasFDerivAt
  have hcf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  set L : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι)
  have hL : ∀ y, L y = WithLp.toLp 2 y := fun y => rfl
  set ft : (ι → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  set ft' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ) := fun y => (fderiv ℝ f (WithLp.toLp 2 y)).comp L
  have hft : ∀ y, HasFDerivAt ft (ft' y) y := fun y => (hdf _).comp y L.hasFDerivAt
  have hft' : Continuous ft' :=
    (hcf'.comp (PiLp.continuous_toLp 2 _)).clm_comp continuous_const
  have key := cvar_cube_le ft ft' hft hft'
  -- left-hand side
  have hLHS : ∫ x in unitCube ι, (f x - ∫ y in unitCube ι, f y) ^ 2 =
      cvar (Measure.pi fun _ : ι => ν01) (fun x => ft (cubeIncl x)) := by
    rw [setIntegral_unitCube hfc, setIntegral_unitCube (φ := fun x =>
      (f x - ∫ x : ι → I01, f (WithLp.toLp 2 (cubeIncl x)) ∂(Measure.pi fun _ : ι => ν01)) ^ 2)
      ((hfc.sub continuous_const).pow 2)]
    rfl
  -- right-hand side
  have hpt : ∀ x : ι → I01, ‖gradient f (WithLp.toLp 2 (cubeIncl x))‖ ^ 2 =
      ∑ i, (ft' (cubeIncl x) (Pi.single i 1)) ^ 2 := by
    intro x
    rw [norm_gradient_sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ft', hL, PiLp.toLp_single]
  have hgrad_c : Continuous fun z => ‖gradient f z‖ ^ 2 := by
    have : Continuous (gradient f) := by
      have : gradient f = fun z => (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f z) := rfl
      rw [this]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp hcf'
    exact this.norm.pow 2
  have hRHS : ∫ x in unitCube ι, ‖gradient f x‖ ^ 2 =
      ∑ i, ∫ x, (ft' (cubeIncl x) (Pi.single i 1)) ^ 2 ∂(Measure.pi fun _ : ι => ν01) := by
    rw [setIntegral_unitCube hgrad_c, ← integral_finsetSum]
    · exact integral_congr_ae (Filter.Eventually.of_forall hpt)
    · intro i _
      have hc : Continuous fun y => (ft' y (Pi.single i 1)) ^ 2 :=
        (hft'.clm_apply continuous_const).pow 2
      obtain ⟨C, hC⟩ := exists_bound_cube hc
      exact integrable_of_bdd (hc.comp continuous_cubeIncl).measurable hC
  rw [hLHS, hRHS]
  exact key

/-- The cube Poincaré inequality for the uniform probability on `[0,1]^ι`, in terms of
`ProbabilityTheory.variance`. -/
theorem unitCube_variance_le [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ 1 f) :
    ProbabilityTheory.variance f ((volume : Measure (EuclideanSpace ℝ ι)).restrict (unitCube ι)) ≤
      ∫ x in unitCube ι, ‖gradient f x‖ ^ 2 := by
  rw [ProbabilityTheory.variance_eq_integral hf.continuous.measurable.aemeasurable]
  exact unitCube_poincare f hf

end RieszPoincare.Providers.CubePoincare
