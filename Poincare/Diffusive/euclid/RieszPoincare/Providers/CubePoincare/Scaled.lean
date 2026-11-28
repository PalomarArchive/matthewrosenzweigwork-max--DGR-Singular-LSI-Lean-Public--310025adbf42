import RieszPoincare.Providers.CubePoincare.Euclidean
import Tablet.ParticlePosition

/-!
# Scaled cubes and the multi-particle cube Poincaré inequality

* `cube_poincare`: on the cube `a + [0,r]^ι`,
  `∫_Q (f - ⨍_Q f)² ≤ r² ∫_Q ‖∇f‖²`.
* `particle_cube_variance_le`: for a function of `N` particle positions in `ℝ^d`, each confined
  to the unit cube, the variance under the product of uniform laws is at most
  `∑ᵢ E ‖∇ᵢ f‖²` (constant `1`, independent of `N` and `d`).
-/

set_option autoImplicit false

open MeasureTheory Function Set Module

namespace RieszPoincare.Providers.CubePoincare

variable {ι : Type*} [Fintype ι]

/-- Affine change of variables `x = a + r • z` for the Lebesgue integral. -/
lemma integral_affine (ψ : EuclideanSpace ℝ ι → ℝ) (a : EuclideanSpace ℝ ι) {r : ℝ}
    (hr : r ≠ 0) :
    ∫ x, ψ x = |r ^ Fintype.card ι| * ∫ z, ψ (a + r • z) := by
  have h1 := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (fun w => ψ (a + w)) r
  rw [integral_add_left_eq_self] at h1
  rw [h1, finrank_euclideanSpace, smul_eq_mul, ← mul_assoc, abs_inv,
    mul_inv_cancel₀ (abs_ne_zero.2 (pow_ne_zero _ hr)), one_mul]

/-- The closed cube `a + [0,r]^ι`. -/
def cube (a : EuclideanSpace ℝ ι) (r : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, x i ∈ Icc (a i) (a i + r)}

lemma measurableSet_cube (a : EuclideanSpace ℝ ι) (r : ℝ) : MeasurableSet (cube a r) := by
  have : cube a r = ⋂ i, (fun x : EuclideanSpace ℝ ι => x i) ⁻¹' Icc (a i) (a i + r) := by
    ext x; simp [cube]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply i |>.comp (PiLp.continuous_ofLp 2 _).measurable) measurableSet_Icc

omit [Fintype ι] in
lemma mem_cube_iff (a z : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    a + r • z ∈ cube a r ↔ z ∈ unitCube ι := by
  simp only [cube, unitCube, mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- Change of variables from the cube `a + [0,r]^ι` to the unit cube. -/
lemma setIntegral_cube (φ : EuclideanSpace ℝ ι → ℝ) (a : EuclideanSpace ℝ ι) {r : ℝ}
    (hr : 0 < r) :
    ∫ x in cube a r, φ x = r ^ Fintype.card ι * ∫ z in unitCube ι, φ (a + r • z) := by
  rw [← integral_indicator (measurableSet_cube a r), integral_affine _ a hr.ne',
    ← integral_indicator measurableSet_unitCube, abs_of_pos (pow_pos hr _)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ unitCube ι
  · simp [indicator_of_mem hz, indicator_of_mem ((mem_cube_iff a z hr).2 hz)]
  · simp [indicator_of_notMem hz, indicator_of_notMem (mt (mem_cube_iff a z hr).1 hz)]

lemma measureReal_cube (a : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r) :
    volume.real (cube a r) = r ^ Fintype.card ι := by
  have h := setIntegral_cube (fun _ => (1 : ℝ)) a hr
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h, Measure.real, volume_unitCube]
  simp

lemma norm_gradient_eq (f : EuclideanSpace ℝ ι → ℝ) (z : EuclideanSpace ℝ ι) :
    ‖gradient f z‖ = ‖fderiv ℝ f z‖ := by
  simp [gradient]

/-- **Neumann Poincaré inequality on a cube of side `r`**:
`∫_Q (f - ⨍_Q f)² ≤ r² ∫_Q ‖∇f‖²` for `Q = a + [0,r]^ι`. -/
theorem cube_poincare [DecidableEq ι] (a : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ 1 f) :
    ∫ x in cube a r, (f x - ⨍ y in cube a r, f y) ^ 2 ≤
      r ^ 2 * ∫ x in cube a r, ‖gradient f x‖ ^ 2 := by
  set n := Fintype.card ι
  set g : EuclideanSpace ℝ ι → ℝ := fun z => f (a + r • z) with hg
  have hA : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ ι => a + r • z) :=
    contDiff_const.add (contDiff_id.const_smul r)
  have hgc : ContDiff ℝ 1 g := hf.comp hA
  have hdf : ∀ z, HasFDerivAt f (fderiv ℝ f z) z :=
    fun z => (hf.differentiable (by norm_num) z).hasFDerivAt
  have hgd : ∀ z, fderiv ℝ g z = r • fderiv ℝ f (a + r • z) := by
    intro z
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ ι => a + r • z)
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) z :=
      ((hasFDerivAt_id z).const_smul r).const_add a
    have h2 : HasFDerivAt g _ z := (hdf (a + r • z)).comp z h1
    rw [h2.fderiv]
    ext v
    simp [smul_eq_mul]
  have hgrad : ∀ z, ‖gradient g z‖ ^ 2 = r ^ 2 * ‖gradient f (a + r • z)‖ ^ 2 := by
    intro z
    rw [norm_gradient_eq, norm_gradient_eq, hgd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hpow : 0 < r ^ n := pow_pos hr n
  have hmean : ⨍ y in cube a r, f y = ∫ z in unitCube ι, g z := by
    rw [setAverage_eq, measureReal_cube a hr, setIntegral_cube f a hr, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hpow.ne', one_mul]
  have key := unitCube_poincare g hgc
  rw [hmean, setIntegral_cube _ a hr, setIntegral_cube _ a hr]
  simp only [hgrad, integral_const_mul] at key
  calc r ^ n * ∫ z in unitCube ι, (f (a + r • z) - ∫ z in unitCube ι, g z) ^ 2
      = r ^ n * ∫ z in unitCube ι, (g z - ∫ z in unitCube ι, g z) ^ 2 := rfl
    _ ≤ r ^ n * (r ^ 2 * ∫ z in unitCube ι, ‖gradient f (a + r • z)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left key hpow.le
    _ = r ^ 2 * (r ^ n * ∫ z in unitCube ι, ‖gradient f (a + r • z)‖ ^ 2) := by ring

/-! ### Multi-particle form (`lem:dilute`, L1339–L1344) -/

lemma unitCube_particle_iff (d N : ℕ) (X : ParticleConfig d N) :
    X ∈ unitCube (Fin N × Fin d) ↔ ∀ i, ParticlePosition X i ∈ unitCube (Fin d) := by
  simp only [unitCube, mem_ofPred_eq, ParticlePosition, Prod.forall]

lemma norm_sq_eq_sum_particle (d N : ℕ) (v : ParticleConfig d N) :
    ‖v‖ ^ 2 = ∑ i, ‖ParticlePosition v i‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, ParticlePosition]
  exact Fintype.sum_prod_type _

/-- **Product cube Poincaré inequality.** For a `C¹` function of `N` particle positions in
`ℝ^d`, with every particle confined to the unit cube `[0,1]^d` under independent uniform
laws, `Var f ≤ ∑ᵢ E ‖∇ᵢ f‖²`, where `∇ᵢ f = ParticlePosition (∇f) i` is the gradient in the
`i`-th particle. The constant `1` depends neither on `N` nor on `d`. -/
theorem particle_cube_variance_le (d N : ℕ) (f : ParticleConfig d N → ℝ)
    (hf : ContDiff ℝ 1 f) :
    ProbabilityTheory.variance f
        ((volume : Measure (ParticleConfig d N)).restrict (unitCube (Fin N × Fin d))) ≤
      ∫ X in unitCube (Fin N × Fin d), ∑ i, ‖ParticlePosition (gradient f X) i‖ ^ 2 := by
  have := unitCube_variance_le f hf
  simpa only [norm_sq_eq_sum_particle] using this

end RieszPoincare.Providers.CubePoincare
