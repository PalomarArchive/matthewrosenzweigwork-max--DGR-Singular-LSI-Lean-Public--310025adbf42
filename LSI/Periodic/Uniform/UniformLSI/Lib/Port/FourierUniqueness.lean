module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar

/-!
# L¹ Fourier uniqueness on the torus `(𝕋^d, torusHaar d)`

Public Lib lemmas (stable names, imported by the kernel library):
`integral_mFourier`, `norm_mFourier_apply`, `mFourierCoeff_eq_integral_torusHaar`,
`integrable_mFourier_mul`, `ae_eq_zero_of_mFourierCoeff_eq_zero`
(all in namespace `UniformLSI.Lib.Port`).
-/

@[expose] public section

open MeasureTheory Complex
open scoped BoundedContinuousFunction

namespace UniformLSI.Lib.Port

open UniformLSI

variable {d : ℕ}

instance instIsProbabilityMeasureTorusHaar {d : ℕ} : IsProbabilityMeasure (torusHaar d) := by
  unfold torusHaar; infer_instance

theorem integral_fourier_haar (n : ℤ) :
    ∫ x, fourier n x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) =
      if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; simp
  · exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index hn one_pos)

theorem integral_mFourier {d : ℕ} (n : Fin d → ℤ) :
    ∫ x, UnitAddTorus.mFourier n x ∂torusHaar d = if n = 0 then 1 else 0 := by
  have h : ∀ x : UniformLSI.Torus d, UnitAddTorus.mFourier n x = ∏ i, fourier (n i) (x i) := fun _ => rfl
  simp_rw [h]
  unfold torusHaar
  rw [integral_fintype_prod_eq_prod (fun i (y : UnitAddCircle) => fourier (n i) y)]
  simp_rw [integral_fourier_haar]
  split_ifs with hn
  · simp [hn]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h => absurd h hi)

theorem norm_mFourier_apply {d : ℕ} (n : Fin d → ℤ) (x : UniformLSI.Torus d) :
    ‖UnitAddTorus.mFourier n x‖ = 1 := by
  have h : UnitAddTorus.mFourier n x = ∏ i, fourier (n i) (x i) := rfl
  rw [h, norm_prod]
  exact Finset.prod_eq_one fun i _ => Circle.norm_coe _

theorem mFourierCoeff_eq_integral_torusHaar {d : ℕ} (f : UniformLSI.Torus d → ℂ) (m : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f m =
      ∫ x, UnitAddTorus.mFourier (-m) x • f x ∂torusHaar d := rfl

theorem integrable_mFourier_mul {d : ℕ} (c : ℂ) (m k : Fin d → ℤ) :
    Integrable (fun x => c * (UnitAddTorus.mFourier (-m) x * UnitAddTorus.mFourier k x))
      (torusHaar d) := by
  refine Integrable.of_bound (C := ‖c‖) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (by fun_prop : Continuous fun x =>
      c * (UnitAddTorus.mFourier (-m) x * UnitAddTorus.mFourier k x)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_mFourier_apply, norm_mFourier_apply]; simp

/-- Pairing of an integrable `h` against a continuous function, as a continuous linear map on
`C(𝕋^d, ℂ)` with the sup norm. -/
noncomputable def pairing (h : UniformLSI.Torus d → ℂ) (hi : Integrable h (torusHaar d)) :
    C(UniformLSI.Torus d, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ x, g x * h x ∂torusHaar d
      map_add' := fun g g' => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add
          (hi.bdd_mul (c := ‖g‖) g.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm x))
          (hi.bdd_mul (c := ‖g'‖) g'.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => g'.norm_coe_le_norm x))
      map_smul' := fun c g => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact integral_const_mul c _ }
    (∫ x, ‖h x‖ ∂torusHaar d) fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∫ x, g x * h x ∂torusHaar d‖ ≤ ∫ x, ‖g x * h x‖ ∂torusHaar d :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖g‖ * ‖h x‖ ∂torusHaar d := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (hi.norm.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
            show ‖g x * h x‖ ≤ ‖g‖ * ‖h x‖
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg _)
        _ = (∫ x, ‖h x‖ ∂torusHaar d) * ‖g‖ := by rw [integral_const_mul, mul_comm]

theorem pairing_apply (h : UniformLSI.Torus d → ℂ) (hi : Integrable h (torusHaar d)) (g : C(UniformLSI.Torus d, ℂ)) :
    pairing h hi g = ∫ x, g x * h x ∂torusHaar d := rfl

/-- If all Fourier coefficients of `h ∈ L¹` vanish, `h` integrates to `0` against every
continuous function. -/
theorem integral_continuous_mul_eq_zero (h : UniformLSI.Torus d → ℂ) (hi : Integrable h (torusHaar d))
    (hc : ∀ k, UnitAddTorus.mFourierCoeff h k = 0) (g : C(UniformLSI.Torus d, ℂ)) :
    ∫ x, g x * h x ∂torusHaar d = 0 := by
  have hspan : Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d))) ≤
      LinearMap.ker (pairing h hi : C(UniformLSI.Torus d, ℂ) →ₗ[ℂ] ℂ) := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, pairing_apply]
    have := hc (-n)
    rw [mFourierCoeff_eq_integral_torusHaar, neg_neg] at this
    simpa [smul_eq_mul] using this
  have hcl := Submodule.topologicalClosure_minimal _ hspan
    (ContinuousLinearMap.isClosed_ker (pairing h hi))
  rw [UnitAddTorus.span_mFourier_closure_eq_top] at hcl
  have : g ∈ LinearMap.ker (pairing h hi : C(UniformLSI.Torus d, ℂ) →ₗ[ℂ] ℂ) := hcl Submodule.mem_top
  simpa [pairing_apply] using this

/-- **L¹ Fourier uniqueness on `𝕋^d`** (real-valued form). -/
theorem ae_eq_zero_of_mFourierCoeff_eq_zero (h : UniformLSI.Torus d → ℝ) (hi : Integrable h (torusHaar d))
    (hc : ∀ k, UnitAddTorus.mFourierCoeff (fun x => (h x : ℂ)) k = 0) :
    h =ᵐ[torusHaar d] 0 := by
  have hic : Integrable (fun x => (h x : ℂ)) (torusHaar d) := hi.ofReal
  -- real pairing against bounded continuous functions vanishes
  have hφ : ∀ φ : UniformLSI.Torus d →ᵇ ℝ, ∫ x, φ x * h x ∂torusHaar d = 0 := by
    intro φ
    have h0 := integral_continuous_mul_eq_zero _ hic hc
      ⟨fun x => (φ x : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
    simp only [ContinuousMap.coe_mk] at h0
    have : ∫ x, (φ x : ℂ) * (h x : ℂ) ∂torusHaar d = ((∫ x, φ x * h x ∂torusHaar d : ℝ) : ℂ) := by
      rw [integral_complex_ofReal.symm]; push_cast; rfl
    rw [this] at h0
    exact_mod_cast h0
  -- the positive and negative parts define the same finite measure
  set fp : UniformLSI.Torus d → ENNReal := fun x => ENNReal.ofReal (h x)
  set fn : UniformLSI.Torus d → ENNReal := fun x => ENNReal.ofReal (-h x)
  have hfp : AEMeasurable fp (torusHaar d) := hi.aemeasurable.ennreal_ofReal
  have hfn : AEMeasurable fn (torusHaar d) := hi.aemeasurable.neg.ennreal_ofReal
  have hfpi : ∫⁻ x, fp x ∂torusHaar d ≠ ⊤ := by
    convert (hi.pos_part.lintegral_lt_top).ne using 3 with x; simp [fp]
  have hfni : ∫⁻ x, fn x ∂torusHaar d ≠ ⊤ := by
    convert (hi.neg.pos_part.lintegral_lt_top).ne using 3 with x; simp [fn]
  have : IsFiniteMeasure ((torusHaar d).withDensity fp) :=
    isFiniteMeasure_withDensity hfpi
  have : IsFiniteMeasure ((torusHaar d).withDensity fn) :=
    isFiniteMeasure_withDensity hfni
  have hmeas : (torusHaar d).withDensity fp = (torusHaar d).withDensity fn := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    rw [integral_withDensity_eq_integral_toReal_smul₀ hfp
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hfn
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hb : ∀ x, ‖φ x‖ ≤ ‖φ‖ := fun x => φ.norm_coe_le_norm x
    have i1 : Integrable (fun x => (fp x).toReal • φ x) (torusHaar d) := by
      simp only [smul_eq_mul, fp, ENNReal.toReal_ofReal']
      exact (hi.pos_part.bdd_mul (c := ‖φ‖) φ.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall hb)).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
    have i2 : Integrable (fun x => (fn x).toReal • φ x) (torusHaar d) := by
      simp only [smul_eq_mul, fn, ENNReal.toReal_ofReal']
      exact (hi.neg.pos_part.bdd_mul (c := ‖φ‖) φ.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall hb)).congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
    rw [← sub_eq_zero, ← integral_sub i1 i2]
    have : ∀ x, (fp x).toReal • φ x - (fn x).toReal • φ x = φ x * h x := by
      intro x
      simp only [fp, fn, smul_eq_mul, ENNReal.toReal_ofReal']
      rcases le_total 0 (h x) with hx | hx
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
    simp_rw [this]
    exact hφ φ
  have hae := (withDensity_eq_iff hfp hfn hfpi).mp hmeas
  filter_upwards [hae] with x hx
  simp only [fp, fn] at hx
  simp only [Pi.zero_apply]
  rcases lt_trichotomy (h x) 0 with hlt | heq | hgt
  · rw [ENNReal.ofReal_of_nonpos hlt.le] at hx
    exact absurd hx.symm (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  · exact heq
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -h x ≤ 0)] at hx
    exact absurd hx (ENNReal.ofReal_pos.mpr hgt).ne'

end UniformLSI.Lib.Port
