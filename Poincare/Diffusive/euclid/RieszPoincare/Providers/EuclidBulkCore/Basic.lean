import RieszPoincare.Providers.EuclidBulkCore.Interfaces

/-!
# Basic facts for the `EuclidBulkCore` area (E-13)

Conditioning identities (`∫_S |f - m_S|² dμ = μ(S) Var_{μ[|S]} f`, best constant), and the
carrier change `ParticleConfig d N ≃ᵐ (Fin N → ℝ^d)` with the measurability of `Ω_N^N`, `𝒜_N`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidBulkCore

open RieszPoincare.Providers.EuclidBulk

/-! ### Generic conditioning facts -/

section General

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `μ(S) ∫ g dμ[|S] = ∫_S g dμ`. -/
lemma real_mul_integral_cond (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω) (g : Ω → ℝ) :
    μ.real S * ∫ x, g x ∂(cond μ S) = ∫ x in S, g x ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure]
  by_cases h0 : μ S = 0
  · rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure]; simp
  · rw [smul_eq_mul, ENNReal.toReal_inv, ← mul_assoc, measureReal_def, mul_inv_cancel₀, one_mul]
    exact ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top μ S⟩

/-- `μ(s) μ[t|s] = μ(s ∩ t)`. -/
lemma real_mul_cond_real (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    (t : Set Ω) : μ.real s * (cond μ s).real t = μ.real (s ∩ t) := by
  by_cases h0 : μ s = 0
  · have : μ (s ∩ t) = 0 := measure_mono_null Set.inter_subset_left h0
    simp [measureReal_def, h0, this]
  · rw [measureReal_def, measureReal_def, measureReal_def, cond_apply hs, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
    exact ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top μ s⟩

/-- `∫_S |f - m_S|² dμ = μ(S) Var_{μ[|S]} f`, `m_S = (∫_S f dμ)/μ(S)`. -/
lemma setIntegral_centered_eq (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω) {f : Ω → ℝ}
    (hf : Measurable f) :
    ∫ x in S, (f x - (∫ y in S, f y ∂μ) / μ.real S) ^ 2 ∂μ = μ.real S * Var[f; cond μ S] := by
  rw [variance_eq_integral hf.aemeasurable, real_mul_integral_cond]
  by_cases h0 : μ.real S = 0
  · have hS : μ S = 0 := (measureReal_eq_zero_iff (measure_ne_top μ S)).1 h0
    rw [Measure.restrict_eq_zero.2 hS, integral_zero_measure, integral_zero_measure]
  · have hm := real_mul_integral_cond μ S f
    have : (∫ y in S, f y ∂μ) / μ.real S = ∫ x, f x ∂(cond μ S) := by
      rw [← hm, mul_div_cancel_left₀ _ h0]
    rw [this]

/-- The conditional mean is the best constant: `∫_S |f - m_S|² ≤ ∫_S |f - c|²`. -/
lemma setIntegral_centered_le_const (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω) {f : Ω → ℝ}
    (hf : Measurable f) (c : ℝ) :
    ∫ x in S, (f x - (∫ y in S, f y ∂μ) / μ.real S) ^ 2 ∂μ ≤ ∫ x in S, (f x - c) ^ 2 ∂μ := by
  rw [setIntegral_centered_eq μ S hf]
  by_cases h0 : μ S = 0
  · rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, measureReal_def, h0]; simp
  · have := cond_isProbabilityMeasure (μ := μ) h0
    rw [← variance_sub_const hf.aestronglyMeasurable c, ← real_mul_integral_cond μ S]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    have := variance_le_expectation_sq (μ := cond μ S) (X := fun x => f x - c)
      (hf.sub measurable_const).aestronglyMeasurable
    simpa [Pi.pow_apply] using this

end General

/-! ### Carrier change -/

section Carrier

variable {d N : ℕ}

lemma cfgOf_ofCfg (X : ParticleConfig d N) : cfgOf (ofCfg X) = X := rfl

lemma ofCfg_cfgOf (Y : Fin N → OneParticle d) : ofCfg (cfgOf Y) = Y := rfl

lemma measurable_ofCfg : Measurable (ofCfg : ParticleConfig d N → Fin N → OneParticle d) :=
  measurable_pi_lambda _ fun i => TagEuclid.measurable_particlePosition i

lemma continuous_cfgOf : Continuous (cfgOf : (Fin N → OneParticle d) → ParticleConfig d N) := by
  unfold cfgOf; fun_prop

/-- `X ↦ (x_i)_i` as a measurable equivalence. -/
noncomputable def cfgEquiv (d N : ℕ) : ParticleConfig d N ≃ᵐ (Fin N → OneParticle d) where
  toFun := ofCfg
  invFun := cfgOf
  left_inv := cfgOf_ofCfg
  right_inv := ofCfg_cfgOf
  measurable_toFun := measurable_ofCfg
  measurable_invFun := continuous_cfgOf.measurable

lemma piLaw_eq (s b β : ℝ) (q : OneParticle d → ℝ) :
    piLaw d N s b β q = (bulkLaw d N s b β q).map (cfgEquiv d N) := rfl

lemma measurableSet_openCube (R : ℝ) : MeasurableSet (openCube d R) := by
  have : openCube d R =
      ⋂ k, (fun x : OneParticle d => x k) ⁻¹' Set.Ioo (-R) R := by
    ext x; simp [openCube, abs_lt]
  rw [this]
  exact MeasurableSet.iInter fun k =>
    ((measurable_pi_apply k).comp (PiLp.continuous_ofLp 2 _).measurable) measurableSet_Ioo

lemma measurableSet_cubePi : MeasurableSet (cubePi d N) := by
  have : cubePi d N = ⋂ i, (fun Y : Fin N → OneParticle d => Y i) ⁻¹' openCube d (bulkRadius N) := by
    ext Y; simp [cubePi]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i (measurableSet_openCube _)

lemma measurableSet_admPi (s K u : ℝ) (M : ℕ) : MeasurableSet (admPi d N s K u M) := by
  have h1 : admPi d N s K u M = cfgOf ⁻¹' {X : ParticleConfig d N | BulkAdmissible s K u M N X} :=
    rfl
  have h2 : {X : ParticleConfig d N | BulkAdmissible s K u M N X} =
      ⋂ j : ℕ, ⋂ (_ : (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ j)⁻¹), ⋂ κ : Fin d → ℤ,
        {X : ParticleConfig d N | cellCount j κ X ≤ bulkCap K u M N j} := by
    ext X; simp [BulkAdmissible]
  rw [h1, h2]
  refine continuous_cfgOf.measurable (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun κ => ?_)
  exact measurableSet_count_le (n := N) (measurableSet_dyadicCell d j κ) (bulkCap K u M N j)

lemma preimage_good (s K u : ℝ) (M : ℕ) :
    ofCfg ⁻¹' (cubePi d N ∩ admPi d N s K u M) = bulkGood d s K u M N := by
  ext X
  exact And.comm

end Carrier

end RieszPoincare.Providers.EuclidBulkCore
