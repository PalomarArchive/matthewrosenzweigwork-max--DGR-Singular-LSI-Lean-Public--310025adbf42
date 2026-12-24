module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.CoverProj
public import UniformLSI.Frozen.CoverRep
public import UniformLSI.Frozen.IsSmoothTest
public import UniformLSI.Frozen.LabeledGradient
public import UniformLSI.Lib.Calculus.CoverProj
public import UniformLSI.Lib.Poincare.Config
public import UniformLSI.Lib.Port.Collision

/-!
# Ground-state transform on the torus: definitions

For a smooth labeled potential `U` on the torus, the reference law
`ρ_U = e^{-U} m^{⊗N} / Z_U`, the ground-state transform `ψ = Z_U^{-1/2} f e^{-U/2}`, and the cover
gradient / Laplacian `covGrad`, `covLap` read through `coverRep`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.GroundState

open UniformLSI

variable {d N : ℕ}

/-- Normalising constant `Z_U = ∫ e^{-U} dm^{⊗N}`. -/
noncomputable def torusGroundZ (U : Config d N → ℝ) : ℝ := ∫ X, Real.exp (-U X) ∂configHaar d N

/-- Reference law `ρ_U = e^{-U} m^{⊗N} / Z_U`. -/
noncomputable def torusGroundRef (U : Config d N → ℝ) : Measure (Config d N) :=
  (configHaar d N).withDensity fun X => ENNReal.ofReal (Real.exp (-U X) / torusGroundZ U)

/-- Ground-state transform `ψ = Z_U^{-1/2} f e^{-U/2}`. -/
noncomputable def torusGroundPsi (U f : Config d N → ℝ) (X : Config d N) : ℝ :=
  (Real.sqrt (torusGroundZ U))⁻¹ * f X * Real.exp (-U X / 2)

/-- Cover gradient of a labeled function, read at the representative. -/
noncomputable def covGrad (F : Config d N → ℝ) (X : Config d N) : Cover d N :=
  gradient (F ∘ coverProj) (coverRep X)

/-- Cover Laplacian of a labeled function, read at the representative. -/
noncomputable def covLap (F : Config d N → ℝ) (X : Config d N) : ℝ :=
  Laplacian.laplacian (F ∘ coverProj) (coverRep X)

theorem comp_coverProj_coverRep (F : Config d N → ℝ) : (F ∘ coverProj) ∘ coverRep = F := by
  funext X; simp [Calculus.coverProj_coverRep]

theorem measurable_of_isSmoothTest {F : Config d N → ℝ} (hF : IsSmoothTest F) : Measurable F := by
  rw [← comp_coverProj_coverRep F]
  exact hF.continuous.measurable.comp Calculus.measurable_coverRep

theorem exists_bound_of_isSmoothTest {F : Config d N → ℝ} (hF : IsSmoothTest F) :
    ∃ C, ∀ X, |F X| ≤ C := by
  obtain ⟨C, hC⟩ := Poincare.exists_bound_comp_coverRep (F ∘ coverProj) hF.continuous
  exact ⟨C, fun X => by simpa [Calculus.coverProj_coverRep] using hC X⟩

/-- Bounded measurable functions are integrable against a finite measure. -/
theorem integrable_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Ω → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) : Integrable F μ :=
  Integrable.mono' (integrable_const C) hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)

theorem integrable_exp_neg {U : Config d N → ℝ} (hU : IsSmoothTest U) :
    Integrable (fun X => Real.exp (-U X)) (configHaar d N) := by
  obtain ⟨C, hC⟩ := exists_bound_of_isSmoothTest hU
  refine integrable_of_bound (measurable_of_isSmoothTest hU).neg.exp (C := Real.exp C)
    fun X => ?_
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (U X), hC X])

theorem torusGroundZ_pos {U : Config d N → ℝ} (hU : IsSmoothTest U) : 0 < torusGroundZ U :=
  integral_exp_pos (integrable_exp_neg hU)

theorem torusGroundRef_isProbability {U : Config d N → ℝ} (hU : IsSmoothTest U) :
    IsProbabilityMeasure (torusGroundRef U) := by
  constructor
  have hZ := torusGroundZ_pos hU
  rw [torusGroundRef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div]
    change ENNReal.ofReal (torusGroundZ U / torusGroundZ U) = 1
    rw [div_self hZ.ne', ENNReal.ofReal_one]
  · exact (integrable_exp_neg hU).div_const _
  · exact Filter.Eventually.of_forall fun X => div_nonneg (Real.exp_pos _).le hZ.le

theorem measurable_torusGroundPsi {U f : Config d N → ℝ} (hU : IsSmoothTest U)
    (hfm : Measurable f) : Measurable (torusGroundPsi U f) :=
  (measurable_const.mul hfm).mul ((measurable_of_isSmoothTest hU).neg.div_const 2).exp

/-- `ρ_U` integrals are `m^{⊗N}` integrals against the density. -/
theorem integral_torusGroundRef {U : Config d N → ℝ} (hU : IsSmoothTest U) (F : Config d N → ℝ) :
    ∫ X, F X ∂torusGroundRef U =
      ∫ X, Real.exp (-U X) / torusGroundZ U * F X ∂configHaar d N := by
  have hZ := torusGroundZ_pos hU
  have hm : Measurable fun X => ENNReal.ofReal (Real.exp (-U X) / torusGroundZ U) :=
    ENNReal.measurable_ofReal.comp ((measurable_of_isSmoothTest hU).neg.exp.div_const _)
  rw [torusGroundRef, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le)]

theorem integrable_torusGroundRef_iff {U : Config d N → ℝ} (hU : IsSmoothTest U)
    {F : Config d N → ℝ} :
    Integrable F (torusGroundRef U) ↔
      Integrable (fun X => Real.exp (-U X) / torusGroundZ U * F X) (configHaar d N) := by
  have hZ := torusGroundZ_pos hU
  have hm : Measurable fun X => ENNReal.ofReal (Real.exp (-U X) / torusGroundZ U) :=
    ENNReal.measurable_ofReal.comp ((measurable_of_isSmoothTest hU).neg.exp.div_const _)
  rw [torusGroundRef, integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun X => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le)]

theorem torusGroundPsi_sq {U : Config d N → ℝ} (hU : IsSmoothTest U) (f : Config d N → ℝ)
    (X : Config d N) :
    torusGroundPsi U f X ^ 2 = Real.exp (-U X) / torusGroundZ U * f X ^ 2 := by
  have hZ := torusGroundZ_pos hU
  have h1 : Real.exp (-U X / 2) ^ 2 = Real.exp (-U X) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : ((Real.sqrt (torusGroundZ U))⁻¹) ^ 2 = (torusGroundZ U)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hZ.le]
  simp only [torusGroundPsi, mul_pow, h1, h2]
  field_simp

theorem torusGroundPsi_comp_coverProj (U f : Config d N → ℝ) :
    torusGroundPsi U f ∘ coverProj = fun y =>
      (Real.sqrt (torusGroundZ U))⁻¹ * (f ∘ coverProj) y * Real.exp (-(U ∘ coverProj) y / 2) :=
  rfl

theorem isSmoothTest_torusGroundPsi {U f : Config d N → ℝ} (hU : IsSmoothTest U)
    (hf : IsSmoothTest f) : IsSmoothTest (torusGroundPsi U f) := by
  unfold IsSmoothTest
  rw [torusGroundPsi_comp_coverProj]
  exact (contDiff_const.mul hf).mul ((hU.neg.div_const 2).exp)

end UniformLSI.Lib.GroundState

end
