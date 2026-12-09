module

public import Mathlib
public import UniformLSI.Frozen.GradientGraphClosure
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Lib.Calculus.CoverProj
public import UniformLSI.Lib.GroundState.Defs
public import UniformLSI.Lib.Poincare.Config
public import UniformLSI.Lib.Ext.EntropyDuality

/-!
# Smooth tests: boundedness, energy and entropy as plain integrals

* `‖hg.toLp g‖² = ∫ ‖g‖² dP`;
* for a bounded measurable `φ`, the extended entropy of `‖φ‖²` is the real entropy expression.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.ZeroHeat

open UniformLSI

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem norm_toLp_sq {P : Measure Ω} {E : Type*} [NormedAddCommGroup E] {G : Ω → E}
    (hG : MemLp G 2 P) : ‖hG.toLp G‖ ^ 2 = ∫ x, ‖G x‖ ^ 2 ∂P := by
  rw [Lp.norm_toLp, hG.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have h0 : 0 ≤ ∫ x, ‖G x‖ ^ (2 : ℝ) ∂P := integral_nonneg fun x => by positivity
  have h1 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [ENNReal.toReal_ofReal (by rw [h1]; positivity), h1, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  simp only [Nat.cast_ofNat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, inv_mul_cancel₀,
    Real.rpow_one]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp

section Config

variable {d N : ℕ}

theorem measurable_normSq_labeledGradient (φ : Config d N → ℝ) (hs : IsSmoothTest φ) :
    Measurable (fun X => ‖labeledGradient φ hs X‖ ^ 2) := by
  have hd : ContDiff ℝ 1 (φ ∘ coverProj) := hs.of_le (by exact_mod_cast le_top)
  have hc : Continuous (gradient (φ ∘ coverProj)) :=
    (LinearIsometryEquiv.continuous _).comp (hd.continuous_fderiv one_ne_zero)
  exact ((continuous_norm.comp hc).pow 2).measurable.comp Calculus.measurable_coverRep

theorem bounded_normSq_labeledGradient (φ : Config d N → ℝ) (hs : IsSmoothTest φ) :
    ∃ H, ∀ X, |‖labeledGradient φ hs X‖ ^ 2| ≤ H := by
  have hd : ContDiff ℝ 1 (φ ∘ coverProj) := hs.of_le (by exact_mod_cast le_top)
  have hc : Continuous (gradient (φ ∘ coverProj)) :=
    (LinearIsometryEquiv.continuous _).comp (hd.continuous_fderiv one_ne_zero)
  obtain ⟨C, hC⟩ := Poincare.exists_bound_comp_coverRep _ hc
  refine ⟨C ^ 2, fun X => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC X) 2

/-- The extended entropy of `‖φ‖²` for a bounded measurable `φ`. -/
theorem entropyExt_toLp_sq (P : Measure (Config d N)) [IsProbabilityMeasure P]
    {φ : Config d N → ℝ} (hφm : Measurable φ) {H : ℝ} (hH : ∀ X, |φ X| ≤ H)
    (hf : MemLp φ 2 P) :
    entropyExt P (fun X => ‖(hf.toLp φ) X‖₊ ^ 2)
        ((Lp.aestronglyMeasurable (hf.toLp φ)).aemeasurable.nnnorm.pow_const 2) =
      ENNReal.ofReal (∫ X, φ X ^ 2 * Real.log (φ X ^ 2) ∂P -
        (∫ X, φ X ^ 2 ∂P) * Real.log (∫ X, φ X ^ 2 ∂P)) := by
  have hae : (fun X => ‖(hf.toLp φ) X‖₊ ^ 2) =ᵐ[P] fun X => ‖φ X‖₊ ^ 2 :=
    (hf.coeFn_toLp).mono fun X hX => by simp only [hX]
  have hmeas : Measurable fun X => ‖φ X‖₊ ^ 2 := (hφm.nnnorm).pow_const 2
  rw [Lib.Ext.entropyExt_congr_ae P _ (fun X => ‖φ X‖₊ ^ 2) _ hmeas.aemeasurable hae]
  have hcast : ∀ X, (((‖φ X‖₊ ^ 2 : ℝ≥0)) : ℝ) = φ X ^ 2 := fun X => by simp [sq_abs]
  -- boundedness of `t log t`
  obtain ⟨Cl, hCl⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := H ^ 2)).exists_bound_of_continuousOn
    (Real.continuous_mul_log.continuousOn)
  have hlogi : Integrable (fun X => (((‖φ X‖₊ ^ 2 : ℝ≥0)) : ℝ) *
      Real.log (((‖φ X‖₊ ^ 2 : ℝ≥0)) : ℝ)) P := by
    refine Integrable.mono' (integrable_const Cl) ?_ (Eventually.of_forall fun X => ?_)
    · exact (hmeas.coe_nnreal_real.mul (Real.measurable_log.comp hmeas.coe_nnreal_real)).aestronglyMeasurable
    · rw [hcast X]
      have hX : φ X ^ 2 ∈ Set.Icc (0 : ℝ) (H ^ 2) := by
        refine ⟨sq_nonneg _, ?_⟩
        calc φ X ^ 2 = |φ X| ^ 2 := (sq_abs _).symm
          _ ≤ H ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hH X) 2
      have := hCl _ hX
      exact this
  rw [Lib.Ext.entropyExt_of_integrable P _ hmeas.aemeasurable hlogi]
  simp only [hcast]

end Config

end

end UniformLSI.Lib.ZeroHeat

end
