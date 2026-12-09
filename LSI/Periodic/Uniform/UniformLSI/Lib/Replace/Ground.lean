module

public import Mathlib
public import UniformLSI.Lib.Regular.Smooth

/-!
# The defective LSI with a remainder potential

`ρ_V = e^{-V} m / Z` with `V = V₁ + V₂`, where only `V₁` is controlled by the form bound:
`Ent_ρ(w²) ≤ D ρ|∇w|² + E ρ(w²) + ρ(V₂ w²)` (ground-state conjugation, Haar LSI and the
ground-source identity, as in `Regular.ground_defective`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace UniformLSI.Lib.Replace

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.UpperLap
  UniformLSI.Lib.Regular

variable {d : ℕ}

/-- **Defective LSI with a remainder** for `ρ_V = e^{-V} m / Z` (smooth case). -/
theorem ground_defective_split {CH : ℝ} (hCH : 0 < CH)
    (hLSI : ∀ (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
      entropyExt (configHaar d 1) (fun X => (f X ^ 2).toNNReal) (LSI.hAEM f hf) ≤
        ENNReal.ofReal (CH * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d 1))
    {V : Config d 1 → ℝ} (hV : IsSmoothTest V) (hV0 : ∀ X, 0 ≤ V X)
    {V₂ : Config d 1 → ℝ} {L A' θ C' : ℝ}
    (hA' : 0 ≤ A') (hθ : 0 ≤ θ) (hVL : ∀ X, covLap V X ≤ L)
    (hFB : ∀ (ψ : Config d 1 → ℝ) (hψ : IsSmoothTest ψ),
      ∫ X, V X * ψ X ^ 2 ∂configHaar d 1 ≤
        A' * ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 +
        θ * ∫ X, (L - covLap V X) * ψ X ^ 2 ∂configHaar d 1 + C' * ∫ X, ψ X ^ 2 ∂configHaar d 1 +
        ∫ X, V₂ X * ψ X ^ 2 ∂configHaar d 1)
    (w : Config d 1 → ℝ) (hw : IsSmoothTest w) :
    @entropyExt _ _ (torusGroundRef V) (torusGroundRef_isProbability hV)
        (fun X => (w X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hw).pow_const 2).real_toNNReal.aemeasurable ≤
      ENNReal.ofReal ((CH + A' + 2 * θ) * ∫ X, ‖labeledGradient w hw X‖ ^ 2 ∂torusGroundRef V +
        ((CH + A' + 2 * θ) * L / 2 + C') * ∫ X, w X ^ 2 ∂torusGroundRef V +
        ∫ X, w X ^ 2 * V₂ X ∂torusGroundRef V) := by
  have hP := torusGroundRef_isProbability hV
  have hwm := measurable_of_isSmoothTest hw
  have hψ := isSmoothTest_torusGroundPsi hV hw
  set ψ := torusGroundPsi V w with hψdef
  obtain ⟨hiff, heq⟩ := torus_entropy_conjugation hV hwm (memLp_two_of_isSmoothTest hw _)
  have hH : entropyExt (configHaar d 1) (fun X => (ψ X ^ 2).toNNReal)
      ((measurable_torusGroundPsi hV hwm).pow_const 2).real_toNNReal.aemeasurable ≤
      ENNReal.ofReal (CH * ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1) := hLSI ψ hψ
  have hfin : entropyExt (configHaar d 1) (fun X => (ψ X ^ 2).toNNReal)
      ((measurable_torusGroundPsi hV hwm).pow_const 2).real_toNNReal.aemeasurable ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hH
  have hfinρ := fun h => hfin (hiff.1 h)
  rw [← ENNReal.ofReal_toReal hfinρ]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [heq hfin]
  set Z := torusGroundZ V with hZ
  have hZ0 : 0 < Z := torusGroundZ_pos hV
  have hZ1 : Z ≤ 1 := torusGroundZ_le_one hV hV0
  set G := ∫ X, ‖labeledGradient w hw X‖ ^ 2 ∂torusGroundRef V with hG
  set Q := ∫ X, w X ^ 2 ∂torusGroundRef V with hQ
  have hQ0 : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hG0 : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have h1 : (entropyExt (configHaar d 1) (fun X => (ψ X ^ 2).toNNReal)
      ((measurable_torusGroundPsi hV hwm).pow_const 2).real_toNNReal.aemeasurable).toReal ≤
      CH * ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCH.le (integral_nonneg fun _ => sq_nonneg _)) hH
  have h2 : ∫ X, w X ^ 2 * V X ∂torusGroundRef V = ∫ X, V X * ψ X ^ 2 ∂configHaar d 1 := by
    rw [integral_torusGroundRef hV]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [hψdef, torusGroundPsi_sq hV]
    ring
  have h2' : ∫ X, w X ^ 2 * V₂ X ∂torusGroundRef V = ∫ X, V₂ X * ψ X ^ 2 ∂configHaar d 1 := by
    rw [integral_torusGroundRef hV]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [hψdef, torusGroundPsi_sq hV]
    ring
  have h3 : Real.log Z * Q ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hZ0.le hZ1) hQ0
  have hψ2 : ∫ X, ψ X ^ 2 ∂configHaar d 1 = Q := by
    rw [hQ, integral_torusGroundRef hV]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [hψdef, torusGroundPsi_sq hV]
  have hgs := torus_ground_source hV hw hVL
  rw [← hψdef] at hgs
  have lg : LiftCont fun X => ‖covGrad ψ X‖ := liftCont_norm_labeledGradient hψ
  have lV : LiftCont fun X => ‖covGrad V X‖ := liftCont_norm_labeledGradient hV
  have lψ : LiftCont ψ := liftCont_of_isSmoothTest hψ
  have lL : LiftCont (covLap V) := liftCont_covLap hV
  have i1 : Integrable (fun X => ‖covGrad ψ X‖ ^ 2) (configHaar d 1) := (lg.pow 2).integrable
  have i2 : Integrable (fun X => 1 / 4 * ‖covGrad V X‖ ^ 2 * ψ X ^ 2) (configHaar d 1) :=
    (((LiftCont.const (1 / 4)).mul (lV.pow 2)).mul (lψ.pow 2)).integrable
  have i3 : Integrable (fun X => 1 / 2 * (L - covLap V X) * ψ X ^ 2) (configHaar d 1) :=
    (((LiftCont.const (1 / 2)).mul ((LiftCont.const L).sub lL)).mul (lψ.pow 2)).integrable
  have i12 : Integrable (fun X => ‖covGrad ψ X‖ ^ 2 + 1 / 4 * ‖covGrad V X‖ ^ 2 * ψ X ^ 2)
      (configHaar d 1) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2] at hgs
  have n1 : 0 ≤ ∫ X, ‖covGrad ψ X‖ ^ 2 ∂configHaar d 1 := integral_nonneg fun _ => sq_nonneg _
  have n2 : 0 ≤ ∫ X, 1 / 4 * ‖covGrad V X‖ ^ 2 * ψ X ^ 2 ∂configHaar d 1 :=
    integral_nonneg fun _ => by positivity
  have n3 : 0 ≤ ∫ X, 1 / 2 * (L - covLap V X) * ψ X ^ 2 ∂configHaar d 1 :=
    integral_nonneg fun X => mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (hVL X)))
      (sq_nonneg _)
  have e3 : ∫ X, (L - covLap V X) * ψ X ^ 2 ∂configHaar d 1 =
      2 * ∫ X, 1 / 2 * (L - covLap V X) * ψ X ^ 2 ∂configHaar d 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    ring
  have hFB' := hFB ψ hψ
  rw [e3, hψ2, ← h2'] at hFB'
  have e4 : ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 =
      ∫ X, ‖covGrad ψ X‖ ^ 2 ∂configHaar d 1 := rfl
  rw [e4] at h1 hFB'
  rw [h2]
  have hR := hgs
  have hCH0 := hCH.le
  have k1 : CH * ∫ X, ‖covGrad ψ X‖ ^ 2 ∂configHaar d 1 ≤ CH * (G + L / 2 * Q) :=
    mul_le_mul_of_nonneg_left (by linarith) hCH0
  have k2 : A' * ∫ X, ‖covGrad ψ X‖ ^ 2 ∂configHaar d 1 ≤ A' * (G + L / 2 * Q) :=
    mul_le_mul_of_nonneg_left (by linarith) hA'
  have k3 : θ * (2 * ∫ X, 1 / 2 * (L - covLap V X) * ψ X ^ 2 ∂configHaar d 1) ≤
      θ * (2 * (G + L / 2 * Q)) :=
    mul_le_mul_of_nonneg_left (by linarith) hθ
  nlinarith

end UniformLSI.Lib.Replace

end
