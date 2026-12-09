module

public import Mathlib
public import UniformLSI.Lib.Seeds.SourceRough

/-!
# `lem:coulomb-bounded-source`, the fresh-weight form

`coulomb_source_fresh`: for a positive source `σ = K_F - ΔF` (`0 ≤ F ≤ 1`) and the weight `e^{-Ũ}`,
`σ(ψ² e^{-Ũ}) ≤ 2 ∫ e^{-Ũ} |∇ψ|² + (2 K_F + K_U) ∫ e^{-Ũ} ψ²`.  It is the form bound
`form_bound_rough` applied to the ground-state transform `ψ̃ = Z^{-1/2} ψ e^{-Ũ/2}`, combined with
`torus_ground_source` at `L = K_U`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace UniformLSI.Lib.Seeds

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState
  UniformLSI.Lib.Kernel UniformLSI.Lib.UpperLap UniformLSI.Lib.GlobalPI

section Source

variable {d : ℕ}

theorem covLap_const_mul {g : Config d 1 → ℝ} (hg : IsSmoothTest g) (c : ℝ) (X : Config d 1) :
    covLap (fun X => c * g X) X = c * covLap g X := by
  have hgs : ContDiff ℝ ∞ (g ∘ coverProj) := hg
  have h2 : ContDiff ℝ 2 (g ∘ coverProj) :=
    hgs.of_le (by simp)
  have h : ((fun X => c * g X) ∘ coverProj) = c • (g ∘ coverProj) := by
    funext y; simp
  unfold covLap
  rw [h, InnerProductSpace.laplacian_smul c h2.contDiffAt]
  rfl

theorem sourcePair_const_mul (F : Torus d → ℝ) (KF c : ℝ) {P : Config d 1 → ℝ}
    (hP : IsSmoothTest P) :
    sourcePair F KF (fun X => c * P X) = c * sourcePair F KF P := by
  unfold sourcePair
  simp_rw [covLap_const_mul hP c]
  have h1 : ∫ X, c * P X ∂configHaar d 1 = c * ∫ X, P X ∂configHaar d 1 := integral_const_mul c _
  have h2 : ∫ X, F (X 0) * (c * covLap P X) ∂configHaar d 1 =
      c * ∫ X, F (X 0) * covLap P X ∂configHaar d 1 := by
    rw [← integral_const_mul]
    congr 1
    funext X
    ring
  rw [h1, h2]
  ring

theorem covLapConst_nonneg {U : Config d 1 → ℝ} (hU : IsSmoothTest U) {K : ℝ}
    (hL : ∀ X, covLap U X ≤ K) : 0 ≤ K := by
  have h0 := integral_covLap_eq_zero hU
  have hi : Integrable (covLap U) (configHaar d 1) := (liftCont_covLap hU).integrable
  have h1 := integral_mono hi (integrable_const K) hL
  have h2 : ∫ _X : Config d 1, K ∂configHaar d 1 = K := by simp
  linarith

theorem isSmoothTest_sq_mul_exp {ψ Ut : Config d 1 → ℝ} (hψ : IsSmoothTest ψ)
    (hUt : IsSmoothTest Ut) : IsSmoothTest (fun X => ψ X ^ 2 * Real.exp (-Ut X)) := by
  unfold IsSmoothTest at hψ hUt ⊢
  exact (hψ.pow 2).mul (hUt.neg.exp)

theorem isSmoothTest_exp_neg {Ut : Config d 1 → ℝ} (hUt : IsSmoothTest Ut) :
    IsSmoothTest (fun X => Real.exp (-Ut X)) := by
  unfold IsSmoothTest at hUt ⊢
  exact hUt.neg.exp

theorem coulomb_source_fresh {d : ℕ} {F : Torus d → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1) {KF KU : ℝ}
    (hσ : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) → 0 ≤ sourcePair F KF φ)
    {Ut : Config d 1 → ℝ} (hUt : IsSmoothTest Ut) (hUL : ∀ X, covLap Ut X ≤ KU)
    (ψ : Config d 1 → ℝ) (hψ : IsSmoothTest ψ) :
    sourcePair F KF (fun X => ψ X ^ 2 * Real.exp (-Ut X)) ≤
      2 * ∫ X, Real.exp (-Ut X) * ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 +
        (2 * KF + KU) * ∫ X, Real.exp (-Ut X) * ψ X ^ 2 ∂configHaar d 1 := by
  have hZ := torusGroundZ_pos hUt
  set Z := torusGroundZ Ut with hZdef
  have hψ' : IsSmoothTest (torusGroundPsi Ut ψ) := isSmoothTest_torusGroundPsi hUt hψ
  have hrough := form_bound_rough hFm hF0 hF1 hσ _ hψ'
  have hsrc := torus_ground_source hUt hψ hUL
  have I1 : Integrable (fun X => ‖labeledGradient (torusGroundPsi Ut ψ) hψ' X‖ ^ 2)
      (configHaar d 1) := ((liftCont_norm_labeledGradient hψ').pow 2).integrable
  have l1 := (liftCont_norm_covGrad hψ').pow 2
  have l2 := ((LiftCont.const (1 / 4 : ℝ)).mul ((liftCont_norm_covGrad hUt).pow 2)).mul
    ((liftCont_of_isSmoothTest hψ').pow 2)
  have l3 := ((LiftCont.const (1 / 2 : ℝ)).mul
    ((LiftCont.const KU).sub (liftCont_covLap hUt))).mul ((liftCont_of_isSmoothTest hψ').pow 2)
  have I2 := ((l1.add l2).add l3).integrable
  have hle : ∫ X, ‖labeledGradient (torusGroundPsi Ut ψ) hψ' X‖ ^ 2 ∂configHaar d 1 ≤
      ∫ X, (‖covGrad (torusGroundPsi Ut ψ) X‖ ^ 2
        + 1 / 4 * ‖covGrad Ut X‖ ^ 2 * torusGroundPsi Ut ψ X ^ 2
        + 1 / 2 * (KU - covLap Ut X) * torusGroundPsi Ut ψ X ^ 2) ∂configHaar d 1 := by
    refine integral_mono I1 I2 fun X => ?_
    have h1 : 0 ≤ 1 / 4 * ‖covGrad Ut X‖ ^ 2 * torusGroundPsi Ut ψ X ^ 2 := by positivity
    have h2 : 0 ≤ 1 / 2 * (KU - covLap Ut X) * torusGroundPsi Ut ψ X ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith [hUL X])) (sq_nonneg _)
    show ‖covGrad (torusGroundPsi Ut ψ) X‖ ^ 2 ≤ _
    linarith
  have hle2 := hle.trans_eq hsrc
  have e1 : ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂torusGroundRef Ut =
      Z⁻¹ * ∫ X, Real.exp (-Ut X) * ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 := by
    rw [integral_torusGroundRef hUt, ← integral_const_mul]
    congr 1; funext X; ring
  have e2 : ∫ X, ψ X ^ 2 ∂torusGroundRef Ut =
      Z⁻¹ * ∫ X, Real.exp (-Ut X) * ψ X ^ 2 ∂configHaar d 1 := by
    rw [integral_torusGroundRef hUt, ← integral_const_mul]
    congr 1; funext X; ring
  have e3 : ∫ X, torusGroundPsi Ut ψ X ^ 2 ∂configHaar d 1 =
      Z⁻¹ * ∫ X, Real.exp (-Ut X) * ψ X ^ 2 ∂configHaar d 1 := by
    rw [← integral_const_mul]
    congr 1; funext X
    rw [torusGroundPsi_sq hUt]
    ring
  have e4 : sourcePair F KF (fun X => torusGroundPsi Ut ψ X ^ 2) =
      Z⁻¹ * sourcePair F KF (fun X => ψ X ^ 2 * Real.exp (-Ut X)) := by
    have h : (fun X => torusGroundPsi Ut ψ X ^ 2) =
        fun X => Z⁻¹ * (ψ X ^ 2 * Real.exp (-Ut X)) := by
      funext X
      rw [torusGroundPsi_sq hUt]
      ring
    rw [h, sourcePair_const_mul F KF Z⁻¹ (isSmoothTest_sq_mul_exp hψ hUt)]
  rw [e1, e2] at hle2
  rw [e3] at hrough
  have key : Z⁻¹ * sourcePair F KF (fun X => ψ X ^ 2 * Real.exp (-Ut X)) ≤
      Z⁻¹ * (2 * ∫ X, Real.exp (-Ut X) * ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 +
        (2 * KF + KU) * ∫ X, Real.exp (-Ut X) * ψ X ^ 2 ∂configHaar d 1) := by
    rw [← e4]
    refine hrough.trans ?_
    nlinarith [hle2]
  exact le_of_mul_le_mul_left key (inv_pos.mpr hZ)

theorem coulomb_source_fresh_nonneg {d : ℕ} {F : Torus d → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1) {KF KU : ℝ}
    (hσ : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) → 0 ≤ sourcePair F KF φ)
    {Ut : Config d 1 → ℝ} (hUt : IsSmoothTest Ut) (hU0 : ∀ X, 0 ≤ Ut X)
    (hUL : ∀ X, covLap Ut X ≤ KU)
    (ψ : Config d 1 → ℝ) (hψ : IsSmoothTest ψ) :
    sourcePair F KF (fun X => ψ X ^ 2 * Real.exp (-Ut X)) ≤
      2 * ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 +
        (2 * KF + KU) * ∫ X, ψ X ^ 2 ∂configHaar d 1 := by
  have h := coulomb_source_fresh hFm hF0 hF1 hσ hUt hUL ψ hψ
  refine h.trans ?_
  have hKF := sourceConst_nonneg hσ
  have hKU := covLapConst_nonneg hUt hUL
  have hE : LiftCont (fun X => Real.exp (-Ut X)) := liftCont_of_isSmoothTest (isSmoothTest_exp_neg hUt)
  have hg : LiftCont (fun X => ‖labeledGradient ψ hψ X‖ ^ 2) :=
    (liftCont_norm_labeledGradient hψ).pow 2
  have hq : LiftCont (fun X => ψ X ^ 2) := (liftCont_of_isSmoothTest hψ).pow 2
  have hexp1 : ∀ X, Real.exp (-Ut X) ≤ 1 := fun X => Real.exp_le_one_iff.mpr (by linarith [hU0 X])
  have h1 : ∫ X, Real.exp (-Ut X) * ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 ≤
      ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 := by
    refine integral_mono (hE.mul hg).integrable hg.integrable fun X => ?_
    exact mul_le_of_le_one_left (sq_nonneg _) (hexp1 X)
  have h2 : ∫ X, Real.exp (-Ut X) * ψ X ^ 2 ∂configHaar d 1 ≤
      ∫ X, ψ X ^ 2 ∂configHaar d 1 := by
    refine integral_mono (hE.mul hq).integrable hq.integrable fun X => ?_
    exact mul_le_of_le_one_left (sq_nonneg _) (hexp1 X)
  have h3 : 0 ≤ 2 * KF + KU := by linarith
  have := mul_le_mul_of_nonneg_left h2 h3
  linarith

end Source

end UniformLSI.Lib.Seeds

end
