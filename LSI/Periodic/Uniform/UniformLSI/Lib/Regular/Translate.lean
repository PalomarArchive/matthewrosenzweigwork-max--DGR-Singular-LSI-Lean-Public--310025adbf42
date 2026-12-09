module

public import Mathlib
public import UniformLSI.Lib.Regular.Defs
public import UniformLSI.Lib.CondPI.Main
public import UniformLSI.Lib.GlobalPI.KernelLap

/-!
# Translations and averaging of the source-form bound

Translation invariance of `labeledGradient`, `covLap` and `configHaar` on one-particle
configurations, and stability of `SourceForm` under averaging `x ↦ ∫ G(x - t) dλ(t)`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace UniformLSI.Lib.Regular

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.UpperLap

variable {d : ℕ}

/-! ### Translations of one-particle configurations -/

/-- Translation `X ↦ X + t` of a one-particle configuration. -/
def shiftC (t : Torus d) (X : Config d 1) : Config d 1 := fun k => X k + t

/-- A lift of the translation to the cover. -/
noncomputable def liftT (t : Torus d) : Cover d 1 := coverRep (fun _ : Fin 1 => t)

theorem coverProj_add {N : ℕ} (y y' : Cover d N) :
    coverProj (y + y') = coverProj y + coverProj y' := by
  funext i j
  simp only [coverProj, PiLp.add_apply, AddCircle.coe_add, Pi.add_apply]

theorem coverProj_add_liftT (y : Cover d 1) (t : Torus d) :
    coverProj (y + liftT t) = shiftC t (coverProj y) := by
  rw [coverProj_add, liftT, Calculus.coverProj_coverRep]
  rfl

theorem shift_comp_coverProj (f : Config d 1 → ℝ) (t : Torus d) :
    (f ∘ shiftC t) ∘ coverProj = (f ∘ coverProj) ∘ fun y => y + liftT t := by
  funext y
  simp only [Function.comp_apply, coverProj_add_liftT]

theorem isSmoothTest_shift {f : Config d 1 → ℝ} (hf : IsSmoothTest f) (t : Torus d) :
    IsSmoothTest (f ∘ shiftC t) := by
  unfold IsSmoothTest
  rw [shift_comp_coverProj]
  exact hf.comp (contDiff_id.add contDiff_const)

theorem labeledGradient_shift {f : Config d 1 → ℝ} (hf : IsSmoothTest f) (t : Torus d)
    (X : Config d 1) :
    labeledGradient (f ∘ shiftC t) (isSmoothTest_shift hf t) X =
      labeledGradient f hf (shiftC t X) := by
  unfold labeledGradient
  rw [shift_comp_coverProj]
  have h1 : gradient ((f ∘ coverProj) ∘ fun y => y + liftT t) (coverRep X) =
      gradient (f ∘ coverProj) (coverRep X + liftT t) := by
    unfold gradient
    congr 1
    exact fderiv_comp_add_right (liftT t)
  rw [h1]
  refine Calculus.gradient_comp_coverProj_eq f ?_
  rw [coverProj_add_liftT, Calculus.coverProj_coverRep, Calculus.coverProj_coverRep]

theorem laplacian_comp_add_right {N : ℕ} (u : Cover d N → ℝ) (a y : Cover d N) :
    Laplacian.laplacian (fun z => u (z + a)) y = Laplacian.laplacian u (y + a) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin N × Fin d) ℝ),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin N × Fin d) ℝ)]
  simp only [iteratedFDeriv_comp_add_right]

theorem laplacian_comp_coverProj_eq {N : ℕ} (F : Config d N → ℝ) {y y' : Cover d N}
    (h : coverProj y = coverProj y') :
    Laplacian.laplacian (F ∘ coverProj) y' = Laplacian.laplacian (F ∘ coverProj) y := by
  choose n hn using Calculus.exists_int_of_coverProj_eq h
  set v : Cover d N := y' - y with hv
  have hvint : ∀ c, ∃ m : ℤ, v c = m := fun c => ⟨n c, by simp [hv, hn c]⟩
  have hper : (fun z => (F ∘ coverProj) (z + v)) = F ∘ coverProj := by
    funext z
    simp only [Function.comp_apply, Calculus.coverProj_add_int z v hvint]
  have hy' : y' = y + v := by simp [hv]
  rw [hy', ← laplacian_comp_add_right, hper]

theorem covLap_shift (F : Config d 1 → ℝ) (t : Torus d) (X : Config d 1) :
    covLap (F ∘ shiftC t) X = covLap F (shiftC t X) := by
  unfold covLap
  rw [shift_comp_coverProj]
  show Laplacian.laplacian (fun y => (F ∘ coverProj) (y + liftT t)) (coverRep X) = _
  rw [laplacian_comp_add_right]
  refine laplacian_comp_coverProj_eq F ?_
  rw [coverProj_add_liftT, Calculus.coverProj_coverRep, Calculus.coverProj_coverRep]

theorem shiftC_eq_add (t : Torus d) (X : Config d 1) : shiftC t X = X + fun _ => t := rfl

theorem integral_shift (F : Config d 1 → ℝ) (t : Torus d) :
    ∫ X, F (shiftC t X) ∂configHaar d 1 = ∫ X, F X ∂configHaar d 1 := by
  have : (configHaar d 1).IsAddRightInvariant := by
    unfold configHaar; infer_instance
  simp only [shiftC_eq_add]
  exact integral_add_right_eq_self (μ := configHaar d 1) F (fun _ => t)


/-! ### Averaging the source-form bound over translates -/

theorem bddMeas_of_isSmoothTest {u : Config d 1 → ℝ} (hu : IsSmoothTest u) : BddMeas u :=
  BddMeas.of_liftCont (liftCont_of_isSmoothTest hu)

theorem isSmoothTest_sq {u : Config d 1 → ℝ} (hu : IsSmoothTest u) :
    IsSmoothTest (fun X => u X ^ 2) := by
  unfold IsSmoothTest
  exact hu.pow 2

section Conv

variable {G : Torus d → ℝ} (hGm : Measurable G) (hGi : Integrable G (torusHaar d))
include hGm hGi

theorem integrable_conv_prod (lam : Measure (Torus d)) [IsFiniteMeasure lam]
    {w : Config d 1 → ℝ} (hw : BddMeas w) :
    Integrable (fun p : Config d 1 × Torus d => G (p.1 0 - p.2) * w p.1)
      ((configHaar d 1).prod lam) := by
  obtain ⟨Cw, hCw0, hCw⟩ := exists_bound_bddMeas hw
  have hfm : Measurable (fun p : Config d 1 × Torus d => G (p.1 0 - p.2) * w p.1) :=
    (hGm.comp (((measurable_pi_apply 0).comp measurable_fst).sub measurable_snd)).mul
      (hw.1.comp measurable_fst)
  have hint : ∀ t : Torus d, Integrable (fun X : Config d 1 => G (X 0 - t) * w X)
      (configHaar d 1) := fun t =>
    (GlobalPI.integrable_comp_zero (hGi.comp_sub_right t)).mul_bdd hw.1.aestronglyMeasurable
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hCw X)
  rw [integrable_prod_iff' hfm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun t => hint t, ?_⟩
  refine Integrable.of_bound (hfm.norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
    (Cw * ∫ z, |G z| ∂torusHaar d) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc ∫ X, ‖G (X 0 - t) * w X‖ ∂configHaar d 1 ≤ ∫ X, Cw * |G (X 0 - t)| ∂configHaar d 1 := by
        refine integral_mono (hint t).norm
          ((GlobalPI.integrable_comp_zero (hGi.comp_sub_right t)).abs.const_mul Cw) fun X => ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hCw X) (abs_nonneg _)
    _ = Cw * ∫ z, |G z| ∂torusHaar d := by
        rw [integral_const_mul, CondPI.integral_config_one (fun z => |G (z - t)|),
          integral_sub_right_eq_self (fun z => |G z|) t]

theorem integral_conv_mul (lam : Measure (Torus d)) [IsFiniteMeasure lam]
    {w : Config d 1 → ℝ} (hw : BddMeas w) :
    ∫ X, (∫ t, G (X 0 - t) ∂lam) * w X ∂configHaar d 1 =
      ∫ t, ∫ X, G (X 0 - t) * w X ∂configHaar d 1 ∂lam := by
  rw [← integral_integral_swap (integrable_conv_prod hGm hGi lam hw)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  exact (integral_mul_const _ _).symm

end Conv

theorem integral_translate_mul (G : Torus d → ℝ) (w : Config d 1 → ℝ) (t : Torus d) :
    ∫ X, G (X 0 - t) * w X ∂configHaar d 1 = ∫ Y, G (Y 0) * w (shiftC t Y) ∂configHaar d 1 := by
  rw [← integral_shift (fun X => G (X 0 - t) * w X) t]
  simp only [shiftC, add_sub_cancel_right]

theorem sourceForm_mono {G : Torus d → ℝ} {M A θ C₀ M' A' C₀' : ℝ}
    (h : SourceForm G M A θ C₀) (hθ : 0 ≤ θ) (hM : M ≤ M') (hA : A ≤ A') (hC : C₀ ≤ C₀') :
    SourceForm G M' A' θ C₀' := by
  intro u hu
  have h1 := h u hu
  have hE : 0 ≤ ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂configHaar d 1 :=
    integral_nonneg fun _ => sq_nonneg _
  have hQ : 0 ≤ ∫ X, u X ^ 2 ∂configHaar d 1 := integral_nonneg fun _ => sq_nonneg _
  have := mul_le_mul_of_nonneg_right hA hE
  have := mul_le_mul_of_nonneg_right hC hQ
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM hQ) hθ
  nlinarith

/-- **Averaging.** The source-form bound passes to `x ↦ ∫ G(x - t) dλ(t)`. -/
theorem sourceForm_conv {G : Torus d → ℝ} (hGm : Measurable G) (hGi : Integrable G (torusHaar d))
    {M A θ C₀ : ℝ} (hF : SourceForm G M A θ C₀) (lam : Measure (Torus d)) [IsFiniteMeasure lam] :
    SourceForm (fun x => ∫ t, G (x - t) ∂lam) (lam.real Set.univ * M) (lam.real Set.univ * A) θ
      (lam.real Set.univ * C₀) := by
  intro u hu
  set m := lam.real Set.univ with hm
  have hu2 := isSmoothTest_sq hu
  have bu2 : BddMeas (fun X => u X ^ 2) := bddMeas_of_isSmoothTest hu2
  have bL : BddMeas (covLap (fun X => u X ^ 2)) := BddMeas.of_liftCont (liftCont_covLap hu2)
  set E := ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂configHaar d 1 with hE
  set Q := ∫ X, u X ^ 2 ∂configHaar d 1 with hQ
  have key : ∀ t : Torus d, ∫ X, G (X 0 - t) * u X ^ 2 ∂configHaar d 1 ≤
      A * E + θ * (M * Q - ∫ X, G (X 0 - t) * covLap (fun X => u X ^ 2) X ∂configHaar d 1) +
        C₀ * Q := by
    intro t
    have h := hF (u ∘ shiftC t) (isSmoothTest_shift hu t)
    rw [integral_translate_mul, integral_translate_mul]
    have e1 : ∫ X, ‖labeledGradient (u ∘ shiftC t) (isSmoothTest_shift hu t) X‖ ^ 2
        ∂configHaar d 1 = E := by
      simp_rw [labeledGradient_shift hu t]
      exact integral_shift (fun X => ‖labeledGradient u hu X‖ ^ 2) t
    have e2 : ∫ X, (u ∘ shiftC t) X ^ 2 ∂configHaar d 1 = Q :=
      integral_shift (fun X => u X ^ 2) t
    have e3 : ∀ Y, covLap (fun Y => (u ∘ shiftC t) Y ^ 2) Y =
        covLap (fun X => u X ^ 2) (shiftC t Y) := fun Y =>
      covLap_shift (fun X => u X ^ 2) t Y
    simp_rw [e3] at h
    rw [e1, e2] at h
    exact h
  have hI1 := (integrable_conv_prod hGm hGi lam bu2).integral_prod_right
  have hI2 := (integrable_conv_prod hGm hGi lam bL).integral_prod_right
  have hmain : ∫ X, (∫ t, G (X 0 - t) ∂lam) * u X ^ 2 ∂configHaar d 1 ≤
      m * (A * E + θ * M * Q + C₀ * Q) -
        θ * ∫ X, (∫ t, G (X 0 - t) ∂lam) * covLap (fun X => u X ^ 2) X ∂configHaar d 1 := by
    rw [integral_conv_mul hGm hGi lam bu2, integral_conv_mul hGm hGi lam bL]
    simp only at hI1 hI2
    have hg : Integrable (fun t => (A * E + θ * M * Q + C₀ * Q) -
        θ * ∫ X, G (X 0 - t) * covLap (fun X => u X ^ 2) X ∂configHaar d 1) lam :=
      (integrable_const _).sub (hI2.const_mul θ)
    have h2 := integral_mono hI1 hg fun t => by
        have := key t
        simp only
        linarith
    rw [integral_sub (integrable_const _) (hI2.const_mul θ), integral_const, integral_const_mul,
      smul_eq_mul] at h2
    exact h2
  show ∫ X, (∫ t, G (X 0 - t) ∂lam) * u X ^ 2 ∂configHaar d 1 ≤ _
  linarith

end UniformLSI.Lib.Regular

end
