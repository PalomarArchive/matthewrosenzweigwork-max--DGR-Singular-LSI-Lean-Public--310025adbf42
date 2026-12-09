module

public import Mathlib
public import UniformLSI.Lib.Seeds.Defs
public import UniformLSI.Lib.UpperLap.Grad
public import UniformLSI.Lib.UpperLap.Lift

/-!
# The smooth form bound for a positive source

For smooth `f` with `0 ≤ f ≤ 1` and `Δf ≤ K` and smooth `χ`:
`K ∫ χ² - ∫ f Δ(χ²) ≤ 2 ∫ |∇χ|² + 2 K ∫ χ²`.  The proof is the ground-state transform with the
positive function `1 + f`: `∫ (χ²/(1+f)) (-Δf) ≤ ∫ |∇χ|²`, then `σ = K - Δf ≥ 0` and `1 + f ≤ 2`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace UniformLSI.Lib.Seeds

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.UpperLap

section Smooth

variable {d N : ℕ}

theorem fderiv_sq_mul_inv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ f : E → ℝ} {y : E} (hχ : DifferentiableAt ℝ χ y) (hf : DifferentiableAt ℝ f y)
    (hpos : 1 + f y ≠ 0) (v : E) :
    fderiv ℝ (fun z => χ z ^ 2 * (1 + f z)⁻¹) y v =
      2 * χ y * fderiv ℝ χ y v * (1 + f y)⁻¹ +
        χ y ^ 2 * (-(fderiv ℝ f y v) * ((1 + f y)⁻¹) ^ 2) := by
  have h1 : HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-1 / (1 + f y) ^ 2) (f y) := by
    have h0 : HasDerivAt (fun t : ℝ => 1 + t) 1 (f y) := (hasDerivAt_id' (f y)).const_add 1
    exact h0.inv hpos
  have hk : HasFDerivAt (fun z => (1 + f z)⁻¹) ((-1 / (1 + f y) ^ 2) • fderiv ℝ f y) y :=
    h1.comp_hasFDerivAt y hf.hasFDerivAt
  have hkd : DifferentiableAt ℝ (fun z => (1 + f z)⁻¹) y := hk.differentiableAt
  have := fderiv_sq_mul_apply (φ := χ) (k := fun z => (1 + f z)⁻¹) hχ hkd v
  rw [this, hk.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  have hne : (1 + f y) ≠ 0 := hpos
  field_simp

theorem contDiff_one_of_infty {g : Cover d N → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ 1 g :=
  hg.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))

/-- Symmetry of the periodic Dirichlet form. -/
theorem integral_mul_covLap_swap {W V : Config d N → ℝ} (hW : IsSmoothTest W)
    (hV : IsSmoothTest V) :
    ∫ X, W X * covLap V X ∂configHaar d N = ∫ X, V X * covLap W X ∂configHaar d N := by
  rw [integral_mul_covLap hW hV, integral_mul_covLap hV hW]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

theorem isSmoothTest_sq {χ : Config d N → ℝ} (hχ : IsSmoothTest χ) :
    IsSmoothTest (fun X => χ X ^ 2) := by
  unfold IsSmoothTest at hχ ⊢
  exact hχ.pow 2

theorem isSmoothTest_sq_mul_inv {f χ : Config d N → ℝ} (hf : IsSmoothTest f)
    (hχ : IsSmoothTest χ) (hf0 : ∀ X, 0 ≤ f X) :
    IsSmoothTest (fun X => χ X ^ 2 * (1 + f X)⁻¹) := by
  unfold IsSmoothTest at hf hχ ⊢
  refine (hχ.pow 2).mul (ContDiff.inv (contDiff_const.add hf) fun y => ?_)
  have := hf0 (coverProj y)
  exact (by linarith : (0 : ℝ) < 1 + f (coverProj y)).ne'

/-- `-∫ (χ²/(1+f)) Δf ≤ ∫ |∇χ|²`. -/
theorem neg_integral_mul_covLap_le {f χ : Config d N → ℝ} (hf : IsSmoothTest f)
    (hχ : IsSmoothTest χ) (hf0 : ∀ X, 0 ≤ f X) :
    -∫ X, χ X ^ 2 * (1 + f X)⁻¹ * covLap f X ∂configHaar d N ≤
      ∫ X, ‖labeledGradient χ hχ X‖ ^ 2 ∂configHaar d N := by
  have hHs := isSmoothTest_sq_mul_inv hf hχ hf0
  have e := integral_mul_covLap hHs hf
  rw [e, neg_neg]
  have hχs : ContDiff ℝ ∞ (χ ∘ coverProj) := hχ
  have hfs : ContDiff ℝ ∞ (f ∘ coverProj) := hf
  have hHs' : ContDiff ℝ ∞ ((fun X => χ X ^ 2 * (1 + f X)⁻¹) ∘ coverProj) := hHs
  have hI1 : Integrable (fun X : Config d N => ∑ c : Fin N × Fin d,
      fderiv ℝ ((fun X => χ X ^ 2 * (1 + f X)⁻¹) ∘ coverProj) (coverRep X) (EuclideanSpace.single c 1) *
        fderiv ℝ (f ∘ coverProj) (coverRep X) (EuclideanSpace.single c 1)) (configHaar d N) :=
    integrable_comp_coverRep (fun y => ∑ c : Fin N × Fin d,
      fderiv ℝ ((fun X => χ X ^ 2 * (1 + f X)⁻¹) ∘ coverProj) y (EuclideanSpace.single c 1) *
        fderiv ℝ (f ∘ coverProj) y (EuclideanSpace.single c 1))
      (continuous_finsetSum _ fun c _ =>
        (continuous_fderiv_apply (contDiff_one_of_infty hHs') _).mul
          (continuous_fderiv_apply (contDiff_one_of_infty hfs) _))
  have hI2 : Integrable (fun X : Config d N => ‖labeledGradient χ hχ X‖ ^ 2) (configHaar d N) :=
    integrable_comp_coverRep (fun y => ‖gradient (χ ∘ coverProj) y‖ ^ 2)
      ((continuous_gradient_of_isSmoothTest hχ).norm.pow 2)
  refine integral_mono hI1 hI2 fun X => ?_
  have hnorm : ‖labeledGradient χ hχ X‖ ^ 2 =
      ∑ c : Fin N × Fin d, (fderiv ℝ (χ ∘ coverProj) (coverRep X) (EuclideanSpace.single c 1)) ^ 2 :=
    norm_sq_gradient_eq_sum (χ ∘ coverProj) (coverRep X)
  rw [hnorm]
  refine Finset.sum_le_sum fun c _ => ?_
  have hχd : DifferentiableAt ℝ (χ ∘ coverProj) (coverRep X) :=
    (hχs.differentiable (by simp)) _
  have hfd : DifferentiableAt ℝ (f ∘ coverProj) (coverRep X) :=
    (hfs.differentiable (by simp)) _
  have hpos : 1 + (f ∘ coverProj) (coverRep X) ≠ 0 := by
    have := hf0 (coverProj (coverRep X))
    exact (by linarith : (0 : ℝ) < 1 + f (coverProj (coverRep X))).ne'
  have hH : fderiv ℝ ((fun X => χ X ^ 2 * (1 + f X)⁻¹) ∘ coverProj) (coverRep X)
        (EuclideanSpace.single c 1) =
      2 * (χ ∘ coverProj) (coverRep X) * fderiv ℝ (χ ∘ coverProj) (coverRep X)
          (EuclideanSpace.single c 1) * (1 + (f ∘ coverProj) (coverRep X))⁻¹ +
        (χ ∘ coverProj) (coverRep X) ^ 2 *
          (-(fderiv ℝ (f ∘ coverProj) (coverRep X) (EuclideanSpace.single c 1)) *
            ((1 + (f ∘ coverProj) (coverRep X))⁻¹) ^ 2) :=
    fderiv_sq_mul_inv_apply (χ := χ ∘ coverProj) (f := f ∘ coverProj) hχd hfd hpos _
  rw [hH]
  set a := fderiv ℝ (χ ∘ coverProj) (coverRep X) (EuclideanSpace.single c 1)
  set b := fderiv ℝ (f ∘ coverProj) (coverRep X) (EuclideanSpace.single c 1)
  set u := (χ ∘ coverProj) (coverRep X)
  set s := (1 + (f ∘ coverProj) (coverRep X))⁻¹
  nlinarith [sq_nonneg (a - u * b * s)]

theorem form_bound_smooth {f χ : Config d N → ℝ} (hf : IsSmoothTest f) (hχ : IsSmoothTest χ)
    (hf0 : ∀ X, 0 ≤ f X) (hf1 : ∀ X, f X ≤ 1) {KF : ℝ} (hKF : 0 ≤ KF)
    (hL : ∀ X, covLap f X ≤ KF) :
    KF * ∫ X, χ X ^ 2 ∂configHaar d N - ∫ X, f X * covLap (fun X => χ X ^ 2) X ∂configHaar d N ≤
      2 * ∫ X, ‖labeledGradient χ hχ X‖ ^ 2 ∂configHaar d N +
        2 * KF * ∫ X, χ X ^ 2 ∂configHaar d N := by
  have hS2 := isSmoothTest_sq hχ
  have hHs := isSmoothTest_sq_mul_inv hf hχ hf0
  have hswap := integral_mul_covLap_swap hf hS2
  have I_χ2 : Integrable (fun X => χ X ^ 2) (configHaar d N) :=
    (liftCont_of_isSmoothTest hS2).integrable
  have I_χ2lap : Integrable (fun X => χ X ^ 2 * covLap f X) (configHaar d N) :=
    ((liftCont_of_isSmoothTest hS2).mul (liftCont_covLap hf)).integrable
  have I_H : Integrable (fun X => χ X ^ 2 * (1 + f X)⁻¹) (configHaar d N) :=
    (liftCont_of_isSmoothTest hHs).integrable
  have I_Hlap : Integrable (fun X => χ X ^ 2 * (1 + f X)⁻¹ * covLap f X) (configHaar d N) :=
    ((liftCont_of_isSmoothTest hHs).mul (liftCont_covLap hf)).integrable
  have I_σ : Integrable (fun X => χ X ^ 2 * (KF - covLap f X)) (configHaar d N) :=
    ((liftCont_of_isSmoothTest hS2).mul ((LiftCont.const KF).sub (liftCont_covLap hf))).integrable
  have I_Hσ : Integrable (fun X => χ X ^ 2 * (1 + f X)⁻¹ * (KF - covLap f X)) (configHaar d N) :=
    ((liftCont_of_isSmoothTest hHs).mul ((LiftCont.const KF).sub (liftCont_covLap hf))).integrable
  have I_grad : Integrable (fun X => ‖labeledGradient χ hχ X‖ ^ 2) (configHaar d N) :=
    ((liftCont_norm_labeledGradient hχ).pow 2).integrable
  have hA : KF * ∫ X, χ X ^ 2 ∂configHaar d N -
      ∫ X, f X * covLap (fun X => χ X ^ 2) X ∂configHaar d N =
      ∫ X, χ X ^ 2 * (KF - covLap f X) ∂configHaar d N := by
    rw [hswap]
    simp_rw [mul_sub]
    rw [integral_sub (I_χ2.mul_const KF) I_χ2lap, integral_mul_const]
    ring
  have hB : ∫ X, χ X ^ 2 * (KF - covLap f X) ∂configHaar d N ≤
      2 * ∫ X, χ X ^ 2 * (1 + f X)⁻¹ * (KF - covLap f X) ∂configHaar d N := by
    rw [← integral_const_mul]
    refine integral_mono I_σ (I_Hσ.const_mul 2) fun X => ?_
    have hnn : 0 ≤ χ X ^ 2 * (KF - covLap f X) :=
      mul_nonneg (sq_nonneg _) (by linarith [hL X])
    have hpos : 0 < 1 + f X := by linarith [hf0 X]
    have h2 : 1 ≤ 2 * (1 + f X)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      linarith [hf1 X]
    calc χ X ^ 2 * (KF - covLap f X) = χ X ^ 2 * (KF - covLap f X) * 1 := (mul_one _).symm
      _ ≤ χ X ^ 2 * (KF - covLap f X) * (2 * (1 + f X)⁻¹) := mul_le_mul_of_nonneg_left h2 hnn
      _ = 2 * (χ X ^ 2 * (1 + f X)⁻¹ * (KF - covLap f X)) := by ring
  have hC : ∫ X, χ X ^ 2 * (1 + f X)⁻¹ * (KF - covLap f X) ∂configHaar d N =
      KF * ∫ X, χ X ^ 2 * (1 + f X)⁻¹ ∂configHaar d N -
        ∫ X, χ X ^ 2 * (1 + f X)⁻¹ * covLap f X ∂configHaar d N := by
    simp_rw [mul_sub]
    rw [integral_sub (I_H.mul_const KF) I_Hlap, integral_mul_const]
    ring
  have hD : ∫ X, χ X ^ 2 * (1 + f X)⁻¹ ∂configHaar d N ≤ ∫ X, χ X ^ 2 ∂configHaar d N := by
    refine integral_mono I_H I_χ2 fun X => ?_
    have h1 : (1 + f X)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hf0 X])
    calc χ X ^ 2 * (1 + f X)⁻¹ ≤ χ X ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = χ X ^ 2 := mul_one _
  have hE := neg_integral_mul_covLap_le hf hχ hf0
  have hKH := mul_le_mul_of_nonneg_left hD hKF
  rw [hA]
  linarith

end Smooth

end UniformLSI.Lib.Seeds

end
