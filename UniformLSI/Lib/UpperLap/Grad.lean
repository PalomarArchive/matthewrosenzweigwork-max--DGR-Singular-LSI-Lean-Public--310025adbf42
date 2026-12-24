module

public import Mathlib
public import UniformLSI.Lib.GroundState.Identity
public import UniformLSI.Lib.UpperLap.Cutoff

/-!
# Gradient bounds and the `|∇V|²` estimate on `{V ≲ T}`

* norms of gradients of products and of compositions with scalar functions;
* periodic integration by parts `m(W ΔV) = -m(∇W·∇V)` for smooth labeled `W, V`;
* the smooth replacement of the source step "test `-ΔV + L ≥ 0` against `T - min(V,T)`":
  testing against `T e^{-V/T}` gives `m(e^{-V/T} |∇V|²) ≤ L T` (for `L ≥ 0`).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace UniformLSI.Lib.UpperLap

open UniformLSI UniformLSI.Lib.GroundState

section Norms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_gradient_eq [CompleteSpace E] (f : E → ℝ) (y : E) : ‖gradient f y‖ = ‖fderiv ℝ f y‖ := by
  unfold gradient; exact LinearIsometryEquiv.norm_map _ _

theorem norm_fderiv_mul_le {a b : E → ℝ} {y : E} (ha : DifferentiableAt ℝ a y)
    (hb : DifferentiableAt ℝ b y) :
    ‖fderiv ℝ (fun z => a z * b z) y‖ ≤ |a y| * ‖fderiv ℝ b y‖ + |b y| * ‖fderiv ℝ a y‖ := by
  have h : HasFDerivAt (fun z => a z * b z) (a y • fderiv ℝ b y + b y • fderiv ℝ a y) y :=
    ha.hasFDerivAt.mul hb.hasFDerivAt
  rw [h.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

theorem norm_fderiv_comp_eq {Φ : ℝ → ℝ} {u : E → ℝ} {y : E} (hΦ : DifferentiableAt ℝ Φ (u y))
    (hu : DifferentiableAt ℝ u y) :
    ‖fderiv ℝ (fun z => Φ (u z)) y‖ = |deriv Φ (u y)| * ‖fderiv ℝ u y‖ := by
  have h : HasFDerivAt (fun z => Φ (u z)) (deriv Φ (u y) • fderiv ℝ u y) y :=
    hΦ.hasDerivAt.comp_hasFDerivAt y hu.hasFDerivAt
  rw [h.fderiv, norm_smul, Real.norm_eq_abs]

end Norms

variable {d N : ℕ}

theorem continuous_gradient_of_isSmoothTest {F : Config d N → ℝ} (hF : IsSmoothTest F) :
    Continuous (gradient (F ∘ coverProj)) :=
  (LinearIsometryEquiv.continuous _).comp (ContDiff.continuous_fderiv hF (by simp))

/-- **Periodic integration by parts** against the cover Laplacian. -/
theorem integral_mul_covLap {W V : Config d N → ℝ} (hW : IsSmoothTest W) (hV : IsSmoothTest V) :
    ∫ X, W X * covLap V X ∂configHaar d N =
      -∫ X, ∑ c, fderiv ℝ (W ∘ coverProj) (coverRep X) (EuclideanSpace.single c 1) *
          fderiv ℝ (V ∘ coverProj) (coverRep X) (EuclideanSpace.single c 1) ∂configHaar d N := by
  set w := W ∘ coverProj with hw
  set v := V ∘ coverProj with hv
  have hws : ContDiff ℝ ∞ w := hW
  have hvs : ContDiff ℝ ∞ v := hV
  have hv2 : ContDiff ℝ 1 (fderiv ℝ v) := (contDiff_infty_iff_fderiv.1 hvs).2.of_le
    (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  have hw1 : ContDiff ℝ 1 w := hws.of_le
    (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  have hv1 : ContDiff ℝ 1 v := hvs.of_le
    (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  set e : Fin N × Fin d → Cover d N := fun c => EuclideanSpace.single c 1 with he
  set K : Fin N × Fin d → Cover d N → ℝ := fun c y => w y * fderiv ℝ v y (e c) with hKdef
  have hK1 : ∀ c, ContDiff ℝ 1 (K c) := fun c => hw1.mul (hv2.clm_apply contDiff_const)
  set H : Fin N × Fin d → Config d N → ℝ := fun c X => W X * (covGrad V X) c with hHdef
  have hKH : ∀ c, K c = H c ∘ coverProj := fun c => by
    funext y
    simp only [hKdef, hHdef, Function.comp_apply, covGrad]
    rw [Calculus.gradient_comp_coverProj_eq V (y := y) (y' := coverRep (coverProj y))
      (by rw [Calculus.coverProj_coverRep]), Poincare.gradient_apply]
    rfl
  have hIBP : ∀ c, ∫ X, fderiv ℝ (K c) (coverRep X) (e c) ∂configHaar d N = 0 := fun c => by
    rw [hKH c]
    exact integral_fderiv_comp_coverProj_eq_zero (H c) (hKH c ▸ hK1 c) c
  have hKd : ∀ c y, fderiv ℝ (K c) y (e c) =
      fderiv ℝ w y (e c) * fderiv ℝ v y (e c) + w y * fderiv ℝ (fderiv ℝ v) y (e c) (e c) := by
    intro c y
    have hwd : DifferentiableAt ℝ w y := hw1.differentiable one_ne_zero y
    have hvd : DifferentiableAt ℝ (fun z => fderiv ℝ v z (e c)) y :=
      (hv2.differentiable one_ne_zero y).clm_apply (differentiableAt_const _)
    simp only [hKdef]
    have h : HasFDerivAt (fun z => w z * fderiv ℝ v z (e c))
        (w y • fderiv ℝ (fun z => fderiv ℝ v z (e c)) y +
          fderiv ℝ v y (e c) • fderiv ℝ w y) y := hwd.hasFDerivAt.mul hvd.hasFDerivAt
    rw [h.fderiv, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      fderiv_fderiv_apply_eq (hv2.differentiable one_ne_zero y)]
    ring
  have hpt : ∀ X, W X * covLap V X = ∑ c, fderiv ℝ (K c) (coverRep X) (e c) -
      ∑ c, fderiv ℝ w (coverRep X) (e c) * fderiv ℝ v (coverRep X) (e c) := by
    intro X
    have hWX : W X = w (coverRep X) := by simp [hw, Calculus.coverProj_coverRep]
    simp only [hKd, covLap, laplacian_eq_sum_fderiv, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hWX]
    ring
  have hI1 : ∀ c, Integrable (fun X => fderiv ℝ (K c) (coverRep X) (e c)) (configHaar d N) :=
    fun c => integrable_comp_coverRep _ (continuous_fderiv_apply (hK1 c) _)
  have hI2 : Integrable (fun X => ∑ c, fderiv ℝ w (coverRep X) (e c) *
      fderiv ℝ v (coverRep X) (e c)) (configHaar d N) :=
    integrable_comp_coverRep (fun y => ∑ c, fderiv ℝ w y (e c) * fderiv ℝ v y (e c))
      (continuous_finsetSum _ fun c _ =>
        (continuous_fderiv_apply hw1 _).mul (continuous_fderiv_apply hv1 _))
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_sub (integrable_finsetSum _ fun c _ => hI1 c) hI2,
    integral_finsetSum _ fun c _ => hI1 c, Finset.sum_eq_zero fun c _ => hIBP c, zero_sub]

/-- Smooth version of `∫_{V<T} |∇V|² ≤ L T`: `m(e^{-V/T} |∇V|²) ≤ L T`. -/
theorem integral_exp_mul_norm_sq_covGrad_le {V : Config d N → ℝ} (hV : IsSmoothTest V)
    (hV0 : ∀ X, 0 ≤ V X) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ X, covLap V X ≤ L) {T : ℝ} (hT : 0 < T) :
    ∫ X, Real.exp (-(T⁻¹ * V X)) * ‖covGrad V X‖ ^ 2 ∂configHaar d N ≤ L * T := by
  set v := V ∘ coverProj with hv
  have hvs : ContDiff ℝ ∞ v := hV
  have hvd : Differentiable ℝ v := hvs.differentiable (by simp)
  set W : Config d N → ℝ := fun X => T * Real.exp (-(T⁻¹ * V X)) with hWdef
  have hW : IsSmoothTest W := by
    unfold IsSmoothTest
    exact contDiff_const.mul ((contDiff_const.mul hV).neg.exp)
  have hWv : ∀ X, V X = v (coverRep X) := fun X => by simp [hv, Calculus.coverProj_coverRep]
  have hDW : ∀ y (u : Cover d N), fderiv ℝ (W ∘ coverProj) y u =
      -(Real.exp (-(T⁻¹ * v y)) * fderiv ℝ v y u) := by
    intro y u
    have h := (((hvd y).hasFDerivAt.const_mul T⁻¹).neg.exp).const_mul T
    have h' : HasFDerivAt (W ∘ coverProj) _ y := h
    rw [h'.fderiv]
    simp only [Pi.neg_apply, _root_.smul_apply, _root_.neg_apply,
      smul_eq_mul]
    field_simp
  have hIBP := integral_mul_covLap hW hV
  have hsum : ∀ X, ∑ c, fderiv ℝ (W ∘ coverProj) (coverRep X) (EuclideanSpace.single c 1) *
      fderiv ℝ (V ∘ coverProj) (coverRep X) (EuclideanSpace.single c 1) =
      -(Real.exp (-(T⁻¹ * V X)) * ‖covGrad V X‖ ^ 2) := by
    intro X
    simp only [hDW, covGrad, norm_sq_gradient_eq_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      hWv X]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp only [hsum, integral_neg, neg_neg] at hIBP
  rw [← hIBP]
  have hWb : Integrable W (configHaar d N) := by
    have := integrable_comp_coverRep (fun y => T * Real.exp (-(T⁻¹ * v y)))
      (by fun_prop : Continuous fun y => T * Real.exp (-(T⁻¹ * v y)))
    refine this.congr (Filter.Eventually.of_forall fun X => ?_)
    simp only [hWdef, hWv X]
  have hlapc : Continuous fun y => Laplacian.laplacian v y := by
    have : (fun y => Laplacian.laplacian v y) = fun y =>
        ∑ c, fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single c 1)
          (EuclideanSpace.single c 1) := funext fun y => laplacian_eq_sum_fderiv _ y
    rw [this]
    have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ v)) :=
      (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hvs).2).2
    exact continuous_finsetSum _ fun c _ =>
      (h2.continuous.clm_apply continuous_const).clm_apply continuous_const
  have hWL : Integrable (fun X => W X * covLap V X) (configHaar d N) := by
    have := integrable_comp_coverRep (fun y => T * Real.exp (-(T⁻¹ * v y)) *
      Laplacian.laplacian v y) ((by fun_prop : Continuous fun y => T * Real.exp (-(T⁻¹ * v y))).mul
        hlapc)
    refine this.congr (Filter.Eventually.of_forall fun X => ?_)
    simp only [hWdef, hWv X, covLap, hv]
  calc ∫ X, W X * covLap V X ∂configHaar d N ≤ ∫ X, W X * L ∂configHaar d N :=
        integral_mono hWL (hWb.mul_const L) fun X =>
          mul_le_mul_of_nonneg_left (hL X) (by positivity)
    _ = L * ∫ X, W X ∂configHaar d N := by rw [integral_mul_const]; ring
    _ ≤ L * T := by
        refine mul_le_mul_of_nonneg_left ?_ hL0
        calc ∫ X, W X ∂configHaar d N ≤ ∫ _X, T ∂configHaar d N :=
              integral_mono hWb (integrable_const T) fun X => by
                simp only [hWdef]
                have : Real.exp (-(T⁻¹ * V X)) ≤ 1 := by
                  rw [Real.exp_le_one_iff, neg_nonpos]
                  exact mul_nonneg (inv_nonneg.2 hT.le) (hV0 X)
                nlinarith [Real.exp_pos (-(T⁻¹ * V X))]
          _ = T := by simp

end UniformLSI.Lib.UpperLap

end
