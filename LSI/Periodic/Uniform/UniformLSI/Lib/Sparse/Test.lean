module

public import Mathlib
public import UniformLSI.Lib.Sparse.Cutoff
public import UniformLSI.Lib.Sparse.Annulus
public import UniformLSI.Lib.UpperLap.Grad
public import UniformLSI.Lib.GlobalPI.Slice
public import UniformLSI.Lib.SmoothTransfer.Weights

/-!
# The test function of `prop:sparse-jumps`

`v(X, Y) = ℓ χ_ℓ(x_i - x_j) ψ(X) (f(X) - f(X^{i→Y}))`: smooth along the two-label fibres,
vanishing off the cutoff support, and with fibre gradient bounded by
`C (g² + ℓ² (|∇_i f(X)|² + |∇_j f(X)|² + |∇_j f(Y)|²))` on that support.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.PosSplit
  UniformLSI.Lib.UpperLap UniformLSI.Lib.GlobalPI UniformLSI.Lib.ReplGap

noncomputable section

variable {d N m : ℕ}

/-! ### Calculus on the cover -/

theorem norm_posE_le (y : Cover d m) (k : Fin m) : ‖posE y k‖ ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ p, ‖posE y k p‖ ^ 2 = ∑ p, ‖y (k, p)‖ ^ 2 := rfl
    _ ≤ ∑ kp : Fin m × Fin d, ‖y kp‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun k' => ∑ p, ‖y (k', p)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)

theorem norm_posL_le (k : Fin m) : ‖(posL k : Cover d m →L[ℝ] Eucl d)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul, posL_apply]; exact norm_posE_le y k

theorem norm_posL_sub_le (k k' : Fin m) :
    ‖(posL k - posL k' : Cover d m →L[ℝ] Eucl d)‖ ≤ 2 := by
  have := norm_sub_le (posL k : Cover d m →L[ℝ] Eucl d) (posL k')
  linarith [norm_posL_le (d := d) k, norm_posL_le (d := d) k']

theorem coverProj_eq_liftE_posL (y : Cover d m) (k : Fin m) :
    coverProj y k = liftE d (posL k y) := (liftE_posE' y k).symm

theorem eval_comp_coverProj (G : Torus d → ℝ) (k : Fin m) :
    (fun u : Config d m => G (u k)) ∘ coverProj = chartFn G ∘ posL k := by
  funext y
  simp only [Function.comp_apply, chartFn, coverProj_eq_liftE_posL]

theorem diff_comp_coverProj (G : Torus d → ℝ) (k k' : Fin m) :
    (fun u : Config d m => G (u k - u k')) ∘ coverProj =
      chartFn G ∘ (posL k - posL k' : Cover d m →L[ℝ] Eucl d) := by
  funext y
  simp only [Function.comp_apply, chartFn, coverProj_eq_liftE_posL]
  rfl

theorem isSmoothTest_eval {G : Torus d → ℝ} (hG : ContDiff ℝ ∞ (chartFn G)) (k : Fin m) :
    IsSmoothTest fun u : Config d m => G (u k) := by
  unfold IsSmoothTest
  rw [eval_comp_coverProj]
  exact hG.comp (posL k).contDiff

theorem isSmoothTest_diff {G : Torus d → ℝ} (hG : ContDiff ℝ ∞ (chartFn G)) (k k' : Fin m) :
    IsSmoothTest fun u : Config d m => G (u k - u k') := by
  unfold IsSmoothTest
  rw [diff_comp_coverProj]
  exact hG.comp (posL k - posL k' : Cover d m →L[ℝ] Eucl d).contDiff

theorem fderiv_eval {G : Torus d → ℝ} (hG : ContDiff ℝ ∞ (chartFn G)) (k : Fin m)
    (y : Cover d m) :
    fderiv ℝ ((fun u : Config d m => G (u k)) ∘ coverProj) y =
      (fderiv ℝ (chartFn G) (posL k y)).comp (posL k) := by
  rw [eval_comp_coverProj]
  exact ((hG.differentiable (by simp) _).hasFDerivAt.comp y (posL k).hasFDerivAt).fderiv

theorem fderiv_diff {G : Torus d → ℝ} (hG : ContDiff ℝ ∞ (chartFn G)) (k k' : Fin m)
    (y : Cover d m) :
    fderiv ℝ ((fun u : Config d m => G (u k - u k')) ∘ coverProj) y =
      (fderiv ℝ (chartFn G) ((posL k - posL k' : Cover d m →L[ℝ] Eucl d) y)).comp
        (posL k - posL k') := by
  rw [diff_comp_coverProj]
  exact ((hG.differentiable (by simp) _).hasFDerivAt.comp y
    (posL k - posL k' : Cover d m →L[ℝ] Eucl d).hasFDerivAt).fderiv

theorem norm_fderiv_mul3_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A P g : E → ℝ} {y : E} (hA : DifferentiableAt ℝ A y) (hP : DifferentiableAt ℝ P y)
    (hg : DifferentiableAt ℝ g y) (c : ℝ) :
    ‖fderiv ℝ (fun z => c * A z * P z * g z) y‖ ≤
      |c| * (‖fderiv ℝ A y‖ * |P y| * |g y| + |A y| * ‖fderiv ℝ P y‖ * |g y| +
        |A y| * |P y| * ‖fderiv ℝ g y‖) := by
  have h : HasFDerivAt (fun z => c * A z * P z * g z) ((c * A y * P y) • fderiv ℝ g y +
      g y • ((c * A y) • fderiv ℝ P y + P y • (c • fderiv ℝ A y))) y :=
    ((hA.hasFDerivAt.const_mul c).mul hP.hasFDerivAt).mul hg.hasFDerivAt
  rw [h.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h2 := norm_add_le ((c * A y) • fderiv ℝ P y) (P y • (c • fderiv ℝ A y))
  rw [norm_smul, norm_smul, norm_smul] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (g y))
  refine (add_le_add_right h3 _).trans (le_of_eq ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  ring

theorem norm_labeledGradient_eq {F : Config d m → ℝ} (hF : IsSmoothTest F) (u : Config d m) :
    ‖labeledGradient F hF u‖ = ‖fderiv ℝ (F ∘ coverProj) (coverRep u)‖ := by
  unfold labeledGradient
  exact norm_gradient_eq _ _

/-! ### The one-label substitution `X^{i→z}` with `x_j` free -/

/-- `j ↦ 1`, the rest frozen. -/
def σj {N : ℕ} (j : Fin N) : Fin N → Option (Fin 2) := fun k => if k = j then some 1 else none

theorem subst_σj (X : Config d N) {i j : Fin N} (hij : i ≠ j) (z : Torus d) (u : Config d 2) :
    subst (Function.update X i z) (σj j) u = Function.update (pairUpd X i j u) i z := by
  funext k
  simp only [subst, σj, pairUpd, Function.update_apply]
  by_cases hkj : k = j
  · subst hkj
    simp [Ne.symm hij]
  · by_cases hki : k = i
    · subst hki; simp [hkj]
    · simp [hkj, hki]

theorem norm_labeledGradient_σj {f : Config d N → ℝ} (hf : IsSmoothTest f) (X : Config d N)
    (j : Fin N) (u : Config d 2) :
    ‖labeledGradient (fun u => f (subst X (σj j) u)) (isSmoothTest_comp_subst hf X _) u‖ ^ 2 =
      blk (labeledGradient f hf (subst X (σj j) u)) j := by
  rw [norm_labeledGradient_sq_two]
  have h0 : ∀ p, gradEntry (fun u => f (subst X (σj j) u)) u (0, p) = 0 := fun p =>
    gradEntry_comp_subst_of_none hf X _ u (fun k' => by
      simp only [σj]; split_ifs <;> simp) p
  have h1 : ∀ p, gradEntry (fun u => f (subst X (σj j) u)) u (1, p) =
      gradEntry f (subst X (σj j) u) (j, p) := fun p =>
    gradEntry_comp_subst_of_unique hf X _ u (k := j) (by simp [σj])
      (fun k' hk' => by simp only [σj] at hk'; split_ifs at hk' with h; exact h) p
  simp only [h0, h1, gradEntry_eq_labeledGradient hf, blk]
  simp

/-! ### The test -/

/-- `v(X, Y) = ℓ χ_ℓ(x_i - x_j) ψ(X) (f(X) - f(X^{i→Y}))`. -/
def testV (f : Config d N → ℝ) (i j : Fin N) (b : ℕ) (ℓ : ℝ) (X : Config d N)
    (Y : Config d 1) : ℝ :=
  ℓ * chiR ℓ (X i - X j) * psiF X i j b ℓ (X i) * (f X - f (Function.update X i (Y 0)))

/-- The test along the two-label fibre through `X`, at `z = Y 0`. -/
def fibF (f : Config d N → ℝ) (X : Config d N) (i j : Fin N) (b : ℕ) (ℓ : ℝ) (z : Torus d)
    (u : Config d 2) : ℝ :=
  ℓ * chiR ℓ (u 0 - u 1) * psiF X i j b ℓ (u 0) *
    (f (pairUpd X i j u) - f (subst (Function.update X i z) (σj j) u))

variable {f : Config d N → ℝ} {i j : Fin N} {b : ℕ} {ℓ : ℝ}

theorem testV_pairUpd (hij : i ≠ j) (X : Config d N) (u : Config d 2) (Y : Config d 1) :
    testV f i j b ℓ (pairUpd X i j u) Y = fibF f X i j b ℓ (Y 0) u := by
  unfold testV fibF
  rw [pairUpd_apply_left X hij, pairUpd_apply_right, psiF_pairUpd, subst_σj X hij]

theorem isSmoothTest_fibF (hℓ : 0 < ℓ) (hf : IsSmoothTest f) (X : Config d N) (i j : Fin N)
    (b : ℕ) (z : Torus d) : IsSmoothTest (fibF f X i j b ℓ z) := by
  have h1 := isSmoothTest_diff (contDiff_chiR (d := d) hℓ) (0 : Fin 2) 1
  have h2 := isSmoothTest_eval (contDiff_psiF hℓ X i j b) (0 : Fin 2)
  have h3 := isSmoothTest_pairUpd hf X i j
  have h4 := isSmoothTest_comp_subst hf (Function.update X i z) (σj j)
  unfold IsSmoothTest at h1 h2 h3 h4 ⊢
  exact ((contDiff_const.mul h1).mul h2).mul (h3.sub h4)

theorem isSmoothTest_testV (hℓ : 0 < ℓ) (hf : IsSmoothTest f) (hij : i ≠ j) :
    ∀ X Y, IsSmoothTest fun u : Config d 2 => testV f i j b ℓ (pairUpd X i j u) Y := by
  intro X Y
  have e : (fun u : Config d 2 => testV f i j b ℓ (pairUpd X i j u) Y) =
      fibF f X i j b ℓ (Y 0) := funext fun u => testV_pairUpd hij X u Y
  rw [e]
  exact isSmoothTest_fibF hℓ hf X i j b (Y 0)

theorem vec_eval_zero (X : Config d N) (i j : Fin N) : (![X i, X j] : Config d 2) 0 = X i := rfl

theorem vec_eval_one (X : Config d N) (i j : Fin N) : (![X i, X j] : Config d 2) 1 = X j := rfl

theorem subst_σj_self (X : Config d N) (hij : i ≠ j) (z : Torus d) :
    subst (Function.update X i z) (σj j) ![X i, X j] = Function.update X i z := by
  rw [subst_σj X hij, pairUpd_self X hij]

open Classical in
/-- The fibre gradient of the test at the base point. -/
theorem norm_grad_fibF_le (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 1 / 2) (hf : IsSmoothTest f) (hij : i ≠ j)
    (X : Config d N) (z : Torus d) :
    ‖labeledGradient (fibF f X i j b ℓ z) (isSmoothTest_fibF hℓ hf X i j b z) ![X i, X j]‖ ≤
      (if supp X i j b ℓ then 1 else 0) *
        (9 * C1 d * |f X - f (Function.update X i z)| +
          ℓ * (Real.sqrt (blk (labeledGradient f hf X) i + blk (labeledGradient f hf X) j) +
            Real.sqrt (blk (labeledGradient f hf (Function.update X i z)) j))) := by
  classical
  set u0 : Config d 2 := ![X i, X j] with hu0
  set y0 := coverRep u0 with hy0
  have hp : coverProj y0 = u0 := coverProj_coverRep u0
  have hA := contDiff_chiR (d := d) hℓ
  have hP := contDiff_psiF hℓ X i j b
  have hAs := isSmoothTest_diff hA (0 : Fin 2) 1
  have hPs := isSmoothTest_eval hP (0 : Fin 2)
  have h3 := isSmoothTest_pairUpd hf X i j
  have h4 := isSmoothTest_comp_subst hf (Function.update X i z) (σj j)
  have hgs : IsSmoothTest fun u : Config d 2 =>
      f (pairUpd X i j u) - f (subst (Function.update X i z) (σj j) u) := by
    unfold IsSmoothTest at h3 h4 ⊢; exact h3.sub h4
  rw [norm_labeledGradient_eq]
  have e : fibF f X i j b ℓ z ∘ coverProj = fun y => ℓ *
      ((fun u : Config d 2 => chiR ℓ (u 0 - u 1)) ∘ coverProj) y *
      ((fun u : Config d 2 => psiF X i j b ℓ (u 0)) ∘ coverProj) y *
      ((fun u : Config d 2 => f (pairUpd X i j u) -
        f (subst (Function.update X i z) (σj j) u)) ∘ coverProj) y := rfl
  rw [e]
  refine (norm_fderiv_mul3_le (hAs.differentiable (by simp) y0) (hPs.differentiable (by simp) y0)
    (hgs.differentiable (by simp) y0) ℓ).trans ?_
  -- values at the base point
  have vA : ((fun u : Config d 2 => chiR ℓ (u 0 - u 1)) ∘ coverProj) y0 = chiR ℓ (X i - X j) := by
    simp only [Function.comp_apply, hp, hu0, vec_eval_zero, vec_eval_one]
  have vP : ((fun u : Config d 2 => psiF X i j b ℓ (u 0)) ∘ coverProj) y0 =
      psiF X i j b ℓ (X i) := by
    simp only [Function.comp_apply, hp, hu0, vec_eval_zero]
  have vg : ((fun u : Config d 2 => f (pairUpd X i j u) -
      f (subst (Function.update X i z) (σj j) u)) ∘ coverProj) y0 =
        f X - f (Function.update X i z) := by
    simp only [Function.comp_apply, hp, hu0]
    rw [subst_σj_self X hij, pairUpd_self X hij]
  rw [vA, vP, vg]
  -- the gradient factors
  set wA := ((posL 0 - posL 1 : Cover d 2 →L[ℝ] Eucl d) y0) with hwA
  have hlA : liftE d wA = X i - X j := by
    have e3 : (posL 0 - posL 1 : Cover d 2 →L[ℝ] Eucl d) y0 =
        (posL 0 : Cover d 2 →L[ℝ] Eucl d) y0 - (posL 1 : Cover d 2 →L[ℝ] Eucl d) y0 := rfl
    rw [hwA, e3, liftE_sub, ← coverProj_eq_liftE_posL,
      ← coverProj_eq_liftE_posL, hp]
    rfl
  set wP := (posL 0 : Cover d 2 →L[ℝ] Eucl d) y0 with hwP
  have hlP : liftE d wP = X i := by
    rw [hwP, ← coverProj_eq_liftE_posL, hp]; rfl
  have dA : ‖fderiv ℝ ((fun u : Config d 2 => chiR ℓ (u 0 - u 1)) ∘ coverProj) y0‖ ≤
      ‖fderiv ℝ (chartFn (chiR (d := d) ℓ)) wA‖ * 2 := by
    rw [fderiv_diff hA]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_posL_sub_le 0 1) (norm_nonneg _))
  have dP : ‖fderiv ℝ ((fun u : Config d 2 => psiF X i j b ℓ (u 0)) ∘ coverProj) y0‖ ≤
      ‖fderiv ℝ (chartFn (psiF X i j b ℓ)) wP‖ := by
    rw [fderiv_eval hP]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_posL_le 0))
  have dg : ‖fderiv ℝ ((fun u : Config d 2 => f (pairUpd X i j u) -
      f (subst (Function.update X i z) (σj j) u)) ∘ coverProj) y0‖ ≤
        Real.sqrt (blk (labeledGradient f hf X) i + blk (labeledGradient f hf X) j) +
          Real.sqrt (blk (labeledGradient f hf (Function.update X i z)) j) := by
    have e2 : (fun u : Config d 2 => f (pairUpd X i j u) -
        f (subst (Function.update X i z) (σj j) u)) ∘ coverProj =
        fun y => ((fun u : Config d 2 => f (pairUpd X i j u)) ∘ coverProj) y -
          ((fun u : Config d 2 => f (subst (Function.update X i z) (σj j) u)) ∘ coverProj) y :=
      rfl
    rw [e2, fderiv_fun_sub (h3.differentiable (by simp) y0) (h4.differentiable (by simp) y0)]
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · rw [← norm_labeledGradient_eq h3, ← Real.sqrt_sq (norm_nonneg _),
        norm_labeledGradient_pairUpd hf X hij, hu0, pairUpd_self X hij]
    · rw [← norm_labeledGradient_eq h4, ← Real.sqrt_sq (norm_nonneg _),
        norm_labeledGradient_σj hf, hu0, subst_σj_self X hij]
  have hA0 := chiR_nonneg (d := d) hℓ (X i - X j)
  have hA1 := chiR_le_one (d := d) hℓ (X i - X j)
  have hP0 := psiF_nonneg hℓ X i j b (X i)
  have hP1 := psiF_le_one hℓ X i j b (X i)
  have hgn : 0 ≤ ‖fderiv ℝ ((fun u : Config d 2 => f (pairUpd X i j u) -
      f (subst (Function.update X i z) (σj j) u)) ∘ coverProj) y0‖ := norm_nonneg _
  have hDA := norm_nonneg (fderiv ℝ ((fun u : Config d 2 => chiR ℓ (u 0 - u 1)) ∘ coverProj) y0)
  have hDP := norm_nonneg (fderiv ℝ ((fun u : Config d 2 => psiF X i j b ℓ (u 0)) ∘ coverProj) y0)
  have hgab := abs_nonneg (f X - f (Function.update X i z))
  rw [abs_of_pos hℓ, abs_of_nonneg hA0, abs_of_nonneg hP0]
  by_cases hs : supp X i j b ℓ
  · rw [ite_pos' hs, one_mul]
    have bA : ‖fderiv ℝ ((fun u : Config d 2 => chiR ℓ (u 0 - u 1)) ∘ coverProj) y0‖ ≤
        8 * C1 d / ℓ := by
      refine dA.trans ?_
      have := norm_fderiv_chiR_le (d := d) hℓ wA
      have h8 : 4 * C1 d / ℓ * 2 = 8 * C1 d / ℓ := by ring
      rw [← h8]
      exact mul_le_mul_of_nonneg_right this (by norm_num)
    have bP : ‖fderiv ℝ ((fun u : Config d 2 => psiF X i j b ℓ (u 0)) ∘ coverProj) y0‖ ≤
        C1 d / ℓ := dP.trans (norm_fderiv_psiF_le hℓ X i j b wP)
    have hC1 := C1_nonneg (d := d)
    have t1 : ‖fderiv ℝ ((fun u : Config d 2 => chiR ℓ (u 0 - u 1)) ∘ coverProj) y0‖ *
        psiF X i j b ℓ (X i) * |f X - f (Function.update X i z)| ≤
          8 * C1 d / ℓ * |f X - f (Function.update X i z)| := by
      calc _ ≤ 8 * C1 d / ℓ * 1 * |f X - f (Function.update X i z)| :=
            mul_le_mul_of_nonneg_right (mul_le_mul bA hP1 hP0 (by positivity)) hgab
        _ = _ := by ring
    have t2 : chiR ℓ (X i - X j) *
        ‖fderiv ℝ ((fun u : Config d 2 => psiF X i j b ℓ (u 0)) ∘ coverProj) y0‖ *
          |f X - f (Function.update X i z)| ≤ C1 d / ℓ * |f X - f (Function.update X i z)| := by
      calc _ ≤ 1 * (C1 d / ℓ) * |f X - f (Function.update X i z)| :=
            mul_le_mul_of_nonneg_right (mul_le_mul hA1 bP hDP zero_le_one) hgab
        _ = _ := by ring
    have t3 : chiR ℓ (X i - X j) * psiF X i j b ℓ (X i) *
        ‖fderiv ℝ ((fun u : Config d 2 => f (pairUpd X i j u) -
          f (subst (Function.update X i z) (σj j) u)) ∘ coverProj) y0‖ ≤
        Real.sqrt (blk (labeledGradient f hf X) i + blk (labeledGradient f hf X) j) +
          Real.sqrt (blk (labeledGradient f hf (Function.update X i z)) j) := by
      calc _ ≤ 1 * 1 * ‖fderiv ℝ ((fun u : Config d 2 => f (pairUpd X i j u) -
          f (subst (Function.update X i z) (σj j) u)) ∘ coverProj) y0‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul hA1 hP1 hP0 zero_le_one) hgn
        _ ≤ _ := by rw [one_mul, one_mul]; exact dg
    have hsum := add_le_add (add_le_add t1 t2) t3
    calc ℓ * (_ + _ + _) ≤ ℓ * (8 * C1 d / ℓ * |f X - f (Function.update X i z)| +
          C1 d / ℓ * |f X - f (Function.update X i z)| +
          (Real.sqrt (blk (labeledGradient f hf X) i + blk (labeledGradient f hf X) j) +
            Real.sqrt (blk (labeledGradient f hf (Function.update X i z)) j))) :=
          mul_le_mul_of_nonneg_left hsum hℓ.le
      _ = _ := by field_simp; ring
  · rw [ite_neg' hs, zero_mul]
    simp only [supp, not_and_or, not_le] at hs
    rcases hs with h | h | h
    · have hz : chiR ℓ (X i - X j) = 0 := chiR_eq_zero hℓ (by linarith) (Or.inl h)
      have hzd : fderiv ℝ (chartFn (chiR (d := d) ℓ)) wA = 0 :=
        fderiv_chiR_eq_zero hℓ (by linarith) (by rw [hlA]; exact Or.inl h)
      rw [hzd, norm_zero, zero_mul] at dA
      have : ‖fderiv ℝ ((fun u : Config d 2 => chiR ℓ (u 0 - u 1)) ∘ coverProj) y0‖ = 0 :=
        le_antisymm dA (norm_nonneg _)
      rw [this, hz]; simp
    · have h' : 5 * ℓ / 2 < torusDist (X i - X j) := by linarith
      have hz : chiR ℓ (X i - X j) = 0 := chiR_eq_zero hℓ (by linarith) (Or.inr h')
      have hzd : fderiv ℝ (chartFn (chiR (d := d) ℓ)) wA = 0 :=
        fderiv_chiR_eq_zero hℓ (by linarith) (by rw [hlA]; exact Or.inr h')
      rw [hzd, norm_zero, zero_mul] at dA
      have : ‖fderiv ℝ ((fun u : Config d 2 => chiR ℓ (u 0 - u 1)) ∘ coverProj) y0‖ = 0 :=
        le_antisymm dA (norm_nonneg _)
      rw [this, hz]; simp
    · have hn : ¬ (nearSet X i j (X i) (9 * ℓ)).card < b := h
      have hz : psiF X i j b ℓ (X i) = 0 :=
        psiF_eq_zero_near hℓ hℓ2 X i j b hn (by
          rw [sub_self, show torusDist (0 : Torus d) = 0 by simp [torusDist]]; positivity)
      have hzd : fderiv ℝ (chartFn (psiF X i j b ℓ)) wP = 0 :=
        fderiv_psiF_eq_zero hℓ hℓ2 X i j b (by rw [hlP]; exact hn)
      rw [hzd, norm_zero] at dP
      have : ‖fderiv ℝ ((fun u : Config d 2 => psiF X i j b ℓ (u 0)) ∘ coverProj) y0‖ = 0 :=
        le_antisymm dP (norm_nonneg _)
      rw [this, hz]; simp

end

end UniformLSI.Lib.Sparse
