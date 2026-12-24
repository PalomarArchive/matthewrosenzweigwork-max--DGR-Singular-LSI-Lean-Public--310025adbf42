module

public import Mathlib
public import UniformLSI.Lib.GroundState.Identity
public import UniformLSI.Lib.Poincare.Config

/-!
# Scalar chain rules for the gradient and the Laplacian on the cover

`∇(h ∘ u) = h'(u) ∇u` and `Δ(h ∘ u) = h''(u) |∇u|² + h'(u) Δu`, finite sums, and the soft-min
inequality `Δ(-δ log ∑_b e^{-u_b/δ}) ≤ ∑_b π_b Δu_b`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.GroundState

noncomputable section

section Lap

variable {d N : ℕ}

theorem fderiv_comp_real {h : ℝ → ℝ} {u : Cover d N → ℝ} {y : Cover d N}
    (hh : DifferentiableAt ℝ h (u y)) (hu : DifferentiableAt ℝ u y) :
    fderiv ℝ (h ∘ u) y = deriv h (u y) • fderiv ℝ u y :=
  (hh.hasDerivAt.comp_hasFDerivAt y hu.hasFDerivAt).fderiv

theorem gradient_comp_real {h : ℝ → ℝ} {u : Cover d N → ℝ} {y : Cover d N}
    (hh : DifferentiableAt ℝ h (u y)) (hu : DifferentiableAt ℝ u y) :
    gradient (h ∘ u) y = deriv h (u y) • gradient u y := by
  ext c
  rw [Poincare.gradient_apply, fderiv_comp_real hh hu, PiLp.smul_apply,
    Poincare.gradient_apply]
  rfl

theorem norm_sq_gradient_comp_real {h : ℝ → ℝ} {u : Cover d N → ℝ} {y : Cover d N}
    (hh : DifferentiableAt ℝ h (u y)) (hu : DifferentiableAt ℝ u y) :
    ‖gradient (h ∘ u) y‖ ^ 2 = deriv h (u y) ^ 2 * ‖gradient u y‖ ^ 2 := by
  rw [gradient_comp_real hh hu, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem differentiableAt_deriv_of_contDiffAt {h : ℝ → ℝ} {t : ℝ} (hh : ContDiffAt ℝ 2 h t) :
    DifferentiableAt ℝ (deriv h) t := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) t := hh.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun s => fderiv ℝ h s 1) t := h1.clm_apply contDiffAt_const
  exact h2.differentiableAt one_ne_zero

/-- `Δ(h ∘ u) = h''(u) |∇u|² + h'(u) Δu`. -/
theorem laplacian_comp_real {h : ℝ → ℝ} {u : Cover d N → ℝ} (hu : ContDiff ℝ 2 u)
    (hh : ∀ y, ContDiffAt ℝ 2 h (u y)) (y : Cover d N) :
    Laplacian.laplacian (h ∘ u) y =
      deriv (deriv h) (u y) * ‖gradient u y‖ ^ 2 + deriv h (u y) * Laplacian.laplacian u y := by
  have hd : ∀ y', DifferentiableAt ℝ h (u y') := fun y' => (hh y').differentiableAt (by norm_num)
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hf : fderiv ℝ (h ∘ u) = fun y' => deriv h (u y') • fderiv ℝ u y' :=
    funext fun y' => fderiv_comp_real (hd y') (hud y')
  have hc : HasFDerivAt (fun y' => deriv h (u y')) (deriv (deriv h) (u y) • fderiv ℝ u y) y :=
    (differentiableAt_deriv_of_contDiffAt (hh y)).hasDerivAt.comp_hasFDerivAt y
      (hud y).hasFDerivAt
  have hL : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) y) y :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y).hasFDerivAt
  have hprod := hc.fun_smul hL
  rw [laplacian_eq_sum_fderiv, laplacian_eq_sum_fderiv, hf, hprod.fderiv,
    norm_sq_gradient_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem contDiff_two_of_infty {u : Cover d N → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ 2 u :=
  contDiff_infty.1 hu 2

theorem laplacian_finset_sum {ι : Type*} (s : Finset ι) {u : ι → Cover d N → ℝ}
    (hu : ∀ b ∈ s, ContDiff ℝ 2 (u b)) (y : Cover d N) :
    Laplacian.laplacian (fun y' => ∑ b ∈ s, u b y') y = ∑ b ∈ s, Laplacian.laplacian (u b) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [laplacian_eq_sum_fderiv]
    simp
  | insert b s hb ih =>
    have hb' : ContDiff ℝ 2 (u b) := hu b (Finset.mem_insert_self _ _)
    have hs' : ∀ c ∈ s, ContDiff ℝ 2 (u c) := fun c hc => hu c (Finset.mem_insert_of_mem hc)
    have hS : ContDiff ℝ 2 (fun y' => ∑ c ∈ s, u c y') := ContDiff.sum fun c hc => hs' c hc
    have e : (fun y' => ∑ c ∈ insert b s, u c y') = u b + fun y' => ∑ c ∈ s, u c y' := by
      funext y'; rw [Finset.sum_insert hb]; rfl
    rw [e, hb'.contDiffAt.laplacian_add hS.contDiffAt, ih hs', Finset.sum_insert hb]

theorem gradient_finset_sum {ι : Type*} (s : Finset ι) {u : ι → Cover d N → ℝ} {y : Cover d N}
    (hu : ∀ b ∈ s, DifferentiableAt ℝ (u b) y) :
    gradient (fun y' => ∑ b ∈ s, u b y') y = ∑ b ∈ s, gradient (u b) y := by
  rw [gradient, fderiv_fun_sum hu, map_sum]
  rfl

/-- `t ↦ e^{-t/δ}` and its derivatives. -/
theorem deriv_expScale (δ : ℝ) :
    deriv (fun t : ℝ => Real.exp (-(t / δ))) = fun t => Real.exp (-(t / δ)) * -(1 / δ) := by
  funext t
  have h : HasDerivAt (fun t : ℝ => Real.exp (-(t / δ))) (Real.exp (-(t / δ)) * -(1 / δ)) t := by
    have h1 : HasDerivAt (fun t : ℝ => -(t / δ)) (-(1 / δ)) t := ((hasDerivAt_id t).div_const δ).neg
    exact h1.exp
  exact h.deriv

theorem deriv_deriv_expScale (δ t : ℝ) :
    deriv (deriv (fun t : ℝ => Real.exp (-(t / δ)))) t =
      Real.exp (-(t / δ)) * -(1 / δ) * -(1 / δ) := by
  rw [deriv_expScale]
  have h : HasDerivAt (fun t : ℝ => Real.exp (-(t / δ)) * -(1 / δ))
      (Real.exp (-(t / δ)) * -(1 / δ) * -(1 / δ)) t := by
    have h1 : HasDerivAt (fun t : ℝ => -(t / δ)) (-(1 / δ)) t := ((hasDerivAt_id t).div_const δ).neg
    exact h1.exp.mul_const _
  exact h.deriv

theorem deriv_negLog (δ : ℝ) : deriv (fun t : ℝ => -δ * Real.log t) = fun t => -δ * t⁻¹ := by
  rw [deriv_const_mul_field', Real.deriv_log']

theorem deriv_deriv_negLog (δ t : ℝ) :
    deriv (deriv (fun t : ℝ => -δ * Real.log t)) t = -δ * -(t ^ 2)⁻¹ := by
  rw [deriv_negLog, deriv_const_mul_field', deriv_inv']

/-- **Soft-min Laplacian**: `Δ(-δ log ∑_b e^{-u_b/δ}) ≤ ∑_b π_b Δu_b`. -/
theorem laplacian_softmin_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {u : ι → Cover d N → ℝ} (hu : ∀ b ∈ s, ContDiff ℝ 2 (u b)) {δ : ℝ} (hδ : 0 < δ)
    (y : Cover d N) :
    Laplacian.laplacian (fun y' => -δ * Real.log (∑ b ∈ s, Real.exp (-(u b y' / δ)))) y ≤
      ∑ b ∈ s, Real.exp (-(u b y / δ)) / (∑ c ∈ s, Real.exp (-(u c y / δ))) *
        Laplacian.laplacian (u b) y := by
  set hE : ℝ → ℝ := fun t => Real.exp (-(t / δ)) with hEdef
  set hL : ℝ → ℝ := fun t => -δ * Real.log t with hLdef
  have hEs : ContDiff ℝ 2 hE := ((contDiff_id.div_const δ).neg).exp
  set E : ι → Cover d N → ℝ := fun b => hE ∘ u b with hEbdef
  have hEc : ∀ b ∈ s, ContDiff ℝ 2 (E b) := fun b hb => hEs.comp (hu b hb)
  set S : Cover d N → ℝ := fun y' => ∑ b ∈ s, E b y' with hSdef
  have hSc : ContDiff ℝ 2 S := ContDiff.sum fun b hb => hEc b hb
  have hSpos : ∀ y', 0 < S y' := fun y' =>
    Finset.sum_pos (fun b _ => Real.exp_pos _) hs
  have hfun : (fun y' => -δ * Real.log (∑ b ∈ s, Real.exp (-(u b y' / δ)))) = hL ∘ S := rfl
  have hLc : ∀ y', ContDiffAt ℝ 2 hL (S y') := fun y' =>
    contDiffAt_const.mul (Real.contDiffAt_log.2 (hSpos y').ne')
  rw [hfun, laplacian_comp_real hSc hLc, deriv_deriv_negLog, deriv_negLog]
  -- the Laplacian and gradient of `S`
  have hEd : ∀ b ∈ s, ∀ y', DifferentiableAt ℝ (u b) y' := fun b hb y' =>
    (hu b hb).differentiable (by norm_num) y'
  have hEhd : ∀ t, DifferentiableAt ℝ hE t := fun t => hEs.differentiable (by norm_num) t
  have hLapE : ∀ b ∈ s, Laplacian.laplacian (E b) y =
      E b y * (1 / δ) ^ 2 * ‖gradient (u b) y‖ ^ 2 - E b y * (1 / δ) *
        Laplacian.laplacian (u b) y := fun b hb => by
    rw [hEbdef]
    simp only
    rw [laplacian_comp_real (hu b hb) (fun y' => hEs.contDiffAt), deriv_deriv_expScale,
      deriv_expScale]
    simp only [Function.comp_apply, hEdef]
    ring
  have hGradE : ∀ b ∈ s, gradient (E b) y = (-(E b y / δ)) • gradient (u b) y := fun b hb => by
    rw [hEbdef]
    simp only
    rw [gradient_comp_real (hEhd _) (hEd b hb y), deriv_expScale]
    congr 1
    simp only [Function.comp_apply, hEdef]
    ring
  have hLapS : Laplacian.laplacian S y = ∑ b ∈ s, Laplacian.laplacian (E b) y :=
    laplacian_finset_sum s hEc y
  have hGradS : gradient S y = ∑ b ∈ s, gradient (E b) y :=
    gradient_finset_sum s fun b hb => (hEc b hb).differentiable (by norm_num) y
  -- Cauchy–Schwarz for the gradient of `S`
  have hEnn : ∀ b, 0 ≤ E b y := fun b => (Real.exp_pos _).le
  have hnorm : ‖gradient S y‖ ≤ ∑ b ∈ s, E b y / δ * ‖gradient (u b) y‖ := by
    rw [hGradS]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b hb => ?_))
    rw [hGradE b hb, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg (hEnn b)
      hδ.le)]
  have hCS : (∑ b ∈ s, E b y / δ * ‖gradient (u b) y‖) ^ 2 ≤
      (∑ b ∈ s, E b y) * ∑ b ∈ s, E b y * ((1 / δ) ^ 2 * ‖gradient (u b) y‖ ^ 2) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun b _ => hEnn b)
      (fun b _ => mul_nonneg (hEnn b) (by positivity)) fun b _ => le_of_eq ?_
    ring
  have hSy : S y = ∑ b ∈ s, E b y := rfl
  have hS := hSpos y
  have hg2 : ‖gradient S y‖ ^ 2 ≤
      S y * ∑ b ∈ s, E b y * ((1 / δ) ^ 2 * ‖gradient (u b) y‖ ^ 2) := by
    rw [hSy]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hCS
  -- assemble
  set A : ℝ := ∑ b ∈ s, E b y * ((1 / δ) ^ 2 * ‖gradient (u b) y‖ ^ 2) with hA
  have hLapS' : Laplacian.laplacian S y = A - (1 / δ) * ∑ b ∈ s, E b y *
      Laplacian.laplacian (u b) y := by
    rw [hLapS, Finset.sum_congr rfl hLapE, hA, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hRHS : ∑ b ∈ s, Real.exp (-(u b y / δ)) / (∑ c ∈ s, Real.exp (-(u c y / δ))) *
      Laplacian.laplacian (u b) y = (∑ b ∈ s, E b y * Laplacian.laplacian (u b) y) / S y := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hEbdef, hSdef, Function.comp_apply, hEdef]
    ring
  rw [hRHS, hLapS']
  have hkey : -δ * -(S y ^ 2)⁻¹ * ‖gradient S y‖ ^ 2 ≤ δ * (S y ^ 2)⁻¹ * (S y * A) := by
    rw [neg_mul_neg]
    exact mul_le_mul_of_nonneg_left hg2 (by positivity)
  have e1 : δ * (S y ^ 2)⁻¹ * (S y * A) = δ * A / S y := by
    field_simp
  have e2 : -δ * (S y)⁻¹ * (A - 1 / δ * ∑ b ∈ s, E b y * Laplacian.laplacian (u b) y) =
      -(δ * A / S y) + (∑ b ∈ s, E b y * Laplacian.laplacian (u b) y) / S y := by
    field_simp
    ring
  rw [e2]
  linarith

end Lap

end

end UniformLSI.Lib.SelSeeds

end
