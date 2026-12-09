module

public import Mathlib
public import UniformLSI.Frozen.IsSmoothTest
public import UniformLSI.Frozen.LabeledGradient
public import UniformLSI.Lib.Calculus.CoverProj

/-!
# Calculus of labeled gradients

Gradients of `u e^G` and of quadratic expressions `c + Σ_j a_j (b_j s_j - e_j)²` in smooth labeled
tests, read through the covering map.
-/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped ContDiff

namespace UniformLSI.Lib.SmoothTransfer

open UniformLSI

variable {d N : ℕ}

theorem gradient_eq_of_hasFDerivAt {h : Cover d N → ℝ} {y : Cover d N}
    {L : Cover d N →L[ℝ] ℝ} (hh : HasFDerivAt h L y) {V : Cover d N}
    (hV : ∀ v, L v = inner ℝ V v) : gradient h y = V := by
  have hL : L = toDual ℝ (Cover d N) V := by
    ext v; rw [hV, toDual_apply_apply]
  rw [hL] at hh
  exact (hasGradientAt_iff_hasFDerivAt.2 hh).gradient

theorem hasFDerivAt_lift {f : Config d N → ℝ} (hf : IsSmoothTest f) (y : Cover d N) :
    HasFDerivAt (f ∘ coverProj) (fderiv ℝ (f ∘ coverProj) y) y :=
  ((hf.differentiable (by simp)) y).hasFDerivAt

theorem fderiv_lift_apply {f : Config d N → ℝ} (hf : IsSmoothTest f) (X : Config d N)
    (v : Cover d N) :
    fderiv ℝ (f ∘ coverProj) (coverRep X) v = inner ℝ (labeledGradient f hf X) v := by
  unfold labeledGradient
  rw [inner_gradient_left]

theorem lift_apply_coverRep (f : Config d N → ℝ) (X : Config d N) :
    (f ∘ coverProj) (coverRep X) = f X := by
  simp [Function.comp_apply, Calculus.coverProj_coverRep]

theorem isSmoothTest_mul_exp {u G : Config d N → ℝ} (hu : IsSmoothTest u)
    (hG : IsSmoothTest G) : IsSmoothTest (fun X => u X * Real.exp (G X)) := by
  unfold IsSmoothTest at *
  have : (fun X => u X * Real.exp (G X)) ∘ coverProj =
      fun y => (u ∘ coverProj) y * Real.exp ((G ∘ coverProj) y) := rfl
  rw [this]
  exact hu.mul (Real.contDiff_exp.comp hG)

theorem labeledGradient_mul_exp {u G : Config d N → ℝ} (hu : IsSmoothTest u)
    (hG : IsSmoothTest G) (X : Config d N) :
    labeledGradient (fun X => u X * Real.exp (G X)) (isSmoothTest_mul_exp hu hG) X =
      Real.exp (G X) • (labeledGradient u hu X + u X • labeledGradient G hG X) := by
  set y := coverRep X
  have h1 := hasFDerivAt_lift hu y
  have h2 := hasFDerivAt_lift hG y
  have h3 := h1.mul h2.exp
  have hfun : (fun X => u X * Real.exp (G X)) ∘ coverProj =
      fun y => (u ∘ coverProj) y * Real.exp ((G ∘ coverProj) y) := rfl
  unfold labeledGradient
  rw [hfun]
  refine gradient_eq_of_hasFDerivAt h3 fun v => ?_
  rw [inner_smul_left, inner_add_left, inner_smul_left]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, RCLike.conj_to_real]
  rw [inner_gradient_left, inner_gradient_left]
  rw [lift_apply_coverRep u X, lift_apply_coverRep G X]
  ring

theorem isSmoothTest_quad {ι : Type*} [Fintype ι] {s : ι → Config d N → ℝ}
    (hs : ∀ j, IsSmoothTest (s j)) (c : ℝ) (a b e : ι → ℝ) :
    IsSmoothTest (fun X => c + ∑ j, a j * (b j * s j X - e j) ^ 2) := by
  unfold IsSmoothTest at *
  have : (fun X => c + ∑ j, a j * (b j * s j X - e j) ^ 2) ∘ coverProj =
      fun y => c + ∑ j, a j * (b j * (s j ∘ coverProj) y - e j) ^ 2 := rfl
  rw [this]
  exact contDiff_const.add (ContDiff.sum fun j _ => contDiff_const.mul
    (((contDiff_const.mul (hs j)).sub contDiff_const).pow 2))

theorem labeledGradient_quad {ι : Type*} [Fintype ι] {s : ι → Config d N → ℝ}
    (hs : ∀ j, IsSmoothTest (s j)) (c : ℝ) (a b e : ι → ℝ) (X : Config d N) :
    labeledGradient (fun X => c + ∑ j, a j * (b j * s j X - e j) ^ 2)
        (isSmoothTest_quad hs c a b e) X =
      ∑ j, (2 * a j * b j * (b j * s j X - e j)) • labeledGradient (s j) (hs j) X := by
  set y := coverRep X
  have hj := fun j =>
    ((((hasFDerivAt_lift (hs j) y).const_mul (b j)).sub_const (e j)).pow 2).const_mul (a j)
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hj j).const_add c
  have hfun : (fun X => c + ∑ j, a j * (b j * s j X - e j) ^ 2) ∘ coverProj =
      fun y => c + ∑ j, a j * (b j * (s j ∘ coverProj) y - e j) ^ 2 := rfl
  unfold labeledGradient
  rw [hfun]
  refine gradient_eq_of_hasFDerivAt hsum fun v => ?_
  rw [sum_inner, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RCLike.conj_to_real]
  rw [inner_gradient_left, lift_apply_coverRep (s j) X]
  push_cast
  ring

end UniformLSI.Lib.SmoothTransfer
