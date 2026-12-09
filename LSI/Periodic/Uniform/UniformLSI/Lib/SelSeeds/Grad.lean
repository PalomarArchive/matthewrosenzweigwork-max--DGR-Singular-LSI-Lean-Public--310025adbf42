module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.Pair
public import UniformLSI.Lib.SelSeeds.KLap
public import UniformLSI.Lib.GlobalPI.Slice

/-!
# Gradients of pair sums and of minima

* translates and reflections of one-particle functions (`covGrad_translate`,
  `norm_covGrad_reflect`);
* the full gradient of `X ↦ ∑_{j ∈ S} ψ_j(x_i - x_j)`, `i ∉ S`, splits into its `i`th slice
  gradient and one gradient per retained label (`norm_sq_covGrad_pairSum`);
* a function below a smooth majorant, touching it at `X`, has gradient at most the majorant's
  there (`norm_covGrad_le_of_le`; zero at non-differentiability points).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.Regular UniformLSI.Lib.GlobalPI

noncomputable section

section Grad

variable {d N : ℕ}

theorem coverProj_sub {N : ℕ} (y y' : Cover d N) :
    coverProj (y - y') = coverProj y - coverProj y' := by
  funext i j
  simp only [coverProj, PiLp.sub_apply, AddCircle.coe_sub, Pi.sub_apply]

theorem covGrad_const (c : ℝ) (X : Config d N) : covGrad (fun _ : Config d N => c) X = 0 := by
  unfold covGrad
  exact gradient_fun_const _ c

theorem covGrad_const_add (c : ℝ) (f : Config d N → ℝ) (X : Config d N) :
    covGrad (fun Y => c + f Y) X = covGrad f X := by
  unfold covGrad gradient
  congr 1
  exact fderiv_const_add (f := f ∘ coverProj) c

theorem covGrad_translate {ψ : Torus d → ℝ} (hψ : IsSmoothTest (fun Y : Config d 1 => ψ (Y 0)))
    (c : Torus d) (Y : Config d 1) :
    covGrad (fun Y : Config d 1 => ψ (Y 0 - c)) Y =
      covGrad (fun Y : Config d 1 => ψ (Y 0)) (fun _ => Y 0 - c) := by
  have e : (fun Y : Config d 1 => ψ (Y 0 - c)) = (fun Y : Config d 1 => ψ (Y 0)) ∘ shiftC (-c) := by
    funext Y
    simp only [Function.comp_apply, shiftC, sub_eq_add_neg]
  have h := labeledGradient_shift hψ (-c) Y
  have hs : shiftC (-c) Y = fun _ => Y 0 - c := by
    funext k
    rw [Subsingleton.elim k 0]
    simp only [shiftC, sub_eq_add_neg]
  rw [hs] at h
  rw [e]
  exact h

theorem norm_covGrad_reflect {ψ : Torus d → ℝ}
    (hψ : IsSmoothTest (fun Y : Config d 1 => ψ (Y 0))) (t : Torus d) (Y : Config d 1) :
    ‖covGrad (fun Y : Config d 1 => ψ (t - Y 0)) Y‖ =
      ‖covGrad (fun Y : Config d 1 => ψ (Y 0)) (fun _ => t - Y 0)‖ := by
  set u : Cover d 1 → ℝ := (fun Y : Config d 1 => ψ (Y 0)) ∘ coverProj with hu
  set c : Cover d 1 := coverRep (fun _ : Fin 1 => t) with hc
  have hcomp : (fun Y : Config d 1 => ψ (t - Y 0)) ∘ coverProj = u ∘ fun y => c - y := by
    funext y
    simp only [Function.comp_apply, hu, coverProj_sub, hc, Calculus.coverProj_coverRep]
    rfl
  have hud : Differentiable ℝ u := hψ.differentiable (by simp)
  have hder : HasFDerivAt (u ∘ fun y => c - y)
      ((fderiv ℝ u (c - coverRep Y)).comp (-ContinuousLinearMap.id ℝ (Cover d 1))) (coverRep Y) :=
    (hud _).hasFDerivAt.comp _ ((hasFDerivAt_id _).const_sub c)
  have hper : gradient u (coverRep (fun _ : Fin 1 => t - Y 0)) = gradient u (c - coverRep Y) := by
    refine Calculus.gradient_comp_coverProj_eq _ ?_
    rw [coverProj_sub, hc, Calculus.coverProj_coverRep, Calculus.coverProj_coverRep,
      Calculus.coverProj_coverRep]
    funext k
    rw [Subsingleton.elim k 0]
    rfl
  unfold covGrad
  rw [hcomp, UpperLap.norm_gradient_eq, hder.fderiv, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_id, norm_neg, ← UpperLap.norm_gradient_eq, ← hper]

/-- **Gradient of a pair sum**: the full squared gradient is the `i`th slice part plus one term per
retained label. -/
theorem norm_sq_covGrad_pairSum {ψ : Fin N → Torus d → ℝ}
    (hψ : ∀ j, IsSmoothTest (fun Y : Config d 1 => ψ j (Y 0))) (S : Finset (Fin N)) {i : Fin N}
    (hiS : i ∉ S) (X : Config d N) :
    ‖covGrad (fun X : Config d N => ∑ j ∈ S, ψ j (X i - X j)) X‖ ^ 2 =
      ‖covGrad (fun Y : Config d 1 => ∑ j ∈ S, ψ j (Y 0 - X j)) (fun _ => X i)‖ ^ 2 +
        ∑ j ∈ S, ‖covGrad (fun Y : Config d 1 => ψ j (Y 0 - X j)) (fun _ => X i)‖ ^ 2 := by
  classical
  set Φ : Config d N → ℝ := fun X => ∑ j ∈ S, ψ j (X i - X j) with hΦ
  have hΦs : IsSmoothTest Φ := by
    unfold IsSmoothTest
    have : Φ ∘ coverProj =
        fun y => ∑ j ∈ S, ((fun X : Config d N => ψ j (X i - X j)) ∘ coverProj) y := rfl
    rw [this]
    exact ContDiff.sum fun j _ => isSmoothTest_pair (hψ j) i j
  have hblk : ∀ m, blk (covGrad Φ X) m =
      ‖covGrad (slice Φ X m) (fun _ => X m)‖ ^ 2 := by
    intro m
    have h := norm_sq_labeledGradient_slice hΦs X m (fun _ => X m)
    simp only [Function.update_eq_self] at h
    exact h.symm
  have hne : ∀ j ∈ S, j ≠ i := fun j hj h => hiS (h ▸ hj)
  -- the `i`th slice
  have hsi : slice Φ X i = fun Y : Config d 1 => ∑ j ∈ S, ψ j (Y 0 - X j) := by
    funext Y
    simp only [slice, hΦ, Function.update_self]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (hne j hj)]
  -- the other slices
  have hsm : ∀ m, m ≠ i → ‖covGrad (slice Φ X m) (fun _ => X m)‖ ^ 2 =
      if m ∈ S then ‖covGrad (fun Y : Config d 1 => ψ m (Y 0 - X m)) (fun _ => X i)‖ ^ 2
      else 0 := by
    intro m hmi
    split_ifs with hm
    · have e : slice Φ X m = fun Y : Config d 1 =>
          (∑ j ∈ S.erase m, ψ j (X i - X j)) + ψ m (X i - Y 0) := by
        funext Y
        simp only [slice, hΦ]
        rw [← Finset.add_sum_erase S _ hm, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
            Function.update_of_ne (Ne.symm hmi)]
        · rw [Function.update_of_ne (Ne.symm hmi), Function.update_self]
      rw [e, covGrad_const_add, norm_covGrad_reflect (hψ m), covGrad_translate (hψ m)]
    · have e : slice Φ X m = fun _ : Config d 1 => ∑ j ∈ S, ψ j (X i - X j) := by
        funext Y
        simp only [slice, hΦ]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≠ m := fun h => hm (h ▸ hj)
        rw [Function.update_of_ne hjm, Function.update_of_ne (Ne.symm hmi)]
      rw [e, covGrad_const, norm_zero]
      ring
  rw [norm_sq_eq_sum_blk, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hblk i, hsi]
  congr 1
  rw [Finset.sum_congr rfl fun m hm => (hblk m).trans (hsm m (Finset.ne_of_mem_erase hm)),
    Finset.sum_ite_mem]
  congr 1
  ext j
  simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun h => h.2, fun h => ⟨hne j h, h⟩⟩

/-- **Touching from below**: if `p ≤ q`, `p X = q X` and `q` is differentiable on the cover at
the representative, then `|∇p(X)| ≤ |∇q(X)|`. -/
theorem norm_covGrad_le_of_le {p q : Config d N → ℝ} {X : Config d N}
    (hq : DifferentiableAt ℝ (q ∘ coverProj) (coverRep X)) (hle : ∀ Z, p Z ≤ q Z)
    (heq : p X = q X) : ‖covGrad p X‖ ≤ ‖covGrad q X‖ := by
  unfold covGrad
  by_cases hp : DifferentiableAt ℝ (p ∘ coverProj) (coverRep X)
  · have hmin : IsLocalMin (fun y => (q ∘ coverProj) y - (p ∘ coverProj) y) (coverRep X) := by
      refine Filter.Eventually.of_forall fun y => ?_
      simp only [Function.comp_apply, Calculus.coverProj_coverRep, heq, sub_self]
      exact sub_nonneg.2 (hle _)
    have h0 := hmin.fderiv_eq_zero
    rw [fderiv_fun_sub hq hp, sub_eq_zero] at h0
    unfold gradient
    rw [h0]
  · rw [gradient, fderiv_zero_of_not_differentiableAt hp, map_zero, norm_zero]
    exact norm_nonneg _

end Grad

end

end UniformLSI.Lib.SelSeeds

end
