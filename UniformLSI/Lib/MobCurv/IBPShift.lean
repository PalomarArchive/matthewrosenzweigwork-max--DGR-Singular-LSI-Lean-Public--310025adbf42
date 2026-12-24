module

public import Mathlib
public import UniformLSI.Lib.Mobile.IBP
public import UniformLSI.Lib.Calculus.CoverProj
public import UniformLSI.Lib.CondPI.Approx

/-!
# Weighted integration by parts against weights independent of one particle

If a bounded weight `W` does not depend on the position of particle `i`, then
`∫ W * ∂_{(i,p)} Ψ = 0` for `Ψ` of class `C¹` on the cover (translation invariance of Haar
measure along the `(i,p)` direction).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff Matrix

namespace UniformLSI.Lib.MobCurv
open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile
noncomputable section

theorem coverProj_add' {d m : ℕ} (y y' : Cover d m) : coverProj (y + y') = coverProj y + coverProj y' := by
  funext i j
  simp [coverProj]

theorem coverProj_smul_single_apply {d m : ℕ} (i : Fin m) (p : Fin d) (t : ℝ) (k : Fin m)
    (hk : k ≠ i) : coverProj (t • (EuclideanSpace.single (i, p) (1 : ℝ) : Cover d m)) k = 0 := by
  funext j
  simp [coverProj, hk]

theorem meas_of_cont {d m : ℕ} {F : Config d m → ℝ} (hF : Continuous (F ∘ coverProj)) :
    Measurable F := by
  rw [← comp_coverProj_coverRep F]
  exact hF.measurable.comp Calculus.measurable_coverRep

theorem bound_of_cont {d m : ℕ} {F : Config d m → ℝ} (hF : Continuous (F ∘ coverProj)) :
    ∃ C, ∀ X, |F X| ≤ C := by
  obtain ⟨C, hC⟩ := Poincare.exists_bound_comp_coverRep (F ∘ coverProj) hF
  exact ⟨C, fun X => by simpa [Calculus.coverProj_coverRep] using hC X⟩

theorem weighted_ibp {d m : ℕ} (i : Fin m) (p : Fin d) (W : Config d m → ℝ) (hWm : Measurable W)
    (C : ℝ) (hWb : ∀ X, |W X| ≤ C) (hWi : ∀ X X' : Config d m, (∀ k, k ≠ i → X k = X' k) → W X = W X')
    (Ψ : Config d m → ℝ) (hΨ : ContDiff ℝ 1 (Ψ ∘ coverProj)) :
    ∫ X, W X * gradEntry Ψ X (i, p) ∂configHaar d m = 0 := by
  have hinv : (configHaar d m).IsAddRightInvariant := by unfold configHaar; infer_instance
  set e : Cover d m := EuclideanSpace.single (i, p) (1 : ℝ) with he
  set g : Cover d m → ℝ := Ψ ∘ coverProj with hg
  have hgs : ContDiff ℝ 1 g := hΨ
  have hgd : Differentiable ℝ g := hgs.differentiable one_ne_zero
  set h : ℝ → ℝ := fun t => ∫ X, W X * g (coverRep X + t • e) ∂configHaar d m with hh
  have hconst : ∀ t, h t = h 0 := by
    intro t
    set v : Config d m := coverProj (t • e) with hv
    have hvk : ∀ k, k ≠ i → v k = 0 := fun k hk => coverProj_smul_single_apply i p t k hk
    have hW : ∀ X, W (X - v) = W X := by
      intro X
      refine hWi _ _ fun k hk => ?_
      simp [hvk k hk]
    have h1 : ∀ X, g (coverRep X + t • e) = Ψ (X + v) := by
      intro X
      simp only [hg, Function.comp, coverProj_add', hv, coverProj_coverRep]
    have h0 : ∀ X, g (coverRep X + (0 : ℝ) • e) = Ψ X := by
      intro X
      simp [hg, coverProj_coverRep]
    simp only [hh, h1, h0]
    have := integral_add_right_eq_self (μ := configHaar d m) (fun X => W (X - v) * Ψ X) v
    simp only [add_sub_cancel_right, hW] at this
    exact this
  -- the derivative of `h` at `0`
  have hcd : Continuous fun y : Cover d m => fderiv ℝ g y e :=
    (hgs.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨K, hK⟩ := bound_of_cont (F := fun X => gradEntry Ψ X (i, p)) (by
    rw [comp_coverProj_gradEntry]; exact hcd)
  obtain ⟨CΨ, hCΨ⟩ := bound_of_cont (F := Ψ) hgs.continuous
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hWb fun _ => 0)
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK fun _ => 0)
  have hgb : ∀ y, |g y| ≤ CΨ := fun y => hCΨ (coverProj y)
  have hdg : ∀ y, fderiv ℝ g y e = gradEntry Ψ (coverProj y) (i, p) := fun y =>
    (congrFun (comp_coverProj_gradEntry Ψ (i, p)) y).symm
  have hdb : ∀ y, |fderiv ℝ g y e| ≤ K := fun y => by rw [hdg]; exact hK _
  have hmeasg : ∀ t : ℝ, Measurable fun X : Config d m => g (coverRep X + t • e) := fun t =>
    hgs.continuous.measurable.comp (measurable_coverRep.add_const _)
  have hmeasd : ∀ t : ℝ, Measurable fun X : Config d m => fderiv ℝ g (coverRep X + t • e) e :=
    fun t => hcd.measurable.comp (measurable_coverRep.add_const _)
  have hder : HasDerivAt h (∫ X, W X * fderiv ℝ g (coverRep X) e ∂configHaar d m) 0 := by
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := configHaar d m)
      (F := fun (t : ℝ) (X : Config d m) => W X * g (coverRep X + t • e))
      (F' := fun (t : ℝ) (X : Config d m) => W X * fderiv ℝ g (coverRep X + t • e) e)
      (x₀ := 0) (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun t => (hWm.mul (hmeasg t)).aestronglyMeasurable)
      (integrable_of_bound (hWm.mul (hmeasg 0)) (C := C * CΨ) fun X => by
        rw [abs_mul]
        exact mul_le_mul (hWb X) (hgb _) (abs_nonneg _) hC0)
      ((hWm.mul (hmeasd 0)).aestronglyMeasurable)
      (bound := fun _ => C * K)
      (Eventually.of_forall fun X t _ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hWb X) (hdb _) (abs_nonneg _) hC0)
      (integrable_const _)
      (Eventually.of_forall fun X t _ => by
        have hl : HasDerivAt (fun s : ℝ => coverRep X + s • e) e t := by
          simpa using ((hasDerivAt_id t).smul_const e).const_add (coverRep X)
        have hg' : HasFDerivAt g (fderiv ℝ g (coverRep X + t • e)) (coverRep X + t • e) :=
          (hgd _).hasFDerivAt
        exact (hg'.comp_hasDerivAt t hl).const_mul (W X))
    simpa using this.2
  have hconst' : h = fun _ => h 0 := funext hconst
  rw [hconst'] at hder
  have := hder.unique (hasDerivAt_const (0 : ℝ) (h 0))
  simpa [gradEntry, he, hg] using this

end
end UniformLSI.Lib.MobCurv
