module

public import Mathlib
public import UniformLSI.Lib.GroundState.Identity
public import UniformLSI.Lib.UpperLap.Grad

/-!
# Labeled functions read through `coverRep` from a continuous cover function

`LiftCont F` means `F = h ∘ coverRep` for a continuous `h` on the cover. Such functions are
bounded and `m^{⊗N}`-integrable; the class is closed under continuous operations and contains
smooth tests, the norms of their gradients and their cover Laplacians.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace UniformLSI.Lib.UpperLap

open UniformLSI UniformLSI.Lib.GroundState

variable {d N : ℕ}

/-- `F` is a continuous cover function read at the representative. -/
def LiftCont (F : Config d N → ℝ) : Prop :=
  ∃ h : Cover d N → ℝ, Continuous h ∧ ∀ X, F X = h (coverRep X)

namespace LiftCont

theorem integrable {F : Config d N → ℝ} (hF : LiftCont F) : Integrable F (configHaar d N) := by
  obtain ⟨h, hc, hh⟩ := hF
  exact (integrable_comp_coverRep h hc).congr (Filter.Eventually.of_forall fun X => (hh X).symm)

theorem const (a : ℝ) : LiftCont (fun _ : Config d N => a) :=
  ⟨fun _ => a, continuous_const, fun _ => rfl⟩

theorem comp {F : Config d N → ℝ} (hF : LiftCont F) {Φ : ℝ → ℝ} (hΦ : Continuous Φ) :
    LiftCont (fun X => Φ (F X)) := by
  obtain ⟨h, hc, hh⟩ := hF
  exact ⟨fun y => Φ (h y), hΦ.comp hc, fun X => by simp only [hh X]⟩

theorem comp₂ {F G : Config d N → ℝ} (hF : LiftCont F) (hG : LiftCont G) {Φ : ℝ → ℝ → ℝ}
    (hΦ : Continuous fun p : ℝ × ℝ => Φ p.1 p.2) : LiftCont (fun X => Φ (F X) (G X)) := by
  obtain ⟨h, hc, hh⟩ := hF
  obtain ⟨k, kc, kk⟩ := hG
  exact ⟨fun y => Φ (h y) (k y), hΦ.comp (hc.prodMk kc), fun X => by simp only [hh X, kk X]⟩

theorem add {F G : Config d N → ℝ} (hF : LiftCont F) (hG : LiftCont G) :
    LiftCont (fun X => F X + G X) := hF.comp₂ hG (Φ := fun a b => a + b) (by fun_prop)

theorem sub {F G : Config d N → ℝ} (hF : LiftCont F) (hG : LiftCont G) :
    LiftCont (fun X => F X - G X) := hF.comp₂ hG (Φ := fun a b => a - b) (by fun_prop)

theorem mul {F G : Config d N → ℝ} (hF : LiftCont F) (hG : LiftCont G) :
    LiftCont (fun X => F X * G X) := hF.comp₂ hG (Φ := fun a b => a * b) (by fun_prop)

theorem pow {F : Config d N → ℝ} (hF : LiftCont F) (n : ℕ) : LiftCont (fun X => F X ^ n) :=
  hF.comp (Φ := fun a => a ^ n) (by fun_prop)

end LiftCont

theorem liftCont_of_isSmoothTest {F : Config d N → ℝ} (hF : IsSmoothTest F) : LiftCont F :=
  ⟨F ∘ coverProj, hF.continuous, fun X => by simp [Calculus.coverProj_coverRep]⟩

theorem liftCont_norm_labeledGradient {F : Config d N → ℝ} (hF : IsSmoothTest F) :
    LiftCont (fun X => ‖labeledGradient F hF X‖) :=
  ⟨fun y => ‖gradient (F ∘ coverProj) y‖, (continuous_gradient_of_isSmoothTest hF).norm,
    fun _ => rfl⟩

theorem liftCont_norm_covGrad {F : Config d N → ℝ} (hF : IsSmoothTest F) :
    LiftCont (fun X => ‖covGrad F X‖) :=
  ⟨fun y => ‖gradient (F ∘ coverProj) y‖, (continuous_gradient_of_isSmoothTest hF).norm,
    fun _ => rfl⟩

theorem liftCont_covLap {F : Config d N → ℝ} (hF : IsSmoothTest F) :
    LiftCont (covLap F) := by
  have hvs : ContDiff ℝ ∞ (F ∘ coverProj) := hF
  refine ⟨fun y => Laplacian.laplacian (F ∘ coverProj) y, ?_, fun _ => rfl⟩
  have : (fun y => Laplacian.laplacian (F ∘ coverProj) y) = fun y =>
      ∑ c, fderiv ℝ (fderiv ℝ (F ∘ coverProj)) y (EuclideanSpace.single c 1)
        (EuclideanSpace.single c 1) := funext fun y => laplacian_eq_sum_fderiv _ y
  rw [this]
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (F ∘ coverProj))) :=
    (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hvs).2).2
  exact continuous_finsetSum _ fun c _ =>
    (h2.continuous.clm_apply continuous_const).clm_apply continuous_const

end UniformLSI.Lib.UpperLap

end
