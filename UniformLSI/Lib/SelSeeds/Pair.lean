module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.HeatSmooth
public import UniformLSI.Lib.UpperLap.Grad
public import UniformLSI.Lib.Poincare.Config

/-!
# Pair functions on the cover

`X ↦ α(x_i - x_j)` lifts to the cover as `α̃ ∘ P_{ij}` with the linear map
`P_{ij} y = y_i - y_j` (`pairL`).  Smooth tests are Lipschitz on the cover
(`lipschitz_of_isSmoothTest`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.GroundState

noncomputable section

variable {d N : ℕ}

/-- `P_{ij} y = y_i - y_j` (linear part). -/
def pairLin (i j : Fin N) : Cover d N →ₗ[ℝ] Cover d 1 where
  toFun y := WithLp.toLp 2 fun c : Fin 1 × Fin d => y (i, c.2) - y (j, c.2)
  map_add' y y' := by
    ext c
    simp only [PiLp.add_apply]
    ring
  map_smul' r y := by
    ext c
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `P_{ij} y = y_i - y_j`. -/
def pairL (i j : Fin N) : Cover d N →L[ℝ] Cover d 1 :=
  LinearMap.toContinuousLinearMap (pairLin i j)

theorem pairL_apply (i j : Fin N) (y : Cover d N) (c : Fin 1 × Fin d) :
    pairL i j y c = y (i, c.2) - y (j, c.2) := rfl

theorem coverProj_pairL (i j : Fin N) (y : Cover d N) :
    coverProj (pairL i j y) 0 = coverProj y i - coverProj y j := by
  funext c
  show (((pairL i j y) (0, c) : ℝ) : UnitAddCircle) = _
  rw [pairL_apply, AddCircle.coe_sub]
  rfl

theorem pair_comp_coverProj (α : Torus d → ℝ) (i j : Fin N) :
    (fun X : Config d N => α (X i - X j)) ∘ coverProj =
      ((fun Y : Config d 1 => α (Y 0)) ∘ coverProj) ∘ pairL i j := by
  funext y
  simp only [Function.comp_apply, coverProj_pairL]

theorem isSmoothTest_pair {α : Torus d → ℝ} (hα : IsSmoothTest (fun Y : Config d 1 => α (Y 0)))
    (i j : Fin N) : IsSmoothTest (fun X : Config d N => α (X i - X j)) := by
  unfold IsSmoothTest
  rw [pair_comp_coverProj]
  exact hα.comp (pairL i j).contDiff

/-- The derivative of a lifted test is periodic, hence bounded. -/
theorem exists_bound_fderiv {F : Config d N → ℝ} (hF : IsSmoothTest F) :
    ∃ C : ℝ, ∀ y : Cover d N, ‖fderiv ℝ (F ∘ coverProj) y‖ ≤ C := by
  have hc : Continuous fun y => fderiv ℝ (F ∘ coverProj) y :=
    (hF.of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 (F ∘ coverProj)).continuous_fderiv
      one_ne_zero
  obtain ⟨C, hC⟩ := Poincare.exists_bound_comp_coverRep _ hc
  refine ⟨C, fun y => ?_⟩
  have h := Calculus.gradient_comp_coverProj_eq F (y := y) (y' := coverRep (coverProj y))
    (by rw [Calculus.coverProj_coverRep])
  rw [← UpperLap.norm_gradient_eq, ← h, UpperLap.norm_gradient_eq]
  exact hC _

/-- **Smooth tests are Lipschitz on the cover.** -/
theorem lipschitz_of_isSmoothTest {F : Config d N → ℝ} (hF : IsSmoothTest F) :
    ∃ K : ℝ≥0, LipschitzWith K (F ∘ coverProj) := by
  obtain ⟨C, hC⟩ := exists_bound_fderiv hF
  refine ⟨Real.toNNReal C, lipschitzWith_of_nnnorm_fderiv_le
    (hF.differentiable (by simp)) fun y => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact (hC y).trans (Real.le_coe_toNNReal C)

/-- `|e^x - e^y| ≤ e^M |x - y|` for `x, y ≤ M`. -/
theorem abs_exp_sub_exp_le {x y M : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |Real.exp x - Real.exp y| ≤ Real.exp M * |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  have h1 : Real.exp x - Real.exp y = Real.exp x * (1 - Real.exp (-(x - y))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  have h2 : 1 - Real.exp (-(x - y)) ≤ x - y := by
    have := Real.add_one_le_exp (-(x - y)); linarith
  have h3 : 0 ≤ 1 - Real.exp (-(x - y)) := by
    have := Real.exp_le_one_iff.2 (by linarith : -(x - y) ≤ 0); linarith
  rw [h1, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h3), abs_of_nonneg (by linarith)]
  exact mul_le_mul (Real.exp_le_exp.2 hx) h2 h3 (Real.exp_pos _).le

end

end UniformLSI.Lib.SelSeeds

end
