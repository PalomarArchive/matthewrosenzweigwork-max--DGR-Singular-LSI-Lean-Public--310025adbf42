module

public import Mathlib
public import UniformLSI.Lib.Mobile.GaussCalc
public import UniformLSI.Lib.Kernel.HeatBounds

/-!
# Poisson summation for the torus heat kernel in `d` dimensions
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

/-- An integer vector as a point of Euclidean space. -/
def nE {d : ℕ} (n : Fin d → ℤ) : Eucl d := WithLp.toLp 2 fun j => ((n j : ℤ) : ℝ)

theorem norm_sq_nE {d : ℕ} (n : Fin d → ℤ) : ‖nE n‖ ^ 2 = ∑ j, ((n j : ℤ) : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [nE]

theorem hk_liftE_poisson (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (z : Eucl d) :
    HasSum (fun n : Fin d → ℤ => gaussE d τ (z - nE n))
      (Lib.Kernel.hk d τ (liftE d z)) := by
  have hprod : Lib.Kernel.hk d τ (liftE d z) =
      ∏ j, Lib.Kernel.theta1R τ ((z j : ℝ) : UnitAddCircle) := by
    rw [← Lib.Kernel.heatKernel_eq_hk ⟨τ, hτ⟩ (liftE d z), Lib.Kernel.heatKernel_eq_prod]
    rfl
  rw [hprod]
  set g : Fin d → ℤ → ℝ := fun j m =>
    1 / Real.sqrt (4 * Real.pi * τ) * Real.exp (-((z j - m) ^ 2 / (4 * τ))) with hg
  have hg0 : ∀ j m, 0 ≤ g j m := fun j m => by positivity
  have hgs : ∀ j, Summable (g j) := fun j =>
    (Lib.Kernel.summable_gauss_shift (z j) (by positivity : (0 : ℝ) < 4 * τ)).mul_left _
  have h := Lib.Port.hasSum_pi_prod g hg0 hgs
  have e1 : ∀ j, ∑' m, g j m = Lib.Kernel.theta1R τ ((z j : ℝ) : UnitAddCircle) := by
    intro j
    rw [Lib.Kernel.theta1R_eq hτ, tsum_mul_left]
  simp_rw [e1] at h
  refine h.congr_fun ?_
  intro n
  have hn : ‖z - nE n‖ ^ 2 = ∑ j, (z j - ((n j : ℤ) : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [nE]
  have hc : (4 * Real.pi * τ) ^ (-((d : ℝ) / 2)) = (1 / Real.sqrt (4 * Real.pi * τ)) ^ d := by
    rw [one_div, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.rpow_neg (by positivity)]
    congr 2
    ring
  simp only [hg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum]
  unfold gaussE
  rw [hc, hn]
  congr 2
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]

end

end UniformLSI.Lib.Mobile
