module

public import Mathlib
public import UniformLSI.Lib.MobCurv.PairHess
public import UniformLSI.Lib.Mobile.SmallGauss
public import UniformLSI.Lib.Mobile.Poisson
public import UniformLSI.Lib.Mobile.HeatSmoothC2

/-!
# Basic facts on the pair interaction on the cover

Periodicity and symmetry of the Hessian, the Laplacian identity, the heat-kernel bounds.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

/-- the smooth correction on the cover -/
def Wc (d : ℕ) (w : Torus d → ℝ) (ε : ℝ≥0) (z : Eucl d) : ℝ := heatSmooth w ε (liftE d z)

theorem bil_le {d : ℕ} (T : Eucl d →L[ℝ] Eucl d →L[ℝ] ℝ) (u v : Eucl d) :
    |T u v| ≤ ‖T‖ * ‖u‖ * ‖v‖ := by
  have := T.le_opNorm₂ u v
  simpa [Real.norm_eq_abs] using this

theorem norm_single_one {d : ℕ} (p : Fin d) : ‖(EuclideanSpace.single p (1 : ℝ) : Eucl d)‖ = 1 := by
  simp

theorem Gc_periodic (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (w : Torus d → ℝ) (ε : ℝ≥0)
    {n : Eucl d} (hn : liftE d n = 0) (z : Eucl d) :
    Gc d hd a ha w ε (z + n) = Gc d hd a ha w ε z := by
  simp only [Gc, liftE_add, hn, add_zero]

theorem D2Gc_eq_of_liftE (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (w : Torus d → ℝ) (ε : ℝ≥0)
    {z z' : Eucl d} (h : liftE d z = liftE d z') :
    fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) z = fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) z' := by
  have hn : liftE d (z' - z) = 0 := by rw [liftE_sub, h, sub_self]
  have : z' = z + (z' - z) := by abel
  rw [this]
  exact (fderiv_periodic (fderiv_periodic (fun x => Gc_periodic d hd a ha w ε hn x)) z).symm

theorem D2Gc_symm (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (z u v : Eucl d) :
    fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) z u v = fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) z v u := by
  refine second_derivative_symmetric (f := Gc d hd a ha w ε) (f' := fderiv ℝ (Gc d hd a ha w ε)) (x := z)
    (fun y => ((Gc_diff1 d hd a ha hw ε hε) y).hasFDerivAt) ?_ u v
  exact ((Gc_diff2 d hd a ha hw ε hε) z).hasFDerivAt

theorem D2Gc_split (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (z : Eucl d) :
    fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) z =
      fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) z + fderiv ℝ (fderiv ℝ (Wc d w ε)) z := by
  rw [fderiv_Gc d hd a ha hw ε hε]
  exact fderiv_add (gt_differentiable2 d hd a ha ε hε z) (wt_diff hw ε hε z).2

theorem W_hess_bound {d : ℕ} {w : Torus d → ℝ} (hw : IsSmoothTorus w) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ (ε : ℝ≥0) (y u v : Eucl d),
      |fderiv ℝ (fderiv ℝ (Wc d w ε)) y u v| ≤ Cw * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC⟩ := heatSmooth_c2_bound hw
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ (Wc d w 0)) 0)) (hC 0 0).2.2
  refine ⟨C, hC0, fun ε y u v => ?_⟩
  refine (bil_le _ u v).trans ?_
  have := (hC ε y).2.2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (norm_nonneg _)) (norm_nonneg _)

theorem Gc_trace (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (z : Eucl d) :
    ∑ p, fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) z (EuclideanSpace.single p 1)
        (EuclideanSpace.single p 1) =
      -a * (hk d (ε : ℝ) (liftE d z) - 1) +
        ∑ p, fderiv ℝ (fderiv ℝ (Wc d w ε)) z (EuclideanSpace.single p 1)
          (EuclideanSpace.single p 1) := by
  rw [← gt_lap d hd a ha ε hε z, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [D2Gc_split d hd a ha hw ε hε z]
  simp

theorem gaussE_le_hk (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (z : Eucl d) :
    gaussE d τ z ≤ hk d τ (liftE d z) := by
  have h := hk_liftE_poisson d hτ z
  have := le_hasSum h (0 : Fin d → ℤ) (fun n _ => gaussE_nonneg d hτ _)
  simpa [nE_zero] using this

theorem hk_neg (d : ℕ) (τ : ℝ) (x : Torus d) : hk d τ (-x) = hk d τ x := by
  obtain ⟨hl, _⟩ := torusRep_spec d x
  rw [← hl, ← liftE_neg, hk_liftE_cos, hk_liftE_cos]
  refine tsum_congr fun k => ?_
  rw [phase_neg, Real.cos_neg]

theorem hk_close (d : ℕ) {ε : ℝ} (hε : 0 < ε) {ρ : Eucl d} (hρ : ‖ρ‖ ≤ 2 * Real.sqrt ε) :
    (4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-1) * (Real.sqrt ε) ^ (-(d : ℝ)) ≤
      hk d ε (liftE d ρ) := by
  refine le_trans ?_ (gaussE_le_hk d hε ρ)
  unfold gaussE
  have h1 : Real.exp (-1) ≤ Real.exp (-(‖ρ‖ ^ 2 / (4 * ε))) := by
    apply Real.exp_le_exp.2
    have : ‖ρ‖ ^ 2 ≤ 4 * ε := by
      have := pow_le_pow_left₀ (norm_nonneg _) hρ 2
      rw [mul_pow, Real.sq_sqrt hε.le] at this
      linarith
    have h2 : ‖ρ‖ ^ 2 / (4 * ε) ≤ 1 := by rw [div_le_one (by positivity)]; exact this
    linarith
  have h2 : (4 * Real.pi * ε) ^ (-((d : ℝ) / 2)) = (4 * Real.pi) ^ (-((d : ℝ) / 2)) * (Real.sqrt ε) ^ (-(d : ℝ)) := by
    rw [Real.mul_rpow (by positivity) hε.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]
    congr 2
    ring
  rw [h2]
  have h3 : 0 ≤ (4 * Real.pi) ^ (-((d : ℝ) / 2)) * (Real.sqrt ε) ^ (-(d : ℝ)) := by positivity
  calc _ = ((4 * Real.pi) ^ (-((d : ℝ) / 2)) * (Real.sqrt ε) ^ (-(d : ℝ))) * Real.exp (-1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h3

end
end UniformLSI.Lib.MobCurv
