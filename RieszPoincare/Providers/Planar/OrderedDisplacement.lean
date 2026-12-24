module

/-
Graph node `lem:periodic-bulk-cube#ordered-displacement` (App. A, L4665–L4689): the
coordinatewise-ordered displacement does not bring pairs closer along the segment
`X_t = (1-t) X + t V`, `0 ≤ t ≤ 1/2`.
Here `z = x_i - x_j` and `w = v_i - v_j`; the prescribed coordinate orders with gaps `γ`
give `γ |z_a| ≤ w_a z_a` for each coordinate `a`.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.Planar

open Finset

variable {d : ℕ}

lemma euclid_norm_le_sum_abs (z : EuclideanSpace ℝ (Fin d)) : ‖z‖ ≤ ∑ a, |z a| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun a _ => abs_nonneg _)]
  calc ∑ a, ‖z a‖ ^ 2 = ∑ a, |z a| ^ 2 := by simp [Real.norm_eq_abs]
    _ ≤ (∑ a, |z a|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => abs_nonneg _

/-- `(v_i - v_j)·z ≥ γ |z|` under the coordinatewise order condition. -/
theorem ordered_displacement_inner (γ : ℝ) (hγ : 0 ≤ γ) (z w : EuclideanSpace ℝ (Fin d))
    (hzw : ∀ a, γ * |z a| ≤ w a * z a) : γ * ‖z‖ ≤ inner ℝ w z := by
  have hin : inner ℝ w z = ∑ a, w a * z a := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hin]
  calc γ * ‖z‖ ≤ γ * ∑ a, |z a| := mul_le_mul_of_nonneg_left (euclid_norm_le_sum_abs z) hγ
    _ = ∑ a, γ * |z a| := Finset.mul_sum _ _ _
    _ ≤ ∑ a, w a * z a := Finset.sum_le_sum fun a _ => hzw a

/-- **`lem:periodic-bulk-cube#ordered-displacement`** (segment form):
`|(1-t) z + t w| ≥ (1-t)|z| + t γ` for `0 ≤ t ≤ 1` and `z ≠ 0`. -/
theorem ordered_displacement_segment (γ : ℝ) (hγ : 0 ≤ γ) (z w : EuclideanSpace ℝ (Fin d))
    (hzw : ∀ a, γ * |z a| ≤ w a * z a) (hz : z ≠ 0) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * ‖z‖ + t * γ ≤ ‖(1 - t) • z + t • w‖ := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hinner := ordered_displacement_inner γ hγ z w hzw
  have hcs : inner ℝ ((1 - t) • z + t • w) z ≤ ‖(1 - t) • z + t • w‖ * ‖z‖ :=
    real_inner_le_norm _ _
  have hexp : inner ℝ ((1 - t) • z + t • w) z = (1 - t) * ‖z‖ ^ 2 + t * inner ℝ w z := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hexp] at hcs
  have : ((1 - t) * ‖z‖ + t * γ) * ‖z‖ ≤ ‖(1 - t) • z + t • w‖ * ‖z‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hinner ht0]
  exact le_of_mul_le_mul_right this hzpos

/-- Consequences used for the potential: for `0 ≤ t ≤ 1/2`, a pair with `|z| ≤ γ` does not
get closer, and a pair with `|z| > γ` stays at distance at least `γ/2`. -/
theorem ordered_displacement_pair (γ : ℝ) (hγ : 0 ≤ γ) (z w : EuclideanSpace ℝ (Fin d))
    (hzw : ∀ a, γ * |z a| ≤ w a * z a) (hz : z ≠ 0) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (‖z‖ ≤ γ → ‖z‖ ≤ ‖(1 - t) • z + t • w‖) ∧
    (γ < ‖z‖ → γ / 2 ≤ ‖(1 - t) • z + t • w‖) := by
  have h := ordered_displacement_segment γ hγ z w hzw hz t ht0 (by linarith)
  constructor
  · intro hle; nlinarith
  · intro hlt; nlinarith

end RieszPoincare.Providers.Planar
