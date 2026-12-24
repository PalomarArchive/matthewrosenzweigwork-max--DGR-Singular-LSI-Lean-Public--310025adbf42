module

public import Mathlib

@[expose] public section

/-!
# Hessian of `‖y‖ ^ p` on Euclidean space

Helper lemmas for the frozen Kraichnan–Riesz pilot (`RieszPilot.KraichnanRieszContraction`).
-/

open scoped RealInnerProductSpace

namespace RieszPilot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
lemma norm_rpow_eq_norm_sq_rpow (p : ℝ) (y : E) : ‖y‖ ^ p = (‖y‖ ^ 2) ^ (p / 2) := by
  rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg y)]
  congr 1; ring

/-- First derivative of `‖y‖ ^ p` away from the origin. -/
lemma hasFDerivAt_norm_rpow (p : ℝ) {y : E} (hy : y ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖ ^ p) ((p * ‖y‖ ^ (p - 2)) • innerSL ℝ y) y := by
  have hne : ‖y‖ ^ 2 ≠ 0 := by positivity
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.rpow_const (p := p / 2) (Or.inl hne)
  simp_rw [← norm_rpow_eq_norm_sq_rpow] at h
  have e : (‖y‖ ^ 2) ^ (p / 2 - 1) = ‖y‖ ^ (p - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg y)]; congr 1; ring
  rw [e] at h
  convert h using 1
  module

/-- Second derivative of `‖y‖ ^ p` away from the origin, as a bilinear form. -/
lemma fderiv_fderiv_norm_rpow_apply (p : ℝ) {z : E} (hz : z ≠ 0) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun y : E => ‖y‖ ^ p)) z u v
      = p * ‖z‖ ^ (p - 2) * ⟪u, v⟫ + p * (p - 2) * ‖z‖ ^ (p - 4) * ⟪z, u⟫ * ⟪z, v⟫ := by
  have hloc : fderiv ℝ (fun y : E => ‖y‖ ^ p)
      =ᶠ[nhds z] fun y => (p * ‖y‖ ^ (p - 2)) • innerSL ℝ y := by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    exact (hasFDerivAt_norm_rpow p hy).fderiv
  have hG := ((hasFDerivAt_norm_rpow (p - 2) hz).const_mul p).fun_smul
    (innerSL ℝ (E := E)).hasFDerivAt
  rw [hloc.fderiv_eq, hG.fderiv]
  have e : p - 2 - 2 = p - 4 := by ring
  simp only [e, add_apply, smul_apply, innerSL_apply_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have hi : ∀ a b : E, innerSL ℝ a b = ⟪a, b⟫ := fun _ _ => rfl
  rw [hi u v, hi z v]
  ring

/-- Finite-sum algebra for the Frobenius pairing of `I − a w⊗w` against `A I + B w⊗w`
when `w` is a unit vector. -/
lemma sum_sum_proj_pairing (d : ℕ) (w : Fin d → ℝ) (hw : ∑ i, w i ^ 2 = 1) (K a A B : ℝ) :
    ∑ i, ∑ j, K * ((1 : Matrix (Fin d) (Fin d) ℝ) i j - a * w i * w j)
        * (A * (1 : Matrix (Fin d) (Fin d) ℝ) i j + B * w i * w j)
      = K * (A * d + B - a * A - a * B) := by
  have hterm : ∀ i j, K * ((1 : Matrix (Fin d) (Fin d) ℝ) i j - a * w i * w j)
        * (A * (1 : Matrix (Fin d) (Fin d) ℝ) i j + B * w i * w j)
      = K * A * (if i = j then 1 else 0) + K * (B - a * A) * (if i = j then w i * w j else 0)
        - K * a * B * (w i ^ 2 * w j ^ 2) := by
    intro i j
    rw [Matrix.one_apply]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [← sq, ← Finset.sum_mul, hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

end RieszPilot
