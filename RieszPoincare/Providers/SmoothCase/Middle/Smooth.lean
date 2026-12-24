module

public import RieszPoincare.Providers.SmoothCase.Middle.Cells
public import RieszPoincare.Providers.SmoothCase.Defs

@[expose] public section

set_option autoImplicit false

/-!
# Smoothness of the cube bumps and of the occupation numbers

The lift of `ψ_Q` is the trigonometric expression
`z ↦ ∏_k φ(sin²(π(z_k - ĉ_k)) / sin²(π R/2))` (`psiQ_coe`), hence `C^∞`; consequently the
occupation number `n_Q` is in the smooth core `SmoothCore d N` (`nQ_mem_smoothCore`), as needed
for the integrations by parts of the core of `eq:middle` (source L929–L933: `ψ_Q` smooth).
-/

open Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.Middle

variable {d : ℕ}

/-- `sin²(π ‖t‖_{𝕋}) = sin²(π t)`. -/
lemma sin_sq_pi_norm_coe (t : ℝ) :
    Real.sin (π * ‖(t : UnitAddCircle)‖) ^ 2 = Real.sin (π * t) ^ 2 := by
  rw [UnitAddCircle.norm_eq]
  have h1 : Real.sin (π * |t - round t|) ^ 2 = Real.sin (π * (t - round t)) ^ 2 := by
    rcases le_or_gt 0 (t - round t) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, Real.sin_neg, neg_sq]
  rw [h1, mul_sub, mul_comm π ((round t : ℤ) : ℝ), Real.sin_sub_int_mul_pi, mul_pow,
    ← sq_abs ((-1 : ℝ) ^ round t), abs_neg_one_zpow, one_pow, one_mul]

/-- The real centre `ĉ_k = (κ_k - 1/2) 2^{-i}`. -/
noncomputable def cellCenterReal (i : ℕ) (κ : Fin d → ℤ) (k : Fin d) : ℝ :=
  ((κ k : ℝ) - 1 / 2) / 2 ^ i

/-- The lift of `ψ_Q`. -/
lemma psiQ_coe (i : ℕ) (κ : Fin d → ℤ) (z : Fin d → ℝ) :
    psiQ d i κ (fun k => (z k : UnitAddCircle)) =
      ∏ k, bumpProfile (Real.sin (π * (z k - cellCenterReal i κ k)) ^ 2 /
        Real.sin (π / 2 ^ (i + 1)) ^ 2) := by
  unfold psiQ cellCenter cellCenterReal
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← AddCircle.coe_sub, sin_sq_pi_norm_coe]

/-- The lifted occupation number `y ↦ n_Q(X(y))` is `C^∞`: `n_Q ∈ SmoothCore d N`. -/
theorem nQ_mem_smoothCore {N : ℕ} (i : ℕ) (κ : Fin d → ℤ) :
    (fun X : Configuration d N => nQ d i κ X) ∈ SmoothCore d N := by
  show ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N × Fin d) =>
    nQ d i κ (ConfigurationLift d N y))
  have hrw : (fun y : EuclideanSpace ℝ (Fin N × Fin d) => nQ d i κ (ConfigurationLift d N y)) =
      fun y => ∑ l : Fin N, ∏ k, bumpProfile
        (Real.sin (π * (y (l, k) - cellCenterReal i κ k)) ^ 2 /
          Real.sin (π / 2 ^ (i + 1)) ^ 2) := by
    funext y
    unfold nQ
    refine Finset.sum_congr rfl fun l _ => ?_
    exact psiQ_coe i κ (fun k => y (l, k))
  rw [hrw]
  refine ContDiff.sum fun l _ => contDiff_prod fun k _ => contDiff_bumpProfile.comp ?_
  refine ContDiff.div_const ?_ _
  refine (Real.contDiff_sin.comp (contDiff_const.mul ?_)).pow 2
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (l, k)).contDiff).sub contDiff_const

end RieszPoincare.Providers.SmoothCase.Middle
