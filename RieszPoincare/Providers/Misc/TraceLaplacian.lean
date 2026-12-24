module

public import RieszPoincare.Providers.Convex.LiftEquivalence

@[expose] public section

/-!


Encoding: exactly the `Δ b₁ ≥ -κ'` hypothesis of the frozen `thm_scoreextension_DRAFT`
(tested on the periodic lift against nonnegative `C_c^∞` functions), with `κ' = d κ`:
`-(d κ) ∫ φ ≤ ∫ b(torusProj x) Σ_k ∂²_{e_k} φ(x) dx`.
Proof: sum the `ξ = e_k` instances of the directional distributional bound (`‖e_k‖ = 1`),
exchanging the finite sum with the integral (each term is continuous with compact support).
-/

open MeasureTheory
open scoped ContDiff

namespace RieszPoincare.Providers.Misc

/-- From the frozen directional distributional encoding of `D²b ≥ -κ I` (continuous `b`) to the
frozen `Δb ≥ -(dκ)` encoding of `thm_scoreextension_DRAFT`. -/
theorem laplacian_lower_of_distrib (d : ℕ) (b : UnitAddTorus (Fin d) → ℝ) (hb : Continuous b)
    (κ : ℝ)
    (H : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → ∀ ξ : EuclideanSpace ℝ (Fin d),
        -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤
          ∫ x, b (RieszPoincareDraft.torusProj d x) * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) :
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      -((d : ℝ) * κ) * ∫ x, φ x ≤ ∫ x, b (RieszPoincareDraft.torusProj d x) *
        ∑ k, fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x
          (EuclideanSpace.single k 1) := by
  intro φ hφ hφc hφ0
  have hbc : Continuous fun x => b (RieszPoincareDraft.torusProj d x) :=
    hb.comp (Convex.continuous_torusProj d)
  have hint : ∀ k : Fin d, Integrable fun x => b (RieszPoincareDraft.torusProj d x) *
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single k 1) := fun k =>
    (hbc.mul (Convex.continuous_dir2 hφ _)).integrable_of_hasCompactSupport
      (Convex.hasCompactSupport_dir2 hφc _).mul_left
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ => hint k]
  have hk : ∀ k : Fin d, -κ * ∫ x, φ x ≤ ∫ x, b (RieszPoincareDraft.torusProj d x) *
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single k 1) := fun k => by
    have := H φ hφ hφc hφ0 (EuclideanSpace.single k 1)
    simpa using this
  calc -((d : ℝ) * κ) * ∫ x, φ x = ∑ _k : Fin d, -κ * ∫ x, φ x := by
        simp [Finset.sum_const]; ring
    _ ≤ _ := Finset.sum_le_sum fun k _ => hk k

/-- **Trace corollary for `th:pi`**: if `x ↦ b(x mod ℤ^d) + κ/2 ‖x‖²` is convex on `ℝ^d`
(`b` continuous), then `Δ b ≥ -(d κ)` in exactly the encoding of the frozen
`thm_scoreextension_DRAFT`'s `Δ b₁ ≥ -κ'` hypothesis (with `κ' = d κ`). -/
theorem laplacian_lower_of_convex_lift (d : ℕ) (b : UnitAddTorus (Fin d) → ℝ)
    (hb : Continuous b) (κ : ℝ)
    (hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) =>
      b (RieszPoincareDraft.torusProj d x) + κ / 2 * ‖x‖ ^ 2)) :
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      -((d : ℝ) * κ) * ∫ x, φ x ≤ ∫ x, b (RieszPoincareDraft.torusProj d x) *
        ∑ k, fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x
          (EuclideanSpace.single k 1) :=
  laplacian_lower_of_distrib d b hb κ ((Convex.semiconvex_lift_iff d b hb κ).1 hconv)

end RieszPoincare.Providers.Misc
