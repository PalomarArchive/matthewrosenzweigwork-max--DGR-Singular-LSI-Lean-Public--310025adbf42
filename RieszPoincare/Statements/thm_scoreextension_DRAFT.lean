module

public import Tablet.CanonicalLaw
public import Tablet.SmoothCore
public import Tablet.CoordinateGradient
public import Tablet.BackgroundPairMean
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import RieszPoincare.Defs.torusProj
public import RieszPoincare.Providers.SealScore.Main

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem thm_scoreextension_DRAFT (d : ℕ) (hd : 2 ≤ d) (s a B L κ α : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ),
        ∫ x, Real.exp (b x) = 1 →
        (∀ x, b x = b₁ x + b₂ x + b₃ x + c₀) →
        LipschitzWith L.toNNReal (b₁ ∘ torusProj d) →
        LipschitzWith L.toNNReal (b₂ ∘ torusProj d) →
        LipschitzWith L.toNNReal (b₃ ∘ torusProj d) →
        -- `Δ b₁ ≥ -κ` in distributions (tested on the periodic lift)
        (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∀ x, 0 ≤ φ x) →
          -κ * ∫ x, φ x ≤ ∫ x, b₁ (torusProj d x) *
            ∑ k, fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x
              (EuclideanSpace.single k 1)) →
        -- `D² b₂ ≤ κ I` in distributions (tested on the periodic lift, every direction)
        (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∀ x, 0 ≤ φ x) → ∀ ξ : EuclideanSpace ℝ (Fin d),
          ∫ x, b₂ (torusProj d x) * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ
            ≤ κ * ‖ξ‖ ^ 2 * ∫ x, φ x) →
        -- third term: `b₃ = 0`, or the `α` alternative
        (b₃ = 0 ∨
          (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ (b₃ ∘ torusProj d) ∧
              ∀ x y, ‖fderiv ℝ (b₃ ∘ torusProj d) x - fderiv ℝ (b₃ ∘ torusProj d) y‖
                ≤ L * ‖x - y‖ ^ α))) →
        let P := CanonicalLaw (N := N) (RieszKernel d s a 0) (fun x => Real.exp (b x)) β
        ∀ f ∈ SmoothCore d N,
          variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P := by
  exact RieszPoincare.Providers.TorusPI.thm_scoreextension_of_middle RieszPoincare.Providers.SealScore.middle d hd s a B L κ α hs hsd ha hL

end RieszPoincareDraft
