module

public import RieszPoincare.Providers.SmoothCase.ScoreWire.Main
public import RieszPoincare.Providers.Mollify.Main
public import RieszPoincare.Providers.Misc.TraceLaplacian
public import RieszPoincare.Providers.Convex.BackgroundBounds
public import Tablet.CanonicalLaw
public import Tablet.SmoothCore
public import Tablet.CoordinateGradient
public import Tablet.BackgroundPairMean
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import RieszPoincare.Defs.torusProj

@[expose] public section

set_option autoImplicit false

/-!
# `thm:scoreextension` and `th:pi`, conditional only on `eq:middle` (`MiddleStmt`)

* `thm_scoreextension_of_middle`: the frozen type of `thm_scoreextension_DRAFT` (bytes copied
  verbatim), from `Mollify.scoreExtension_of_smooth` and `ScoreWire.scoreExtensionSmooth_of_middle`.
* `th_pi_of_middle`: the frozen type of `th_pi_DRAFT` (bytes copied verbatim).  Graph nodes
  `th:pi#hypothesis-transfer` and `th:pi#apply-scoreextension` (source L1584–L1588): apply
  `thm:scoreextension` with `b₁ = b`, `b₂ = b₃ = 0`, `c₀ = 0`, Lipschitz constant `√d |κ| / 2`
  (`eq:torus-background-bounds`, `Convex.torus_background_bounds`) and Laplacian constant `d κ`
  (trace corollary `Misc.laplacian_lower_of_convex_lift`); `κ ≥ 0` makes `b₂ = 0` admissible.
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincare.Providers.TorusPI

open RieszPoincareDraft
open RieszPoincare.Providers.SmoothCase (MiddleStmt)

/-- Provider for the frozen `thm_scoreextension_DRAFT`, conditional on `eq:middle`. -/
theorem thm_scoreextension_of_middle (h : MiddleStmt) (d : ℕ) (hd : 2 ≤ d) (s a B L κ α : ℝ)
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
  exact RieszPoincare.Providers.Mollify.scoreExtension_of_smooth
    (RieszPoincare.Providers.SmoothCase.ScoreWire.scoreExtensionSmooth_of_middle h)
    d hd s a B L κ α hs hsd ha hL

/-- Provider for the frozen `th_pi_DRAFT`, conditional on `eq:middle`. -/
theorem th_pi_of_middle (h : MiddleStmt) (d : ℕ) (hd : 2 ≤ d) (s a B κ : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ b : UnitAddTorus (Fin d) → ℝ, Continuous b →
        ∫ x, Real.exp (b x) = 1 →
        ConvexOn ℝ Set.univ
          (fun x : EuclideanSpace ℝ (Fin d) => b (torusProj d x) + κ / 2 * ‖x‖ ^ 2) →
        let P := CanonicalLaw (N := N) (RieszKernel d s a 0) (fun x => Real.exp (b x)) β
        ∀ f ∈ SmoothCore d N,
          variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P := by
  obtain ⟨C, hC0, hC⟩ := thm_scoreextension_of_middle h d hd s a B
    (Real.sqrt d * |κ| / 2) ((d : ℝ) * κ) 0 hs hsd ha (by positivity)
  refine ⟨C, hC0, ?_⟩
  intro N hN β hβ hβB b hb hnorm hconv
  obtain ⟨hκ, hlip, -⟩ :=
    RieszPoincare.Providers.Convex.torus_background_bounds d (by omega) b hb κ hnorm hconv
  have hlip' : LipschitzWith (Real.sqrt d * |κ| / 2).toNNReal (b ∘ torusProj d) := by
    rw [abs_of_nonneg hκ]; exact hlip
  have hzero : LipschitzWith (Real.sqrt d * |κ| / 2).toNNReal
      ((0 : UnitAddTorus (Fin d) → ℝ) ∘ torusProj d) :=
    (LipschitzWith.const (0 : ℝ)).weaken bot_le
  refine hC N hN β hβ hβB b b 0 0 0 hnorm (fun x => by simp) hlip' hzero hzero
    (RieszPoincare.Providers.Misc.laplacian_lower_of_convex_lift d b hb κ hconv) ?_ (Or.inl rfl)
  intro φ _ _ hφ0 ξ
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hκ) (sq_nonneg _))
    (integral_nonneg hφ0)

end RieszPoincare.Providers.TorusPI
