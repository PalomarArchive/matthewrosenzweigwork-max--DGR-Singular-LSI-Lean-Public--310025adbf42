module

public import Tablet.CanonicalLaw
public import Tablet.SmoothCore
public import Tablet.CoordinateGradient
public import Tablet.BackgroundPairMean
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import RieszPoincare.Defs.torusProj
public import RieszPoincare.Providers.SealPi.Main

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem th_pi_DRAFT (d : ℕ) (hd : 2 ≤ d) (s a B κ : ℝ)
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
  exact RieszPoincare.Providers.TorusPI.th_pi_of_middle RieszPoincare.Providers.SealPi.middle d hd s a B κ hs hsd ha

end RieszPoincareDraft
