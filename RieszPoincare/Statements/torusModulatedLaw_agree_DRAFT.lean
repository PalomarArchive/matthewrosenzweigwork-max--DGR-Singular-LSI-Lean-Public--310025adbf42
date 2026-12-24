module

public import Tablet.CanonicalLaw
public import Tablet.SmoothCore
public import Tablet.CoordinateGradient
public import Tablet.BackgroundPairMean
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import RieszPoincare.Defs.torusProj
public import RieszPoincare.Defs.TorusModulatedLaw
public import RieszPoincare.Defs.TorusLiteralModulatedLaw
public import RieszPoincare.Providers.Convex.Agree

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- Agreement of the expanded (3.6) and literal (3.5)–(3.7) modulated laws on `𝕋^d`, under the
hypotheses of Corollary 3.2(1) (main L1770), for every `N ≥ 2` and finite `β ≥ 0`. -/
theorem torusModulatedLaw_agree_DRAFT (d : ℕ) (hd : 2 ≤ d) (s a κ : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
    ∀ m : UnitAddTorus (Fin d) → ℝ, Continuous m →
      ∫ x, Real.exp (m x) = 1 →
      ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin d) => m (torusProj d x) + κ / 2 * ‖x‖ ^ 2) →
      TorusModulatedLaw (N := N) (fun x => Real.exp (m x)) s a β =
        TorusLiteralModulatedLaw (N := N) (fun x => Real.exp (m x)) s a β := by
  exact RieszPoincare.Providers.Convex.torusModulatedLaw_agree d hd s a κ hs hsd ha

end RieszPoincareDraft
