import Tablet.CanonicalLaw
import Tablet.SmoothCore
import Tablet.CoordinateGradient
import Tablet.BackgroundPairMean
import Mathlib.Analysis.Calculus.Gradient.Basic
import RieszPoincare.Defs.torusProj
import RieszPoincare.Defs.TorusModulatedLaw
import RieszPoincare.Providers.SealCor.Main
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem cor_prescribed_torus_DRAFT (d : ℕ) (hd : 2 ≤ d) (s a B κ : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ m : UnitAddTorus (Fin d) → ℝ, Continuous m →
        ∫ x, Real.exp (m x) = 1 →
        ConvexOn ℝ Set.univ
          (fun x : EuclideanSpace ℝ (Fin d) => m (torusProj d x) + κ / 2 * ‖x‖ ^ 2) →
        let Q := TorusModulatedLaw (N := N) (fun x => Real.exp (m x)) s a β
        ∀ f ∈ SmoothCore d N,
          variance f Q ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂Q := by
  exact RieszPoincare.Providers.TorusPI.cor_prescribed_torus_of_middle RieszPoincare.Providers.SealCor.middle d hd s a B κ hs hsd ha

end RieszPoincareDraft
