import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.LawVariance
import Tablet.PhysicalEnergy
import RieszPoincare.Defs.EuclidModulatedLaw
import RieszPoincare.Defs.EuclidLiteralModulatedLaw
import RieszPoincare.Providers.AgreeEuclid.Agree
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- Agreement under the hypotheses of Corollary 3.2(2) (main L1771–1772): `μ = e^m`, `m`
globally Lipschitz, with either regularity alternative of Theorem 1.6; the one-particle
inequality is not needed (the zero-gap converse uses the same law). Every `N ≥ 2`, `β ≥ 0`. -/
theorem euclidModulatedLaw_agree_gap_DRAFT (d : ℕ) (hd : 2 ≤ d) (s bds : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds) :
    ∀ L κ α : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
    ∀ m : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal m → ∫ x, Real.exp (m x) = 1 →
      ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
          ∀ ξ : OneParticle d,
          -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, m x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
       (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
          (0 < α → Differentiable ℝ m ∧
            ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ L * ‖x - y‖ ^ α))) →
      EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β =
        EuclidLiteralModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β := by
  exact RieszPoincare.Providers.AgreeEuclid.euclidModulatedLaw_agree_gap d hd s bds hs hsd hb

end RieszPoincareDraft
