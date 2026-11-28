import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.LawVariance
import Tablet.PhysicalEnergy
import RieszPoincare.Defs.EuclidModulatedLaw
import RieszPoincare.Defs.EuclidLiteralModulatedLaw
import RieszPoincare.Providers.Well.Agree
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- Agreement under the hypotheses of Corollary 3.2(3) (main L1773–1774): `μ = Z_V⁻¹e^{-V}`
with `V` satisfying (1.10). Every `N ≥ 2`, `β ≥ 0`. -/
theorem euclidModulatedLaw_agree_well_DRAFT (d : ℕ) (hd : 2 ≤ d) (s bds lam Lam C0 : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC0 : 0 ≤ C0) :
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
    ∀ V : OneParticle d → ℝ, LocallyLipschitz V →
    ∀ x₀ : OneParticle d,
      (∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        ∀ ξ : OneParticle d,
        ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) →
      (∀ᵐ x, lam * ‖x - x₀‖ ^ 2 - C0 ≤ inner ℝ (x - x₀) (gradient V x)) →
      EuclidModulatedLaw (N := N)
          (fun x => (ReferencePartition V (fun _ => 1))⁻¹ * Real.exp (-V x)) s bds β =
        EuclidLiteralModulatedLaw (N := N)
          (fun x => (ReferencePartition V (fun _ => 1))⁻¹ * Real.exp (-V x)) s bds β := by
  exact RieszPoincare.Providers.Well.euclidModulatedLaw_agree_well d hd s bds lam Lam C0 hs hsd hb hlam hLam hC0

end RieszPoincareDraft
