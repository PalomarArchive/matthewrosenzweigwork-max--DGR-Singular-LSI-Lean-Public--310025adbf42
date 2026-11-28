import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.LawVariance
import Tablet.PhysicalEnergy
import RieszPoincare.Defs.EuclidModulatedLaw
import RieszPoincare.Providers.SealWell.Main
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem cor_prescribed_well_DRAFT (d : ℕ) (hd : 2 ≤ d) (s bds B lam Lam C0 : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC0 : 0 ≤ C0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ V : OneParticle d → ℝ, LocallyLipschitz V →
      ∀ x₀ : OneParticle d,
        (∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
          ∀ ξ : OneParticle d,
          ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) →
        (∀ᵐ x, lam * ‖x - x₀‖ ^ 2 - C0 ≤ inner ℝ (x - x₀) (gradient V x)) →
        let Q := EuclidModulatedLaw (N := N)
          (fun x => (ReferencePartition V (fun _ => 1))⁻¹ * Real.exp (-V x)) s bds β
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance Q f ≤ C * PhysicalEnergy Q f := by
  exact RieszPoincare.Providers.EuclidWellCor.cor_prescribed_well_of_micro RieszPoincare.Providers.SealWell.micro d hd s bds B lam Lam C0 hs hsd hb hlam hLam hC0

end RieszPoincareDraft
