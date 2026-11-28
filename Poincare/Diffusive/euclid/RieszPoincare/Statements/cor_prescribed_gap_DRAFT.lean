import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.LawVariance
import Tablet.PhysicalEnergy
import RieszPoincare.Defs.EuclidModulatedLaw
import RieszPoincare.Providers.SealCPGap.Main
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem cor_prescribed_gap_DRAFT (d : ℕ) (hd : 2 ≤ d) (s bds : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds) :
    (∀ B L C₁ κ α : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ m : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal m → ∫ x, Real.exp (m x) = 1 →
        ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            ∀ ξ : OneParticle d,
            -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, m x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
         (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ m ∧
              ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ L * ‖x - y‖ ^ α))) →
        let ρ := ReferenceLaw (fun x => -m x) (fun _ => 1)
        (∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance ρ h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂ρ) →
        let Q := EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance Q f ≤ C * PhysicalEnergy Q f) ∧
    (∀ L κ α : ℝ, ∀ m : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal m →
        ∫ x, Real.exp (m x) = 1 →
        ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            ∀ ξ : OneParticle d,
            -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, m x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
         (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ m ∧
              ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ L * ‖x - y‖ ^ α))) →
        let ρ := ReferenceLaw (fun x => -m x) (fun _ => 1)
        (¬ ∃ C₁ : ℝ, ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance ρ h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂ρ) →
        ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
          ¬ ∃ C : ℝ, ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
            LawVariance (EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β) f ≤
              C * PhysicalEnergy (EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β) f) := by
  exact RieszPoincare.Providers.CPGap.cor_prescribed_gap_of_remaining RieszPoincare.Providers.SealCPGap.wholeSpaceBulk RieszPoincare.Providers.SealCPGap.fixedNGap RieszPoincare.Providers.SealCPGap.fixedLevel RieszPoincare.Providers.SealCPGap.intermediate RieszPoincare.Providers.SealCPGap.micro d hd s bds hs hsd hb

end RieszPoincareDraft
