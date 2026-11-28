import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.LawVariance
import Tablet.PhysicalEnergy
import RieszPoincare.Providers.SealBProf.Main
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem thm_boundedprofile_DRAFT (d : ℕ) (hd : 2 ≤ d) (s bds : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds) :
    -- sufficiency: `C_P(q dx) ≤ C₁` gives a uniform labeled inequality
    (∀ B L C₁ κ α : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ b : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal b → ∫ x, Real.exp (b x) = 1 →
        ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            ∀ ξ : OneParticle d,
            -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, b x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
         (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ b ∧
              ∀ x y, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ L * ‖x - y‖ ^ α))) →
        let q := ReferenceLaw (fun x => -b x) (fun _ => 1)
        (∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance q h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂q) →
        let P := GibbsLaw (N := N) q s (s * bds * β) 0
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f) ∧
    -- converse: `C_P(q dx) = ∞` gives `C_P(ℙ) = ∞` for each `N ≥ 2` and finite `β ≥ 0`
    (∀ L κ α : ℝ, ∀ b : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal b →
        ∫ x, Real.exp (b x) = 1 →
        ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
            ∀ ξ : OneParticle d,
            -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, b x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
         (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ b ∧
              ∀ x y, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ L * ‖x - y‖ ^ α))) →
        let q := ReferenceLaw (fun x => -b x) (fun _ => 1)
        (¬ ∃ C₁ : ℝ, ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance q h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂q) →
        ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
          ¬ ∃ C : ℝ, ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
            LawVariance (GibbsLaw (N := N) q s (s * bds * β) 0) f ≤
              C * PhysicalEnergy (GibbsLaw (N := N) q s (s * bds * β) 0) f) := by
  exact RieszPoincare.Providers.BoundedProfile.thm_boundedprofile_of_remaining RieszPoincare.Providers.BPBulkWire.wholeSpaceBulk RieszPoincare.Providers.BPBulkWire.fixedNGap RieszPoincare.Providers.SealBProf.fixedLevel RieszPoincare.Providers.SealBProf.intermediate RieszPoincare.Providers.BPExclusion.bpMicroExclusion d hd s bds hs hsd hb

end RieszPoincareDraft
