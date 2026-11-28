import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.LawVariance
import Tablet.PhysicalEnergy
import RieszPoincare.Providers.TagEuclid.Main
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem pr_tag_euclid_DRAFT (d : ℕ) (hd : 2 ≤ d) (s bds B K : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds) :
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ q : OneParticle d → ℝ, Measurable q → (∀ x, 0 ≤ q x) → ∫ x, q x = 1 →
      (∀ᵐ x, ∫ y, bds * ‖x - y‖ ^ (-s) * q y ≤ K) →
      let ν := ReferenceLaw (fun _ => 0) q
      let P := GibbsLaw (N := N) ν s (s * bds * β) 0
      (∀ i : Fin N,
        ENNReal.ofReal (Real.exp (-B * K * Real.exp (B * K))) • ν ≤
          P.map (fun X => ParticlePosition X i) ∧
        P.map (fun X => ParticlePosition X i) ≤ ENNReal.ofReal (Real.exp (B * K)) • ν) ∧
      (∀ C : ℝ, 0 ≤ C →
        (∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f) →
        ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance ν h ≤ Real.exp (B * K * (1 + Real.exp (B * K))) * C * ∫ x, ‖gradient h x‖ ^ 2 ∂ν) := by
  exact RieszPoincare.Providers.TagEuclid.pr_tag_euclid d hd s bds B K hs hsd hb

end RieszPoincareDraft
