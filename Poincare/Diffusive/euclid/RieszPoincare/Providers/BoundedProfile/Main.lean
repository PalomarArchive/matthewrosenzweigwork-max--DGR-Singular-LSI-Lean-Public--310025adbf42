import RieszPoincare.Providers.BoundedProfile.Assembly
import RieszPoincare.Providers.BoundedProfile.Converse
import RieszPoincare.Providers.BoundedProfile.MollifyReference
import RieszPoincare.Providers.BoundedProfile.FailingTest

set_option autoImplicit false

/-!
# `thm:boundedprofile` with the proved parts discharged

* `thm_boundedprofile_of_smooth`: the frozen `thm_boundedprofile_DRAFT` type (script-copied
  verbatim) from `SufficiencySmoothStmt` alone (`#mollify-reference` = `mollifyReference`,
  `#converse` = `converse`).
* `thm_boundedprofile_of_open`: the frozen type from the open node `Prop`s of the smooth
  sufficiency proof (failing-test reduction taken as a conditional premise).
* `thm_boundedprofile_of_remaining`: the frozen type from the five remaining open nodes
  (`#failing-test-reduction` discharged by `failingTestReduction_of_parts`).
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincare.Providers.BoundedProfile

/-- **`thm:boundedprofile`** (frozen type) from the smooth-`b` sufficiency. -/
theorem thm_boundedprofile_of_smooth (hS : SufficiencySmoothStmt)
 (d : ℕ) (hd : 2 ≤ d) (s bds : ℝ)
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
              C * PhysicalEnergy (GibbsLaw (N := N) q s (s * bds * β) 0) f) :=
  thm_boundedprofile_of_parts (mollifyReference hS) converse d hd s bds hs hsd hb

/-- **`thm:boundedprofile`** (frozen type) from the open nodes of §4.7. -/
theorem thm_boundedprofile_of_open
    (hFT : WholeSpaceBulkStmt → FixedNGapStmt → BPFailingTestReductionStmt)
    (hWSB : WholeSpaceBulkStmt) (hFN : FixedNGapStmt) (hFL : BPFixedLevelExclusionStmt)
    (hIE : BPIntermediateExclusionStmt) (hME : BPMicroExclusionStmt)
 (d : ℕ) (hd : 2 ≤ d) (s bds : ℝ)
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
              C * PhysicalEnergy (GibbsLaw (N := N) q s (s * bds * β) 0) f) :=
  thm_boundedprofile_of_nodes hFT hWSB hFN hFL hIE hME mollifyReference converse
    d hd s bds hs hsd hb

/-- **`thm:boundedprofile`** (frozen type) from the five remaining open nodes of §4.7. -/
theorem thm_boundedprofile_of_remaining
    (hWSB : WholeSpaceBulkStmt) (hFN : FixedNGapStmt) (hFL : BPFixedLevelExclusionStmt)
    (hIE : BPIntermediateExclusionStmt) (hME : BPMicroExclusionStmt)
 (d : ℕ) (hd : 2 ≤ d) (s bds : ℝ)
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
              C * PhysicalEnergy (GibbsLaw (N := N) q s (s * bds * β) 0) f) :=
  thm_boundedprofile_of_open failingTestReduction_of_parts hWSB hFN hFL hIE hME
    d hd s bds hs hsd hb

end RieszPoincare.Providers.BoundedProfile
