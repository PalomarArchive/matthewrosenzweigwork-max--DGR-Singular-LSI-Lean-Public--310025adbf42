import RieszPoincare.Providers.WholeMain.Assembly
import RieszPoincare.Providers.WholeMain.ConfinementTail
import RieszPoincare.Providers.WholeMain.Translation
import RieszPoincare.Providers.WholeMain.SmoothToRough

set_option autoImplicit false

/-!
# `th:whole` with the proved parts discharged

`th_whole_of_open_parts`: the frozen `th_whole_DRAFT` type (copied verbatim) from the remaining
open node statements (`FailingTestReductionStmt` ← `EuclideanBulkStmt`,
`FixedScaleExclusionStmt` ← `MacroEuStmt`, `RmesoStmt`, `MicroExclusionStmt`,
`MollifiedWellsStmt`), with `ConfinementTailStmt`, `SmoothToRoughLimitStmt` and the translation
bridge discharged by `confinementTail`, `smoothToRoughLimit`, `wholeLawTranslation`.
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincare.Providers.WholeMain

open RieszPoincare.Providers.EuclidBulk (EuclideanBulkStmt)
open RieszPoincare.EuclidMacro (MacroEuStmt)

theorem th_whole_of_open_parts
    (hFT : EuclideanBulkStmt → FailingTestReductionStmt)
    (hFS : MacroEuStmt → FixedScaleExclusionStmt) (hMeso : RmesoStmt)
    (hMicro : MicroExclusionStmt) (hMoll : MollifiedWellsStmt)
    (hBulk : EuclideanBulkStmt) (hMacro : MacroEuStmt)
    (d : ℕ) (hd : 2 ≤ d) (s bds B lam Lam C0 : ℝ)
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
        let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (s * bds * β) 0
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f :=
  th_whole_of_parts hFT confinementTail hFS hMeso hMicro hMoll smoothToRoughLimit
    wholeLawTranslation hBulk hMacro d hd s bds B lam Lam C0 hs hsd hb hlam hLam hC0

end RieszPoincare.Providers.WholeMain
