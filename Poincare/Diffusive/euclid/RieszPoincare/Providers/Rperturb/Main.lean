import RieszPoincare.Providers.Rperturb.Assembly
import RieszPoincare.Providers.Rperturb.Closure
import RieszPoincare.Providers.Rperturb.MicroGrad
import RieszPoincare.Providers.Rperturb.Tail

set_option autoImplicit false

/-!
# `cor:Rperturb` from the remaining open nodes

`cor_Rperturb_of_nodes`: the frozen `cor_Rperturb_DRAFT` type (script-copied verbatim) with
`MollificationClosureStmt` (`mollificationClosure`), `MicroExclusionGradStmt`
(`microExclusionGrad`) and `PConfinementTailStmt` (from `PConfiningEstimateStmt`,
`pConfinementTail_of_confining`) discharged.  Remaining premises:
`EuclideanBulkStmt → PFailingTestReductionStmt`, `PConfiningEstimateStmt`,
`PFixedScaleExclusionStmt`, `PRmesoStmt`.
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincare.Providers.Rperturb

open RieszPoincare.Providers.EuclidBulk (EuclideanBulkStmt)

theorem cor_Rperturb_of_nodes
    (hFT : EuclideanBulkStmt → PFailingTestReductionStmt) (hCE : PConfiningEstimateStmt)
    (hFS : PFixedScaleExclusionStmt) (hMeso : PRmesoStmt)
    (d : ℕ) (hd : 2 ≤ d) (s bds B lam Lam C0 L α : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC0 : 0 ≤ C0) (hL : 0 ≤ L)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hsα : s + 1 - α < (d : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ V₀ w : OneParticle d → ℝ, LocallyLipschitz V₀ →
      ∀ x₀ : OneParticle d,
        (∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
          ∀ ξ : OneParticle d,
          ∫ x, V₀ x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) →
        (∀ᵐ x, lam * ‖x - x₀‖ ^ 2 - C0 ≤ inner ℝ (x - x₀) (gradient V₀ x)) →
        LipschitzWith L.toNNReal w →
        (0 < α → Differentiable ℝ w ∧
          ∀ x y, dist x y < 1 → ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ L * ‖x - y‖ ^ α) →
        let P := GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1))
          s (s * bds * β) 0
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f :=
  cor_Rperturb_of_parts mollificationClosure hFT (pConfinementTail_of_confining hCE) hFS hMeso
    microExclusionGrad d hd s bds B lam Lam C0 L α hs hsd hb hlam hLam hC0 hL hα0 hα1 hsα

end RieszPoincare.Providers.Rperturb
