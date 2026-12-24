module

public import Tablet.CanonicalLaw
public import Tablet.SmoothCore
public import Tablet.CoordinateGradient
public import Tablet.BackgroundPairMean
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import RieszPoincare.Defs.torusProj
public import RieszPoincare.Defs.torusRep
public import RieszPoincare.Providers.TorusKernel.TaggedParticle

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem pr_tag_torus_DRAFT (d : ℕ) (hd : 2 ≤ d) (s a B c K : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → (∀ x, 0 ≤ q x) → ∫ x, q x = 1 →
      (∀ x, 0 ≤ RieszKernel d s a 0 x + c) →
      (∀ᵐ x, ∫ y, (RieszKernel d s a 0 (x - y) + c) * q y ≤ K) →
      let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
      let ν := (volume : Measure (UnitAddTorus (Fin d))).withDensity (fun x => ENNReal.ofReal (q x))
      (∀ i : Fin N,
        ENNReal.ofReal (Real.exp (-B * K * Real.exp (B * K))) • ν ≤ P.map (fun X => X i) ∧
        P.map (fun X => X i) ≤ ENNReal.ofReal (Real.exp (B * K)) • ν) ∧
      (∀ C : ℝ, 0 ≤ C →
        (∀ f ∈ SmoothCore d N, variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) →
        ∀ h : UnitAddTorus (Fin d) → ℝ, ContDiff ℝ ∞ (h ∘ torusProj d) →
          variance h ν ≤ Real.exp (B * K * (1 + Real.exp (B * K))) * C *
            ∫ x, ‖gradient (h ∘ torusProj d) (torusRep d x)‖ ^ 2 ∂ν) := by
  exact RieszPoincare.Providers.TorusKernel.pr_tag_torus d hd s a B c K hs hsd ha

end RieszPoincareDraft
