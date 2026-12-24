module

public import RieszPoincare.Providers.PlanarMain.Directional

@[expose] public section

/-!
# `th:planar` — top-level provider (frozen anchor `RieszPoincareDraft.th_planar_DRAFT`)

`th_planar_of_counts` has, after the two interface hypotheses, the frozen binders and conclusion
copied by script byte for byte from `frozen/torus/RieszPoincare/Statements/th_planar_DRAFT.lean`.
The two hypotheses are the counting estimates `eq:rough-count` of App. B.3 (smoothed directional
case) and App. B.4 (modulus case), stated in `Interfaces.lean`; they are NOT proved here.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff
open RieszPoincareDraft (torusProj)

namespace RieszPoincare.Providers.PlanarMain

/-- **`th:planar`** (App. B), conditional on the two counting estimates (`lm:count` in B.3, B.4). -/
theorem th_planar_of_counts (hC1 : CountDirectionalSmoothStmt) (hC2 : CountModulusStmt) (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ)
    (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hqlo : 0 < qlo) :
    -- (1) one oriented coordinate and a finite positive measure `σ` on `𝕋`, `σ(𝕋) ≤ S`
    (∀ S : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → ∫ x, q x = 1 →
        (∀ᵐ x, qlo ≤ q x ∧ q x ≤ qhi) →
        ∀ (j : Fin d) (o : ℝ), (o = 1 ∨ o = -1) →
        ∀ σ : Measure UnitAddCircle, IsFiniteMeasure σ → (σ Set.univ).toReal ≤ S →
        (∀ᵐ y, ∀ φ : UnitAddCircle → ℝ, ContDiff ℝ ∞ (fun t : ℝ => φ (t : UnitAddCircle)) →
          (∀ t, 0 ≤ φ t) →
          -(∫ t, φ t ∂σ) ≤
            -o * ∫ t in (0 : ℝ)..1, Real.log (q (Function.update y j (t : UnitAddCircle))) *
              deriv (fun t : ℝ => φ (t : UnitAddCircle)) t) →
        let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
        ∀ f ∈ SmoothCore d N,
          variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) ∧
    -- (2) a modulus of continuity `ω` of `1/q` with `∫₀¹ w(r) r^{-1-s} dr < ∞`
    (∀ w : ℝ → ℝ, (∀ r, 0 ≤ w r) → MonotoneOn w (Set.Ici 0) →
      MeasureTheory.IntegrableOn (fun r => w r * r ^ (-1 - s)) (Set.Ioc 0 1) →
      ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → ∫ x, q x = 1 →
        (∀ᵐ x, qlo ≤ q x ∧ q x ≤ qhi) →
        (∀ x y : EuclideanSpace ℝ (Fin d),
          |1 / q (torusProj d x) - 1 / q (torusProj d y)| ≤ w ‖x - y‖) →
        let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
        ∀ f ∈ SmoothCore d N,
          variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) :=
  th_planar_of_parts (directionalPI_of_smooth hC1) hC2 d hd s a B qlo qhi hs hs1 ha hqlo

end RieszPoincare.Providers.PlanarMain
