module

public import RieszPoincare.Providers.PlanarMain.Escape
public import RieszPoincare.Providers.PlanarMain.Interfaces

@[expose] public section

/-!
# `th:planar` (frozen anchor `RieszPoincareDraft.th_planar_DRAFT`), assembly

The binders and the conclusion of the theorems below are copied by script, byte for byte, from
`frozen/torus/RieszPoincare/Statements/th_planar_DRAFT.lean` (never imported).

* `DirectionalPIStmt`: alternative (1) of the frozen conclusion, as a proposition (the frozen
  binders followed by the first conjunct, verbatim).
* `th_planar_of_parts`: the frozen type, from `DirectionalPIStmt` and the counting estimate
  `CountModulusStmt` of App. B.4; alternative (2) is closed here through
  `pi_of_countingEstimate` (count-to-escape, escape-absorption, `prop:periodic-bulk`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff
open RieszPoincareDraft (torusProj)

namespace RieszPoincare.Providers.PlanarMain

/-- Alternative (1) of `th:planar` (frozen binders, first conjunct of the frozen conclusion). -/
def DirectionalPIStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ)
    (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hqlo : 0 < qlo),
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
          variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P)

/-- **`th:planar`**, conditional on alternative (1) and on the App. B.4 counting estimate. -/
theorem th_planar_of_parts (h1 : DirectionalPIStmt) (h2 : CountModulusStmt) (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ)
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
          variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) := by
  refine ⟨h1 d hd s a B qlo qhi hs hs1 ha hqlo, ?_⟩
  intro w hw0 hwm hwi
  obtain ⟨Cc, hCc, hcount⟩ := h2 d hd s a B qlo qhi hs hs1 ha hqlo w hw0 hwm hwi ((1 - s) / 4)
    (by linarith) (by linarith)
  obtain ⟨C, hC, hPI⟩ := pi_of_countingEstimate (B := B) (qh := qhi) hd hs hs1 ha hqlo Cc hCc
  refine ⟨C, hC, ?_⟩
  intro N hN β hβ0 hβB q hqm hq1 hqb hmod P f hf
  exact hPI N hN β hβ0 hβB q hqm hq1 hqb _ (hcount N hN β hβ0 hβB q hqm hq1 hqb hmod) f hf

end RieszPoincare.Providers.PlanarMain
