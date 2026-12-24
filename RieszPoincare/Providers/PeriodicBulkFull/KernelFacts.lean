module

public import RieszPoincare.Providers.TorusKernel.KernelRegularity

@[expose] public section

/-!


`rieszKernel_facts` (`Providers/TorusKernel/KernelRegularity.lean`) is stated on `d - 2 < s < d`,
but its proof only uses `0 ≤ s`, through the predecessor theorem `RieszL1Foundation` (copied
byte-for-byte into `Tablet/`, proved from the heat-kernel definition). The versions below carry
`0 < s` instead (source App. A, `prop:periodic-bulk`, L4336: `0 < s < u < d`; kernel facts
L4357–L4358), and are proved by the same route.
-/

open MeasureTheory

namespace RieszPoincare.Providers.TorusKernel

/-- Kernel facts (measurable, integrable, even, bounded below) on the full range `0 < s < d`. -/
theorem rieszKernel_factsFull (d : ℕ) (hd : 2 ≤ d) (s a : ℝ) (hs : 0 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) :
    Measurable (RieszKernel d s a 0) ∧
    Integrable (RieszKernel d s a 0) (volume : Measure (UnitAddTorus (Fin d))) ∧
    (∀ x, RieszKernel d s a 0 (-x) = RieszKernel d s a 0 x) ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, 0 ≤ RieszKernel d s a 0 x + c := by
  obtain ⟨c, hc, h⟩ := RieszL1Foundation d hd s a hs.le hsd ha
  obtain ⟨hm, hi, -, he, hl, -⟩ := h 0 le_rfl
  exact ⟨hm, hi, he, c, hc, fun x => by linarith [hl x]⟩

/-- (iii) on the full range `0 < s < d`: the Gibbs weight is integrable with positive integral
and the canonical law is a probability measure. -/
theorem rieszKernel_canonicalLaw_wellDefinedFull (d : ℕ) (hd : 2 ≤ d) (s a : ℝ)
    (hs : 0 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) (N : ℕ)
    (q : UnitAddTorus (Fin d) → ℝ) (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∫ x, q x = 1) (β : ℝ) (hβ : 0 ≤ β) :
    Integrable (GibbsWeight (N := N) (RieszKernel d s a 0) q β)
      (volume : Measure (Configuration d N)) ∧
    0 < ∫ X, GibbsWeight (N := N) (RieszKernel d s a 0) q β X
      ∂(volume : Measure (Configuration d N)) ∧
    IsProbabilityMeasure (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) := by
  obtain ⟨hm, -, -, c, hc, hl⟩ := rieszKernel_factsFull d hd s a hs hsd ha
  exact gibbsWeight_normalizer _ q hm c hc (fun x => by linarith [hl x]) hq hq0 hq1 β hβ

end RieszPoincare.Providers.TorusKernel
