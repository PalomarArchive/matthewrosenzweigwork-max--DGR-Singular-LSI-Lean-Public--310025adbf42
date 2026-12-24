module

public import RieszPoincare.Providers.PlanarMain.Defs

@[expose] public section

/-!
# `th:planar`: the two counting estimates (`lm:count` in B.3 and B.4) as named interfaces

INTERNAL INTERFACE STATEMENTS (not proved in this area; `th:planar` is proved conditionally on
them, see `Main.lean`). Each states exactly the counting estimate that the source derives
before "the dyadic summation and absorption":

* `CountDirectionalSmoothStmt` — App. B.3 (L5183–L5256), smoothed case of alternative (1):
  `q` smooth in the oriented coordinate `t` (here: `C^∞` along every line in direction `k₀`),
  two-sided bounds, and `o ∂_t log q ≥ -σ(t)` for a.e. transverse point, `σ` a continuous
  `1`-periodic density with `∫₀¹ σ ≤ L`; conclusion `eq:rough-count` with `C = C(d,s,a,B,q₋,q₊,L,η)`
  ("This is Lemma lm:count with constants depending on L", L5254). The interface carries the
  oriented coordinate `(k₀, o)` itself; this absorbs `th:planar#coordinate-reduction`
  (L4889–L4891), a proof-route deviation.
* `CountModulusStmt` — App. B.4 (L5272–L5433), alternative (2) for the rough `q`: the modulus
  hypothesis exactly as in the frozen anchor, ordering by the first coordinate; conclusion
  `eq:rough-count` with `C = C(d,s,a,B,q₋,q₊,ω,η)` ("This is again the counting estimate
  eq:rough-count with structural constants", L5431–L5432).

Both quantify `∃ C` before `N, β, q` (and before the coordinate, `σ`), as in `lm:count`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff
open RieszPoincareDraft (torusProj)

namespace RieszPoincare.Providers.PlanarMain

/-- **Counting estimate, smoothed directional case** (App. B.3, L5183–L5256). -/
def CountDirectionalSmoothStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B qlo qhi : ℝ) (_hs : 0 < s) (_hs1 : s < 1) (_ha : 0 < a)
    (_hqlo : 0 < qlo) (L : ℝ) (_hL : 0 ≤ L) (η : ℝ) (_hη : 0 < η) (_hη1 : η < 1),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → ∫ x, q x = 1 →
        (∀ x, qlo ≤ q x ∧ q x ≤ qhi) →
        ∀ (k₀ : Fin d) (o : ℝ), (o = 1 ∨ o = -1) →
        ∀ σ : ℝ → ℝ, Continuous σ → Function.Periodic σ 1 → (∀ t, 0 ≤ σ t) →
          ∫ t in (0 : ℝ)..1, σ t ≤ L →
          (∀ y : UnitAddTorus (Fin d),
            ContDiff ℝ ∞ (fun t : ℝ => q (Function.update y k₀ (t : UnitAddCircle)))) →
          (∀ᵐ y, ∀ t : ℝ, -σ t ≤
            o * deriv (fun t : ℝ => Real.log (q (Function.update y k₀ (t : UnitAddCircle)))) t) →
          CountingEstimate (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) k₀ η C

/-- **Counting estimate under a modulus of continuity of `1/q`** (App. B.4, L5272–L5433). -/
def CountModulusStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ) (_hs : 0 < s) (_hs1 : s < 1) (_ha : 0 < a)
    (_hqlo : 0 < qlo) (w : ℝ → ℝ) (_hw0 : ∀ r, 0 ≤ w r) (_hwm : MonotoneOn w (Set.Ici 0))
    (_hwi : MeasureTheory.IntegrableOn (fun r => w r * r ^ (-1 - s)) (Set.Ioc 0 1))
    (η : ℝ) (_hη : 0 < η) (_hη1 : η < 1),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → ∫ x, q x = 1 →
        (∀ᵐ x, qlo ≤ q x ∧ q x ≤ qhi) →
        (∀ x y : EuclideanSpace ℝ (Fin d),
          |1 / q (torusProj d x) - 1 / q (torusProj d y)| ≤ w ‖x - y‖) →
        CountingEstimate (CanonicalLaw (N := N) (RieszKernel d s a 0) q β)
          (⟨0, by omega⟩ : Fin d) η C

end RieszPoincare.Providers.PlanarMain
