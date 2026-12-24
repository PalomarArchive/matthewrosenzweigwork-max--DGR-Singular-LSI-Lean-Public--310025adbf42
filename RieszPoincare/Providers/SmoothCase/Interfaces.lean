module

public import RieszPoincare.Providers.SmoothCase.Partition

@[expose] public section

set_option autoImplicit false

/-!
# Interfaces: the unproved direct dependencies of `thm:scoreextension#smooth-case`

Each `def … : Prop` below is the source statement of one graph node, quantified exactly as in the
source: the data `d, s, a, B, L, κ, α` (with `d ≥ 2`, `d - 2 < s < d`, `a > 0`, `L ≥ 0`) first,
then the thresholds for `K, M` (depending only on the data), then the sequence / `N, β`, reference.
Throughout `u = (d + s)/2` (L282–L283).  None of these is assumed anywhere as an axiom; they are
premises of the conditional assembly `scoreExtensionSmooth_of_parts` (Main.lean).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace RieszPoincare.Providers.SmoothCase

/-- **`eq:bad`** (source L331–L336; contradiction hypothesis of `eq:labeled-failing-tests`,
L296–L301; thresholds of `eq:bulk`, L290–L296).  For all sufficiently large fixed `K, M`: if no
uniform constant works for the smooth class (`¬ SmoothGap`, the negation of the smooth-case
conclusion at these data), then there are `N_k → ∞`, `β_k ∈ [0, B]`, references in the smooth
class and smooth symmetric nonnegative tests `f_k` with `E_P[f_k²] = 1`, `E_P(f_k) → 0` and
`E_P[f_k² 1_{𝒢_N^c}] → 1`. -/
def EqBadStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
      ¬ SmoothGap d s a B L κ α →
      ∃ (N : ℕ → ℕ) (β : ℕ → ℝ) (b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ) (c₀ : ℕ → ℝ)
        (f : ∀ k, Configuration d (N k) → ℝ),
        BadSeq d s a B L κ α N β b b₁ b₂ b₃ c₀ f ∧
        Tendsto (fun k => ∫ X in (goodSet d s K M ((d + s) / 2) (N k))ᶜ, f k X ^ 2
          ∂(smoothLaw d s a (N k) (β k) (b k))) atTop (𝓝 1)

/-- **`thm:scoreextension#macro-levels`** (source L1553–L1560; `K > C_*` from
`eq:macrobnd`, L654–L664, and the limit extraction `eq:macrobnd#empirical-limit-extraction`,
L654–L659).  For `K` above a data-dependent threshold, every hypothetical sequence has a
subsequence (the one of Section `sec:macro`) along which, for every fixed `r₀ > 0`, the
`f_N² P`-probability of a violation by a retained grid cube of side `r > r₀` tends to zero. -/
def MacroLevelsStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
      ∀ (N : ℕ → ℕ) (β : ℕ → ℝ) (b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ) (c₀ : ℕ → ℝ)
        (f : ∀ k, Configuration d (N k) → ℝ),
        BadSeq d s a B L κ α N β b b₁ b₂ b₃ c₀ f →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r₀ : ℝ, 0 < r₀ →
          Tendsto (fun k => ∫ X in macroViol d s K M ((d + s) / 2) (N (φ k)) r₀,
            f (φ k) X ^ 2 ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)))) atTop (𝓝 0)

/-- **`thm:scoreextension#shrinking-levels`** (source L1560–L1564; `eq:microsum` L1541–L1545,
`eq:middle` L918–L924, `eq:middle#dyadic-summation` L1308–L1319).  For fixed sufficiently large
`K, M`, every hypothetical sequence satisfies
`lim_{r₀ ↓ 0} limsup_N E_P[f_N² 1_{⋃_{r ≤ r₀} F(r)}] = 0`, written in `ε`-form: for every
`ε > 0` there is `r₁ > 0` with `E_P[f_N² 1_{⋃_{r ≤ r₀} F(r)}] ≤ ε` eventually in `N`, for every
`0 < r₀ ≤ r₁` (equivalent, since these masses are nonnegative). -/
def ShrinkingLevelsStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
      ∀ (N : ℕ → ℕ) (β : ℕ → ℝ) (b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ) (c₀ : ℕ → ℝ)
        (f : ∀ k, Configuration d (N k) → ℝ),
        BadSeq d s a B L κ α N β b b₁ b₂ b₃ c₀ f →
        ∀ ε : ℝ, 0 < ε → ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r₁ →
          ∀ᶠ k in atTop, ∫ X in shrinkViol d s K M ((d + s) / 2) (N k) r₀,
            f k X ^ 2 ∂(smoothLaw d s a (N k) (β k) (b k)) ≤ ε

/-- **`prop:periodic-bulk`, centered assertion** (source L4336–L4353; consumed by `eq:bulk`,

`𝕋^d` with `0 < q₋ ≤ q ≤ q₊ < ∞` a.e.; use the periodic Riesz law, the dyadic grid down to
`h_N` and the limits `k(r) = max{M, ⌈K N r^u⌉}`.  For all sufficiently large fixed `K, M`,
uniformly in `q, β` under these bounds, `P(𝒢_N^c) = o(1)` and
`∫_{𝒢_N} |f - E_P[f | 𝒢_N]|² dP ≤ C_{K,M} ∫ ∑_i |∇_i f|² dP` (here for the smooth core, `N ≥ 2`).
The conditional mean is `(∫_{𝒢_N} f dP)/P(𝒢_N)` (L295).  The proposition's fixed-`N` assertion
is NOT part of this interface: it is the audited `PeriodicBulk.Assembly.periodic_bulk_fixedN`
(node `prop:periodic-bulk#fixed-N`). -/
def PeriodicBulkCentered : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s u a B ql qh : ℝ), 0 < s → (d : ℝ) - 2 < s → s < u → u < (d : ℝ) → 0 < a →
    0 < ql → ql ≤ qh →
    ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
        ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → ∫ x, q x = 1 →
        (∀ᵐ x, ql ≤ q x ∧ q x ≤ qh) →
          (CanonicalLaw (N := N) (RieszKernel d s a 0) q β).real (goodSet d s K M u N)ᶜ ≤ ε) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
        ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → ∫ x, q x = 1 →
        (∀ᵐ x, ql ≤ q x ∧ q x ≤ qh) →
        ∀ f ∈ SmoothCore d N,
          ∫ X in goodSet d s K M u N, (f X -
              (∫ Y in goodSet d s K M u N, f Y ∂(CanonicalLaw (N := N) (RieszKernel d s a 0) q β)) /
                (CanonicalLaw (N := N) (RieszKernel d s a 0) q β).real (goodSet d s K M u N)) ^ 2
            ∂(CanonicalLaw (N := N) (RieszKernel d s a 0) q β) ≤
          C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂(CanonicalLaw (N := N) (RieszKernel d s a 0) q β)

end RieszPoincare.Providers.SmoothCase
