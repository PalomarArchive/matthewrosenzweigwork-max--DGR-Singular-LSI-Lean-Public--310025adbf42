import RieszPoincare.Providers.WholeRmeso.Defs

set_option autoImplicit false

/-!
# Step decomposition of `eq:Rmeso` (source §4.4 `sec:Rlocal`, L2903–L3205)

One `Prop` per source step of the proof of `eq:Rmeso` (graph `depgraph/DEPGRAPH.md`), on the
concrete objects of `Defs.lean`:

* `CenterWindowStep` — **`sec:Rlocal#center-window`** (L2919–L2936): on `{A ≤ T}` a violating
  level-`j` cell has its centre in the window, hence lies in `𝒬_{r,T}` (`cands`).
* `OccupationEnvelopeStep` — **`sec:Rlocal#occupation-envelope`**, the clause used by the
  selection (L2959–L2961): on `F(r)` with `m_r ≥ 1`, `L ≤ C_{K,M}` (here `L♯ ≤ 2^d(M+1+K 2^u)`).
  (The covering and gradient clauses of this node are consumed only inside
  `SummedSelectionStep`.)
* `SoftmaxSelectionStep` — **`sec:Rlocal#softmax-selection-weights`** (L2963–L2991), selection
  clauses: `∑_Q p_Q n_Q ≥ n_{Q₀} − C_T m_r J^{-2}` for `Q₀ ∈ 𝒬_{r,T}`, `log #𝒬_{r,T} ≤ C_T J`.
* `RsoftStep` — **`eq:Rsoft`** (L2992–L2999) in pointwise form: on `F(r) ∩ {A ≤ T}`,
  `1 ≤ C_{K,M,T}(J^{-2} + m_r^{-1} ∑_Q w_Q n_Q)` (the source's integrated form is its integral
  against `f² dP`, taken in `rmeso_of_steps`).
* `SummedSelectionStep` — **`eq:eu-summed-selection`** (L3184–L3193; proof L3001–L3193, nodes
  `sec:Rlocal#newtonian-field`, `eq:Rshear`, `eq:Rplain-divergence`, `eq:Rlocalpair`,
  `sec:Rlocal#shell-sums`, `sec:Rlocal#pair-drift`, `eq:Rdrift`,
  `sec:Rlocal#frequency-collision-limit`, `sec:Rlocal#cell-weighted-ibp`) for the concrete
  weights `w_Q` of `Defs.lean`, smooth wells with `D²V ≤ ΛI`, `|∇V| ≤ Λ⟨x⟩`, `β ∈ [0,B]`.

`rsoft_of_steps` and `rmeso_of_steps` are the assemblies (the latter is the final summation of
L3194–L3205: dyadic tails and `∑ J⁶/m_r = O((1+log N)^7 N^{-1+ηu})`).
-/

open MeasureTheory Real
open scoped ContDiff

namespace RieszPoincare.Providers.WholeRmeso

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail

/-- **`sec:Rlocal#center-window`** (L2919–L2936). If the level-`j` cell `κ` violates its cap
and `A ≤ T`, then `|c_κ| < T + √d r/2 + (u/a) log(1/r) − a⁻¹ log K`; in particular
(`K > 1`, `r ≤ 1`) `κ ∈ 𝒬_{r,T}`. -/
def CenterWindowStep : Prop :=
  ∀ (d : ℕ) (u K a T : ℝ) (M N j : ℕ), 0 ≤ u → 1 < K → 0 < a → 1 ≤ N →
  ∀ (X : ParticleConfig d N) (κ : Fin d → ℤ), logMax a X ≤ T →
    bulkCap K u M N j < cellCount j κ X → κ ∈ cands d u a T j

/-- **`sec:Rlocal#occupation-envelope`**, selection clause (L2959–L2961): compliance on all
coarser levels and `m_r ≥ 1` give `L♯ ≤ C_{K,M}` (also at the finest bumps). -/
def OccupationEnvelopeStep : Prop :=
  ∀ (d : ℕ) (u K : ℝ) (M N j : ℕ), 0 ≤ u → 0 ≤ K → 1 ≤ mr N u j →
  ∀ X : ParticleConfig d N, (∀ j' < j, ∀ κ : Fin d → ℤ, cellCount j' κ X ≤ bulkCap K u M N j') →
    Locc u j X ≤ 2 ^ d * ((M : ℝ) + 1 + K * 2 ^ u)

/-- **`sec:Rlocal#softmax-selection-weights`**, selection clauses (L2963–L2991): for
`Q₀ ∈ 𝒬_{r,T}`, `∑_Q p_Q n_Q ≥ n_{Q₀} − C_T m_r J^{-2}` (from `log #𝒬_{r,T} ≤ C_T J`). -/
def SoftmaxSelectionStep : Prop :=
  ∀ (d : ℕ) (u a T : ℝ), 0 < u → 0 < a → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (N j : ℕ), 0 < mr N u j → ∀ (X : ParticleConfig d N) (κ₀ : Fin d → ℤ),
    κ₀ ∈ cands d u a T j →
    nQ j κ₀ X - C * mr N u j / JJ j ^ 2 ≤ ∑ κ ∈ cands d u a T j, pQ u a T j κ X * nQ j κ X

/-- **`eq:Rsoft`** (L2992–L2999), pointwise form: on `F(r) ∩ {A ≤ T}` with `N^{-η} ≤ r`,
`1 ≤ C_{K,M,T}(J^{-2} + m_r^{-1} ∑_{Q ∈ 𝒬_{r,T}} w_Q n_Q)`. -/
def RsoftStep : Prop :=
  ∀ (d : ℕ) (u K a T η : ℝ) (M : ℕ), 0 < u → 1 < K → 0 < a → 0 < η → η * u < 1 →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ), 1 ≤ N → (N : ℝ) ^ (-η) ≤ side j →
  ∀ X : ParticleConfig d N, logMax a X ≤ T → FirstViolation K u M j X →
    1 ≤ C * ((JJ j ^ 2)⁻¹ +
      (mr N u j)⁻¹ * ∑ κ ∈ cands d u a T j, wQ u a T j κ X * nQ j κ X)

/-- **`eq:eu-summed-selection`** (L3184–L3193) for the concrete weights: there are `δ > 0`,
`ξ > 0`, `m` with `mξ > 2` (`K_j = J^m`), `r₁ > 0` and `C_T` such that for all `N ≥ 2`,
`β ∈ [0,B]`, smooth wells with `D²V ≤ ΛI`, `|∇V| ≤ Λ⟨x⟩`, smooth compactly supported `f`, and
`N^{-η} ≤ r = 2^{-j} ≤ r₁`,
`∑_Q E[f² w_Q n_Q] ≤ C_T[m_r(J r^δ + K_j^{-ξ} + B K_j^{s+2} r^{u−s}) E[f²] + J⁶ E[f²]
   + r √(m_r E[f²] ℰ(f)) + m_r r² ℰ(f)]`. -/
def SummedSelectionStep : Prop :=
  ∀ (d : ℕ) (s b B Lam : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d → 0 < b → 0 < Lam →
  ∀ (a T η : ℝ), 0 < a → 0 < η → η < 1 / wholeU d s →
  ∃ δ ξ : ℝ, ∃ mexp : ℕ, 0 < δ ∧ 0 < ξ ∧ 2 < (mexp : ℝ) * ξ ∧
  ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, RlocalWell d Lam V →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∀ j : ℕ, (N : ℝ) ^ (-η) ≤ side j → side j ≤ r₁ →
    ∑ κ ∈ cands d (wholeU d s) a T j,
        ∫ X, f X ^ 2 * (wQ (wholeU d s) a T j κ X * nQ j κ X) ∂wholeLaw d N s b β V ≤
      C * (mr N (wholeU d s) j *
            (JJ j * side j ^ δ + (JJ j ^ mexp) ^ (-ξ) +
              B * (JJ j ^ mexp) ^ (s + 2) * side j ^ (wholeU d s - s)) *
            ∫ X, f X ^ 2 ∂wholeLaw d N s b β V +
          JJ j ^ 6 * ∫ X, f X ^ 2 ∂wholeLaw d N s b β V +
          side j * √(mr N (wholeU d s) j * (∫ X, f X ^ 2 ∂wholeLaw d N s b β V) *
            PhysicalEnergy (wholeLaw d N s b β V) f) +
          mr N (wholeU d s) j * side j ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f)

end RieszPoincare.Providers.WholeRmeso
