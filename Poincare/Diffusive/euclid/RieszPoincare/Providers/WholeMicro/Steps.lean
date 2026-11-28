import RieszPoincare.Providers.WholeRmeso.Assembly

set_option autoImplicit false

/-!
# Step decomposition of `sec:Rlocal#micro-exclusion` (§4.4 `sec:Rlocal`, L3208–L3329)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart), citing
`Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.4 `sec:Rlocal`,
"Microscopic scales" (L3208–L3329).  Target: `WholeMain.MicroExclusionStmt`.

One `Prop` per source step (graph `depgraph/DEPGRAPH.md`):

* `MicroParamStep` — **`eq:Rmicroparam`** (L3211–L3236).
* `TilePopulationStep` — **`sec:Rlocal#micro-exterior-pair-oscillation`**, population clause
  (L3244–L3246, via `sec:Rlocal#occupation-envelope`): on `F(r)` (compliance on all coarser
  levels) a sup-cube of half-side `v ∈ [r, V₀]` holds `≤ C(M + 1 + K N v^u)` labels.
* `WidthsStep` — **`sec:Rlocal#micro-exterior-pair-oscillation`**, permitted widths
  (L3247–L3252, L3268–L3269): for every tile, the widths `w ∈ [3ℓ,4ℓ]` with permitted data have
  measure `≥ ℓ/2`.
* `ExteriorFieldStep` — **`sec:Rlocal#micro-exterior-pair-oscillation`**, field clauses
  (L3252–L3259): on permitted data the one-label exterior Riesz field oscillates on `J_w` by
  `≤ C (m_ℓ^{s+1} + M)/(N ℓ^s) + C ℓ^{u-s}`.
* `OneBodyOscStep` — **`sec:Rlocal#micro-exterior-oscillation`**, one-body clause
  (L3260–L3261): `osc_{J} V ≤ Λ(1 + |c| + √d ρ)·2√d ρ` on a sup-cube of half-side `ρ`.
* `CenterWindowStep` (reused, proved: `WholeRmeso.centerWindow`) — **`sec:Rlocal#center-window`**.
* `ApplyDiluteStep` — **`sec:Rlocal#micro-dilute-application`** (L3276–L3281): `lem:dilute`
  after rescaling a cube of side `w`, with a bounded-oscillation external energy (bounded
  density comparison): Poincaré coefficient `C w²` for symmetric tests and density `≤ C`
  relative to uniform positions.
* `ViolationProbStep` — **`sec:Rlocal#micro-violation-probability`** (L3283–L3296).
* `ConditionalSplitStep` — **`sec:Rlocal#micro-conditional-split`** (L3297–L3307).
* `MicroLevelStep` — **`sec:Rlocal#micro-exclusion`**, per-level display (L3308–L3317): the
  conditional split integrated over the exterior and the common width and summed over the
  window tiles, `E_P[f² 1_{F(r) ∩ {A ≤ T}}] ≤ C ℓ² ℰ(f) + C J^d r^{-d}[C(r/ℓ)^{d-u}]^M E_P[f²]`.
  (Helper with a distinct name; its derivation from the steps above is the unconditioning.)

`WholeMicro.Assembly.micro_of_steps : MicroLevelStep → MicroExclusionStmt` is the final
summation of `sec:Rlocal#micro-exclusion` (L3318–L3329).

Carriers: `r = 2^{-j}` (`side j`), `α = z/η`, `ℓ = ell α j = 2^{-⌊α j⌋} ∈ [r^α, 2r^α]`
(L3222), `m_ℓ = 1 + N ℓ^u` (`mEll`), `J_w` the closed sup-cube of half-side `w/2` about the tile
centre, `U_0` the closed sup-cube of half-side `C_U ℓ/2`.
-/

open MeasureTheory Real
open scoped ContDiff

namespace RieszPoincare.Providers.WholeMicro

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
  RieszPoincare.Providers.WholeRmeso

variable {d : ℕ}

/-! ### Carriers -/

/-- The tile level `⌊α j⌋`, so that `ℓ = 2^{-⌊α j⌋} ∈ [r^α, 2 r^α)` for `r = 2^{-j}` (L3222). -/
noncomputable def tileLevel (αm : ℝ) (j : ℕ) : ℕ := ⌊αm * j⌋₊

/-- The tile side `ℓ` (L3222). -/
noncomputable def ell (αm : ℝ) (j : ℕ) : ℝ := side (tileLevel αm j)

/-- `m_ℓ = 1 + N ℓ^u` (L3223). -/
noncomputable def mEll (N : ℕ) (u ℓ : ℝ) : ℝ := 1 + N * ℓ ^ u

/-- The closed sup-cube `{x : |x - c|_∞ ≤ ρ}`. -/
def closedCube (c : OneParticle d) (ρ : ℝ) : Set (OneParticle d) :=
  {x | ∀ k, |x k - c k| ≤ ρ}

/-- The open sup-cube `{x : |x - c|_∞ < ρ}`. -/
def openSupCube (c : OneParticle d) (ρ : ℝ) : Set (OneParticle d) :=
  {x | ∀ k, |x k - c k| < ρ}

/-- The labels of `X` in the closed sup-cube of half-side `ρ` about `c` (mobile labels for
`J_w`, L3262). -/
noncomputable def mobileSet {N : ℕ} (c : OneParticle d) (ρ : ℝ) (X : ParticleConfig d N) :
    Finset (Fin N) := by
  classical exact Finset.univ.filter fun i => ParticlePosition X i ∈ closedCube c ρ

/-- Permitted conditioning data, geometric form (L3247–L3252, L3262–L3269):
(i) at most `nmax` mobile labels; (ii) every exterior site in `U_0` (half-side `ρU`) is at
sup-distance `≥ δ` from `J_w` (half-side `ρ`); (iii) the exterior labels comply with the caps of
all levels `j' < j`.  These depend only on the mobile set and the exterior positions. -/
def permitted (K u : ℝ) (M N j : ℕ) (c : OneParticle d) (ρ ρU δ nmax : ℝ)
    (X : ParticleConfig d N) : Prop :=
  ((mobileSet c ρ X).card : ℝ) ≤ nmax ∧
  (∀ i, ParticlePosition X i ∉ closedCube c ρ → ParticlePosition X i ∈ closedCube c ρU →
    ParticlePosition X i ∉ openSupCube c (ρ + δ)) ∧
  ∀ j' < j, ∀ κ : Fin d → ℤ,
    (by classical exact (Finset.univ.filter fun i => ParticlePosition X i ∉ closedCube c ρ ∧
      dyadicIndex j' (ParticlePosition X i) = κ).card) ≤ bulkCap K u M N j'

/-- The bare Riesz pair energy `∑_{a<b} |y_a - y_b|^{-s}` of `n` labels. -/
noncomputable def pairE {n : ℕ} (s : ℝ) (Y : ParticleConfig d n) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n,
    if a < b then ‖ParticlePosition Y a - ParticlePosition Y b‖ ^ (-s) else 0

/-- `Q^n`: all `n` labels in the closed sup-cube of half-side `ρ` about `c`. -/
def boxSet (n : ℕ) (c : OneParticle d) (ρ : ℝ) : Set (ParticleConfig d n) :=
  {Y | ∀ a, ParticlePosition Y a ∈ closedCube c ρ}

/-- The microscopic event at one level: `{A ≤ T} ∩ F(2^{-j})`. -/
def microLevelEvent (K u : ℝ) (M N : ℕ) (a T : ℝ) (j : ℕ) : Set (ParticleConfig d N) :=
  {X | logMax a X ≤ T ∧ FirstViolation K u M j X}

/-! ### Steps -/

/-- **`eq:Rmicroparam`** (L3211–L3236): with `D = 2s+3`, `D/((D+1)u−s) < z < η < 1/u`,
`α = z/η`: both exponents are negative, `r/ℓ ≤ N^{-(η-z)}`, and
`m_ℓ^{D+1}/(N ℓ^s) ≤ C[N^{α-1} + N^{D - z((D+1)u-s)}]` for retained `r ≤ N^{-η}`. -/
def MicroParamStep : Prop :=
  ∀ (d : ℕ) (s : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d →
  ∀ z η : ℝ, (2 * s + 3) / ((2 * s + 4) * wholeU d s - s) < z → z < η →
    η < 1 / wholeU d s →
  (z / η - 1 < 0 ∧ (2 * s + 3) - z * ((2 * s + 4) * wholeU d s - s) < 0) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ), 1 ≤ N → Retained s N j → side j ≤ (N : ℝ) ^ (-η) →
    side j / ell (z / η) j ≤ (N : ℝ) ^ (-(η - z)) ∧
    mEll N (wholeU d s) (ell (z / η) j) ^ (2 * s + 4) / (N * ell (z / η) j ^ s) ≤
      C * ((N : ℝ) ^ (z / η - 1) +
        (N : ℝ) ^ ((2 * s + 3) - z * ((2 * s + 4) * wholeU d s - s)))

/-- **`sec:Rlocal#micro-exterior-pair-oscillation`**, population clause (L3244–L3246): on
`F(r)`, `r = 2^{-j}`, `j ≥ 1` (compliance on all coarser levels), every closed sup-cube of
half-side `v ∈ [r, V₀]` contains at most `C(M + 1 + K N v^u)` labels. -/
def TilePopulationStep : Prop :=
  ∀ (d : ℕ) (u K V₀ : ℝ) (M : ℕ), 0 ≤ u → 0 ≤ K → 1 ≤ V₀ → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (N j : ℕ), 1 ≤ j → ∀ X : ParticleConfig d N,
    (∀ j' < j, ∀ κ : Fin d → ℤ, cellCount j' κ X ≤ bulkCap K u M N j') →
    ∀ (c : OneParticle d) (v : ℝ), side j ≤ v → v ≤ V₀ →
      ((mobileSet c v X).card : ℝ) ≤ C * ((M : ℝ) + 1 + K * N * v ^ u)

/-- **`sec:Rlocal#micro-exterior-pair-oscillation`**, permitted widths (L3247–L3252,
L3268–L3269): for `C_U ≥ 5` there are `c₀ > 0`, `C₁` such that on `F(r)`, for every tile centre
`c` (any location), the widths `w ∈ [3ℓ, 4ℓ]` whose data are permitted (`δ = c₀ ℓ/m_ℓ`,
`nmax = C₁ m_ℓ`) have Lebesgue measure at least `ℓ/2`. -/
def WidthsStep : Prop :=
  ∀ (d : ℕ) (u K αm C_U : ℝ) (M : ℕ), 0 ≤ u → 0 ≤ K → 0 < αm → αm < 1 → 5 ≤ C_U →
  ∃ c₀ C₁ : ℝ, 0 < c₀ ∧ 0 ≤ C₁ ∧ ∀ (N j : ℕ), 1 ≤ j → ∀ X : ParticleConfig d N,
    (∀ j' < j, ∀ κ : Fin d → ℤ, cellCount j' κ X ≤ bulkCap K u M N j') →
    ∀ c : OneParticle d,
      ENNReal.ofReal (ell αm j / 2) ≤ volume {w : ℝ | w ∈ Set.Icc (3 * ell αm j) (4 * ell αm j) ∧
        permitted K u M N j c (w / 2) (C_U * ell αm j / 2)
          (c₀ * ell αm j / mEll N u (ell αm j)) (C₁ * mEll N u (ell αm j)) X}

open Classical in
/-- **`sec:Rlocal#micro-exterior-pair-oscillation`**, field clauses (L3252–L3259): on permitted
data with `2r ≤ ℓ`, the one-label exterior field `N⁻¹ ∑_{i ext} |y − x_i|^{-s}` oscillates on
`J_w` by at most `C (m_ℓ^{s+1} + M)/(N ℓ^s) + C ℓ^{u−s}` (near part `≤ C m_ℓ^{s+1}/(Nℓ^s)`,
far part `≤ C[M/(Nℓ^s) + ℓ^{u-s}]`, sites at distance `≥ 1` `≤ Cℓ`). -/
def ExteriorFieldStep : Prop :=
  ∀ (d : ℕ) (s K : ℝ) (M : ℕ), 2 ≤ d → (d : ℝ) - 2 < s → s < d → 0 ≤ K →
  ∀ αm C_U c₀ C₁ : ℝ, 0 < αm → αm < 1 → 5 ≤ C_U → 0 < c₀ → 0 ≤ C₁ →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ), 1 ≤ N → 1 ≤ j → 2 * side j ≤ ell αm j →
  ∀ (c : OneParticle d) (w : ℝ), w ∈ Set.Icc (3 * ell αm j) (4 * ell αm j) →
  ∀ X : ParticleConfig d N,
    permitted K (wholeU d s) M N j c (w / 2) (C_U * ell αm j / 2)
      (c₀ * ell αm j / mEll N (wholeU d s) (ell αm j))
      (C₁ * mEll N (wholeU d s) (ell αm j)) X →
    ∀ y y' : OneParticle d, y ∈ closedCube c (w / 2) → y' ∈ closedCube c (w / 2) →
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter
          (fun i => ParticlePosition X i ∉ closedCube c (w / 2)),
        (‖y - ParticlePosition X i‖ ^ (-s) - ‖y' - ParticlePosition X i‖ ^ (-s)) ≤
      C * (mEll N (wholeU d s) (ell αm j) ^ (s + 1) + M) / (N * ell αm j ^ s) +
        C * ell αm j ^ (wholeU d s - s)

/-- **`sec:Rlocal#micro-exterior-oscillation`**, one-body clause (L3260–L3261): for
`|∇V(x)| ≤ Λ⟨x⟩`, the oscillation of `V` over a closed sup-cube of half-side `ρ` about `c` is at
most `Λ(1 + |c| + √d ρ)·2√d ρ` (on window tiles `|c| ≤ C_T J`, this is `≤ C_Λ(1+T+log N)ℓ`). -/
def OneBodyOscStep : Prop :=
  ∀ (d : ℕ) (Lam : ℝ) (V : OneParticle d → ℝ), RlocalWell d Lam V →
  ∀ (c : OneParticle d) (ρ : ℝ), 0 ≤ ρ → ∀ y y' : OneParticle d,
    y ∈ closedCube c ρ → y' ∈ closedCube c ρ →
      V y - V y' ≤ Lam * (1 + ‖c‖ + Real.sqrt d * ρ) * (2 * Real.sqrt d * ρ)

/-- **`sec:Rlocal#micro-dilute-application`** (L3276–L3281): `lem:dilute` (zero kernel
remainder) on the cube `Q` of side `w` after rescaling, with an external energy `Φ` of
oscillation `≤ Θ` on `Q^n` (bounded density comparison).  For `n ≥ 1` labels with weight
`W = exp(−λ ∑_{a<b}|y_a−y_b|^{-s} − Φ)` on `Q^n` and `λ n^{2s+4} ≤ w^s` (i.e. `γ (m')^D ≤ 1`,
`γ = λ n w^{-s}`, `D = 2s+3`): symmetric `C¹` tests have Poincaré coefficient `C w²`, and the
density is `≤ C` relative to uniform positions on `Q` (`|Q| = w^d`).  `C` depends only on
`d, s, Θ`. -/
def ApplyDiluteStep : Prop :=
  ∀ (d : ℕ) (s Θ : ℝ), 2 ≤ d → 0 < s → s < d → 0 ≤ Θ →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (c : OneParticle d) (w lam : ℝ), 0 < w → 0 ≤ lam →
    lam * (n : ℝ) ^ (2 * s + 4) ≤ w ^ s →
  ∀ Φ : ParticleConfig d n → ℝ, Measurable Φ →
    (∀ Y ∈ boxSet n c (w / 2), ∀ Y' ∈ boxSet n c (w / 2), Φ Y - Φ Y' ≤ Θ) →
    (∀ h : ParticleConfig d n → ℝ, ContDiff ℝ 1 h →
        (∀ (σ : Equiv.Perm (Fin n)) (Y : ParticleConfig d n), h (relabel σ Y) = h Y) →
      ∫ Y in boxSet n c (w / 2), (h Y -
          (∫ Y' in boxSet n c (w / 2), h Y' * Real.exp (-(lam * pairE s Y') - Φ Y')) /
            ∫ Y' in boxSet n c (w / 2), Real.exp (-(lam * pairE s Y') - Φ Y')) ^ 2 *
          Real.exp (-(lam * pairE s Y) - Φ Y) ≤
        C * w ^ 2 * ∫ Y in boxSet n c (w / 2),
          ‖EuclideanGradient h Y‖ ^ 2 * Real.exp (-(lam * pairE s Y) - Φ Y)) ∧
    ∀ Y ∈ boxSet n c (w / 2), (w ^ d) ^ n * Real.exp (-(lam * pairE s Y) - Φ Y) ≤
      C * ∫ Y' in boxSet n c (w / 2), Real.exp (-(lam * pairE s Y') - Φ Y')

open Classical in
/-- **`sec:Rlocal#micro-violation-probability`** (L3283–L3296): `n ≤ C₁ m_ℓ` mobile labels in
`Q = J_w` (`w ≥ 3ℓ`, `ℓ = 2^{-i}`) with conditional weight `ψ` of density `≤ C₂` relative to
uniform positions; then the conditional probability that some level-`j` cell of the level-`i`
tile `κ` holds more than `k(r)` labels is `≤ C (ℓ/r)^d [C (r/ℓ)^{d-u}]^M` once the base
`C(r/ℓ)^{d-u}` is at most one. -/
def ViolationProbStep : Prop :=
  ∀ (d : ℕ) (u K : ℝ) (M : ℕ), 0 < u → 0 < K → 1 ≤ M →
  ∀ C₁ C₂ : ℝ, 0 ≤ C₁ → 0 ≤ C₂ → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (N n i j : ℕ), i ≤ j → ∀ (κ : Fin d → ℤ) (c : OneParticle d) (w : ℝ), 3 * side i ≤ w →
    (n : ℝ) ≤ C₁ * mEll N u (side i) → C * (side j / side i) ^ ((d : ℝ) - u) ≤ 1 →
  ∀ ψ : ParticleConfig d n → ℝ, Measurable ψ → (∀ Y, 0 ≤ ψ Y) →
    (∀ Y ∈ boxSet n c (w / 2), (w ^ d) ^ n * ψ Y ≤ C₂ * ∫ Y' in boxSet n c (w / 2), ψ Y') →
    ∫ Y in boxSet n c (w / 2) ∩ {Y | ∃ κ' : Fin d → ℤ, bulkCap K u M N j <
        (Finset.univ.filter fun a => dyadicIndex j (ParticlePosition Y a) = κ' ∧
          dyadicIndex i (ParticlePosition Y a) = κ).card}, ψ Y ≤
      C * (side i / side j) ^ d * (C * (side j / side i) ^ ((d : ℝ) - u)) ^ M *
        ∫ Y in boxSet n c (w / 2), ψ Y

/-- **`sec:Rlocal#micro-conditional-split`** (L3297–L3307): for a probability `ν`, a measurable
event `E` with `ν(E) ≤ p`, and a Poincaré bound `Var_ν f ≤ A E_ν[G]`:
`E_ν[f² 1_E] ≤ 2A E_ν[G] + 2p E_ν[f²]`. -/
def ConditionalSplitStep : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (E : Set Ω),
    MeasurableSet E → ∀ (f G : Ω → ℝ) (A p : ℝ), Integrable f ν →
    Integrable (fun x => f x ^ 2) ν →
    ∫ x, (f x - ∫ y, f y ∂ν) ^ 2 ∂ν ≤ A * ∫ x, G x ∂ν → ν.real E ≤ p →
    ∫ x in E, f x ^ 2 ∂ν ≤ 2 * A * ∫ x, G x ∂ν + 2 * p * ∫ x, f x ^ 2 ∂ν

/-- **`sec:Rlocal#micro-exclusion`**, per-level display (L3308–L3317; helper with a distinct
name, NOT the source node's conclusion).  For `D/((D+1)u−s) < z < η < 1/u`, `α = z/η`, every `M`,
`K > 1`, `a > 0`, `T`: for all large `N`, `β ∈ [0,B]`, wells with `|∇V| ≤ Λ⟨x⟩`, `D²V ≤ ΛI`,
symmetric smooth compactly supported `f`, and retained `r = 2^{-j} ≤ N^{-η}`:
`E_P[f² 1_{F(r) ∩ {A ≤ T}}] ≤ C ℓ² ℰ(f) + C J^d r^{-d} [C (r/ℓ)^{d-u}]^M E_P[f²]`. -/
def MicroLevelStep : Prop :=
  ∀ (d : ℕ) (s b B Lam : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d → 0 < b → 0 < Lam →
  ∀ z η : ℝ, (2 * s + 3) / ((2 * s + 4) * wholeU d s - s) < z → z < η →
    η < 1 / wholeU d s →
  ∀ (M : ℕ) (K : ℝ), 1 < K → ∀ a : ℝ, 0 < a → ∀ T : ℝ,
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, RlocalWell d Lam V →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → SymmetricTest f →
  ∀ j : ℕ, Retained s N j → side j ≤ (N : ℝ) ^ (-η) →
    ∫ X in microLevelEvent K (wholeU d s) M N a T j, f X ^ 2 ∂wholeLaw d N s b β V ≤
      C * ell (z / η) j ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f +
      C * JJ j ^ d * (side j)⁻¹ ^ d *
        (C * (side j / ell (z / η) j) ^ ((d : ℝ) - wholeU d s)) ^ M *
          ∫ X, f X ^ 2 ∂wholeLaw d N s b β V

end RieszPoincare.Providers.WholeMicro
