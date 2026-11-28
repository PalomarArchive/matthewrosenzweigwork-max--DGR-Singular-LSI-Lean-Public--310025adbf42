import RieszPoincare.Providers.BPLimit.Interfaces

set_option autoImplicit false

/-!
# Sub-step `Prop`s for LD-4 `BPLimit.BPLimitEquationStep` (E-64)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, L3887–L3955


specified as a shared helper).

Every `LD4…Step` below is a `Prop` (NOT a theorem).  `Assembly.lean` proves
`bpLimitEquation_of_steps : LD4ThetaEnergyStep → LD4FiniteNStep → LD4LimitPassStep →
LD4LocalizeStep → LD4DenseStep → BPLimit.BPLimitEquationStep`.

## The dual defect
`ldDefect s bds β v μ = ∫ div v dμ − (β/2)∬(v(x)−v(y))·∇g(x−y) dμdμ`; `BPMarkedIneq` is
`|ldDefect| ≤ L∫|v|dμ` (`bpMarkedIneq_iff`, `Assembly.lean`).  For the tag-centred empirical
measure `μ̃_N` the double integral is the finite sum `N^{-2}∑_{i,j}`, the diagonal contributing `0`
(`v(x)−v(x) = 0`), i.e. `N^{-1}⟨∇(βH_N), Y⟩` with `Yᵢ = v(xᵢ−x₁)` off collisions (L3896–L3899).

## Cylinder weights
`cylW φ Φ μ = Φ(⟨μ,φ₁⟩,…,⟨μ,φₙ⟩)` with `φᵢ ∈ C_c^∞`, `φᵢ ≥ 0`, `Φ ∈ C^∞` bounded and `≥ 0`
(`CylWeightData`).  These are the "bounded smooth cylinder functions" of L3905–L3909.  On the
configuration side `X ↦ cylW φ Φ (μ̃_X)` is `C^∞` (`BPFixed.tagPairing_tagMeasure`), so N1
(`LD4.taggedCylIdentity`, proved in `CylIdentity.lean`) applies with weight `G = cylW φ Φ ∘ μ̃`.

## Lanes
* **N1** `taggedCylIdentity` (proved): the cylinder-weighted tagged first-order identity.
* **LD4-F** `LD4FiniteNStep` (L3900–L3917): N1 divided by `N`, with `|∇b_N| ≤ L`:
  `E_{ν_k}[G(μ̃)(σ·ldDefect_{β_k}(μ̃) − L⟨μ̃,|v|⟩)] ≤ ε_k → 0` for `|σ| ≤ 1`.  The errors are
  `div v(0)/N`, `2‖v‖∞√(ℰ/N)`-type and `N^{-1}E[f² D_Y G] = O(1/N)` (L3901–L3916).
* **LD4-L** `LD4LimitPassStep` (L3926–L3932): the weighted functional passes to every law limit
  under `CylLawLimit`, given the shear bounds and, for `β > 0`, the `Θ`-integrated `t`-energy

  cutoff is in `C₀(ℝ^{2d})` (one point may escape); the cutoff error is `O(δ^{t−s})`; at `β = 0`
  the pair term vanishes by `β_k^{1−s/t}` interpolation.
* **LD4-E** `LD4ThetaEnergyStep` (L3801–L3805, the named energy premise): `E_Θ[pairEnergy t μ] ≤

  E-64's own statement (see the correspondence note on the definition).

  integrable `H` with `∫ G·H dΘ ≤ 0` for every cylinder weight `G` is `≤ 0` `Θ`-a.e.
* **LD4-D** `LD4DenseStep` (L3949–L3950, "separability of smooth compact vector fields"): a
  countable family `𝒱 ⊆ C_c^∞` such that the dual relation on `𝒱` gives it for every `v ∈ C_c^∞`
  (finite `μ`; finite `t₁`-energy when `β > 0`).
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.LD4

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.BPLimit
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore

variable {d : ℕ}

/-! ### Carriers -/

/-- The dual defect `∫ div v dμ − (β/2)∬(v(x)−v(y))·∇g(x−y) dμdμ`. -/
noncomputable def ldDefect (s bds β : ℝ) (v : OneParticle d → OneParticle d)
    (μ : Measure (OneParticle d)) : ℝ :=
  ∫ x, divergence v x ∂μ -
    β / 2 * ∫ p, ⟪v p.1 - v p.2, gradient (rieszG s bds) (p.1 - p.2)⟫ ∂(μ.prod μ)

/-- The one-sided integrand `σ·ldDefect − L∫|v|dμ` (`σ = ±1` gives the two halves of
`BPMarkedIneq`). -/
noncomputable def ldIntegrand (s bds β L σ : ℝ) (v : OneParticle d → OneParticle d)
    (μ : Measure (OneParticle d)) : ℝ :=
  σ * ldDefect s bds β v μ - L * ∫ x, ‖v x‖ ∂μ

/-- Data of a nonnegative bounded smooth cylinder weight `Φ(⟨μ,φ₁⟩,…,⟨μ,φₙ⟩)`. -/
def CylWeightData {n : ℕ} (φ : Fin n → OneParticle d → ℝ) (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ i, CcNonneg (φ i) ∧ ContDiff ℝ ∞ (φ i)) ∧ ContDiff ℝ ∞ Φ ∧ (∃ M : ℝ, ∀ y, |Φ y| ≤ M) ∧
    ∀ y, 0 ≤ Φ y

/-- The cylinder weight `Φ(⟨μ,φ₁⟩,…,⟨μ,φₙ⟩)`. -/
noncomputable def cylW {n : ℕ} (φ : Fin n → OneParticle d → ℝ) (Φ : (Fin n → ℝ) → ℝ)
    (μ : Measure (OneParticle d)) : ℝ :=
  Φ fun i => tagPairing μ (φ i)

/-! ### Sub-step `Prop`s -/

/--
S3): for `β > 0`, every law limit `Θ` (with `β_{τ k} → β`) has `Θ`-integrated `t`-energy at most
`C/β`, `C` the constant of the sequence shear bound (pre-limit diagonal cost `M/N → 0`).


existed when this was written (2026-11-26), so this is E-64's own statement.  The assembly only
uses the consequence `∫⁻ pairEnergy t μ ∂Θ < ⊤`; any E-62 form with a finite right side (e.g.
`≤ C/β + 1`) adapts by `lt_of_le_of_lt`. -/
def LD4ThetaEnergyStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L C₁ κ α : ℝ,
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    BPTestSeq d s bds B L C₁ κ α N βs bs g →
  ∀ t C : ℝ, s < t → t < d → BPSeqShearBound d s bds N βs bs g t C →
  ∀ τ : ℕ → ℕ, StrictMono τ → ∀ β : ℝ, Tendsto (fun k => βs (τ k)) atTop (𝓝 β) → 0 < β →
  ∀ Θ : Measure (Measure (OneParticle d)), IsProbabilityMeasure Θ →
    (∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) → CylLawLimit (fun k => bpNu d s bds N βs bs g (τ k)) Θ →
  ∫⁻ μ, pairEnergy t μ ∂Θ ≤ ENNReal.ofReal (C / β)

/-- **LD4-F** (source L3900–L3917): the cylinder-weighted identity N1 divided by `N`, with the
mark bound `|v(xᵢ−x₁)·∇b_N(xᵢ)| ≤ L|v(xᵢ−x₁)|`, gives the pre-limit one-sided dual inequality
with an error `ε_k → 0`, for every `|σ| ≤ 1` and every cylinder weight. -/
def LD4FiniteNStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L C₁ κ α : ℝ,
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    BPTestSeq d s bds B L C₁ κ α N βs bs g →
  ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
  ∀ σ : ℝ, |σ| ≤ 1 →
  ∀ (n : ℕ) (φ : Fin n → OneParticle d → ℝ) (Φ : (Fin n → ℝ) → ℝ), CylWeightData φ Φ →
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ k,
    ∫ X, cylW φ Φ (tagMeasure X) * ldIntegrand s bds (βs k) L σ v (tagMeasure X)
      ∂(bpNu d s bds N βs bs g k) ≤ ε k

/--
`Θ`-integrable and its cylinder-weighted pre-limit expectations converge to the `Θ`-integral,
given the sequence shear bounds and, for `β > 0`, finite `Θ`-integrated `t`-energy. -/
def LD4LimitPassStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L C₁ κ α : ℝ,
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    BPTestSeq d s bds B L C₁ κ α N βs bs g →
  ∀ t C : ℝ, s < t → t < d → BPSeqShearBound d s bds N βs bs g t C →
  ∀ τ : ℕ → ℕ, StrictMono τ → ∀ β : ℝ, Tendsto (fun k => βs (τ k)) atTop (𝓝 β) →
  ∀ Θ : Measure (Measure (OneParticle d)), IsProbabilityMeasure Θ →
    (∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) → CylLawLimit (fun k => bpNu d s bds N βs bs g (τ k)) Θ →
    (0 < β → ∫⁻ μ, pairEnergy t μ ∂Θ < ⊤) →
  ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
  ∀ σ : ℝ, |σ| ≤ 1 →
    Integrable (fun μ => ldIntegrand s bds β L σ v μ) Θ ∧
    ∀ (n : ℕ) (φ : Fin n → OneParticle d → ℝ) (Φ : (Fin n → ℝ) → ℝ), CylWeightData φ Φ →
      Tendsto (fun k => ∫ X, cylW φ Φ (tagMeasure X) *
          ldIntegrand s bds (βs (τ k)) L σ v (tagMeasure X) ∂(bpNu d s bds N βs bs g (τ k)))
        atTop (𝓝 (∫ μ, cylW φ Φ μ * ldIntegrand s bds β L σ v μ ∂Θ))

/--
whose integral against every nonnegative bounded smooth cylinder weight is `≤ 0` is `≤ 0`
`Θ`-a.e.  (On the mass unit ball the Giry σ-algebra is generated by the `C_c^+` pairings,
-/
def LD4LocalizeStep : Prop :=
  ∀ (d : ℕ) (Θ : Measure (Measure (OneParticle d))), IsProbabilityMeasure Θ →
    (∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) →
  ∀ H : Measure (OneParticle d) → ℝ, Integrable H Θ →
    (∀ (n : ℕ) (φ : Fin n → OneParticle d → ℝ) (Φ : (Fin n → ℝ) → ℝ), CylWeightData φ Φ →
      ∫ μ, cylW φ Φ μ * H μ ∂Θ ≤ 0) →
    ∀ᵐ μ ∂Θ, H μ ≤ 0

/-- **LD4-D** (source L3949–L3950; deterministic): a countable family of compactly supported
smooth fields on which the dual relation implies it for every compactly supported smooth field,
for every finite `μ` (with finite `t₁`-energy for some `t₁ ∈ (s,d)` when `β > 0`). -/
def LD4DenseStep : Prop :=
  ∀ (d : ℕ) (s bds β L : ℝ), BPParams d s bds → 0 ≤ β →
  ∃ 𝒱 : Set (OneParticle d → OneParticle d), 𝒱.Countable ∧
    (∀ v ∈ 𝒱, ContDiff ℝ ∞ v ∧ HasCompactSupport v) ∧
    ∀ μ : Measure (OneParticle d), IsFiniteMeasure μ →
      (0 < β → ∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ μ < ⊤) →
      (∀ v ∈ 𝒱, BPMarkedIneq s bds β L v μ) →
      ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
        BPMarkedIneq s bds β L v μ

end RieszPoincare.Providers.LD4
