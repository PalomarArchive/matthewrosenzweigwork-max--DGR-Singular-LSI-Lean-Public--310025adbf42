import RieszPoincare.Providers.BoundedProfile.Interfaces

set_option autoImplicit false

/-!
# Step `Prop`s for `thm:boundedprofile#fixed-level-exclusion` (E-46)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.7 `sec:Rbounded`,
"Fixed levels, observed from a tag", L3763–L4030.  Graph nodes
`thm:boundedprofile#fixed-level-exclusion`, `#tagged-profile-compactness`, `#limit-density-bound`
(with `#shear-moment-bounds`, `#profile-energy-bound`, `#tagged-first-order-equation` inside the
proof of the latter).

Every `…Step` below is a `Prop` (a statement, NOT a theorem).  `Assembly.lean` proves
`bpFixedLevel_of_steps : BPTagReductionStep → BPTaggedDensityStep → BPFixedLevelExclusionStmt`
and `taggedDensity_of_limitSteps : BPTaggedCompactnessStep → BPLimitDensityBoundStep →
BPTaggedDensityStep`.

## Carriers
* `μ̃_N = N^{-1}∑ⱼ δ_{xⱼ−x₁}` (L3767) is `tagMeasure X` (tag = label `0`; `0` measure if `N = 0`).
* Profiles are measures on `ℝ^d` (Giry σ-algebra, Mathlib instance); a law `Π` of a random profile
  is a probability measure on `Measure (OneParticle d)` carried by the mass unit ball.
* "The laws of `μ̃_N` under `ν_N` converge to `Π` in the vague topology" (L3768–L3774) is
  `CylLawLimit`, stated on its cylinder test class: `E_{ν_k}[Φ(⟨μ̃,φ₁⟩,…,⟨μ̃,φₙ⟩)] →
  ∫ Φ(⟨μ,φ₁⟩,…,⟨μ,φₙ⟩) dΠ` for `Φ` bounded continuous and `φᵢ ∈ C_c(ℝ^d)`, `φᵢ ≥ 0`.  On the
  compact mass unit ball these cylinders are dense in the continuous functions
  (Stone–Weierstrass; the source uses the same reduction at L3949–L3950), and nonnegative `φᵢ`
  generate the same algebra since `φ = φ⁺ − φ⁻`.  The pairing is `⟨μ,φ⟩ = (∫⁻ φ dμ).toReal`
  (a genuine value for mass `≤ 1`; measurable in `μ`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace RieszPoincare.Providers.BPFixed

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.EuclidBulk
open RieszPoincare.Providers.WholeMain (testMeasure FirstViolation wholeU)

variable {d : ℕ}

/-! ### Carriers -/

/-- The tag-centred empirical measure `μ̃_N = N^{-1}∑ⱼ δ_{xⱼ−x₁}` (L3767), tag = label `0`. -/
noncomputable def tagMeasure {N : ℕ} (X : ParticleConfig d N) : Measure (OneParticle d) :=
  if h : 0 < N then
    (N : ℝ≥0∞)⁻¹ • ∑ j : Fin N,
      Measure.dirac (ParticlePosition X j - ParticlePosition X ⟨0, h⟩)
  else 0

/-- The pairing `⟨μ, φ⟩ = (∫⁻ φ dμ).toReal` of a profile with a nonnegative test. -/
noncomputable def tagPairing (μ : Measure (OneParticle d)) (φ : OneParticle d → ℝ) : ℝ :=
  (∫⁻ x, ENNReal.ofReal (φ x) ∂μ).toReal

/-- Nonnegative compactly supported continuous spatial tests. -/
def CcNonneg (φ : OneParticle d → ℝ) : Prop :=
  Continuous φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x

/-- "The laws of `μ̃_{N_k}` under `ν_k` converge vaguely to `Π`", on the cylinder test class. -/
def CylLawLimit {N : ℕ → ℕ} (ν : ∀ k, Measure (ParticleConfig d (N k)))
    (Θ : Measure (Measure (OneParticle d))) : Prop :=
  ∀ (n : ℕ) (φ : Fin n → OneParticle d → ℝ), (∀ i, CcNonneg (φ i)) →
    ∀ Φ : (Fin n → ℝ) →ᵇ ℝ,
      Tendsto (fun k => ∫ X, Φ (fun i => tagPairing (tagMeasure X) (φ i)) ∂(ν k)) atTop
        (𝓝 (∫ μ, Φ (fun i => tagPairing μ (φ i)) ∂Θ))

/-- The test laws `ν_k = g_k² P_k` of a `BPTestSeq`. -/
noncomputable abbrev bpNu (d : ℕ) (s bds : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ)
    (bs : ℕ → OneParticle d → ℝ) (g : ∀ k, ParticleConfig d (N k) → ℝ) (k : ℕ) :
    Measure (ParticleConfig d (N k)) :=
  testMeasure (bpLaw d (N k) s bds (βs k) (bs k)) (g k)

/-! ### Steps for the assembly of `BPFixedLevelExclusionStmt` -/

/-- **Tag reduction** (L4005–L4017).  With `r = 2^{-j}`: on `F(r)` some cell carries more than
`K N r^u` labels, all within distance `√d r` of each of them, so by symmetry of `ν_N`,
`K r^u ν_N(F(r)) ≤ ν_N(I₁ = 1) ≤ ν_N(μ̃_N(B̄(0,√d r)) ≥ K r^u)`. -/
def BPTagReductionStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∀ K : ℝ, 0 < K → ∀ (M j : ℕ),
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    BPTestSeq d s bds B L C₁ κ α N βs bs g → ∀ k,
      ENNReal.ofReal (K * (((2 : ℝ) ^ j)⁻¹) ^ wholeU d s) *
          bpNu d s bds N βs bs g k {X | FirstViolation K (wholeU d s) M j X}
        ≤ bpNu d s bds N βs bs g k
            {X | ENNReal.ofReal (K * (((2 : ℝ) ^ j)⁻¹) ^ wholeU d s) ≤
              tagMeasure X (Metric.closedBall 0 (Real.sqrt d * ((2 : ℝ) ^ j)⁻¹))}

/-- **Tagged density bound in probability** (consequence of `#tagged-profile-compactness` and
`#limit-density-bound` through the portmanteau theorem, L4018–L4028): there is a constant `C`
(the source's `C_* = |B₁|^{-1} e^{L + BC_g/|B₁|}`) such that for every nonnegative `φ ∈ C_c`
and `ε > 0`, `ν_N(⟨μ̃_N, φ⟩ ≥ C∫φ + ε) → 0`. -/
def BPTaggedDensityStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    BPTestSeq d s bds B L C₁ κ α N βs bs g →
  ∀ φ : OneParticle d → ℝ, CcNonneg φ → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun k => bpNu d s bds N βs bs g k
        {X | C * (∫ x, φ x) + ε ≤ tagPairing (tagMeasure X) φ}) atTop (𝓝 0)

/-! ### Steps for the assembly of `BPTaggedDensityStep` -/

/-- **`thm:boundedprofile#tagged-profile-compactness`** (L3765–L3774): the positive measures of
mass at most one are vaguely compact and metrizable, so the laws of `μ̃_{N_k}` under probability
laws `ν_k` have a subsequential vague limit `Π`, carried by the mass unit ball. -/
def BPTaggedCompactnessStep : Prop :=
  ∀ (d : ℕ) (N : ℕ → ℕ) (ν : ∀ k, Measure (ParticleConfig d (N k))),
    (∀ k, IsProbabilityMeasure (ν k)) → (∀ k, 0 < N k) →
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ Θ : Measure (Measure (OneParticle d)),
      IsProbabilityMeasure Θ ∧ (∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) ∧ CylLawLimit (fun k => ν (τ k)) Θ

/-- **`thm:boundedprofile#limit-density-bound`** (L3776–L4003, with `#shear-moment-bounds`,
`#profile-energy-bound`, `#tagged-first-order-equation`): there is `C` (the source's
`C_* = |B₁|^{-1} e^{L + BC_g/|B₁|}`, depending only on `d, s, b_{d,s}, B, L`) such that for every
subsequential vague limit `Π` of the laws of `μ̃_N` under `ν_N`, `Π`-a.e. profile has density at
most `C` (the zero measure included). -/
def BPLimitDensityBoundStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    BPTestSeq d s bds B L C₁ κ α N βs bs g →
  ∀ τ : ℕ → ℕ, StrictMono τ → ∀ Θ : Measure (Measure (OneParticle d)),
    IsProbabilityMeasure Θ → (∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) →
    CylLawLimit (fun k => bpNu d s bds N βs bs g (τ k)) Θ →
    ∀ᵐ μ ∂Θ, μ ≤ ENNReal.ofReal C • (volume : Measure (OneParticle d))

end RieszPoincare.Providers.BPFixed
