import RieszPoincare.Providers.BPLimit.Interfaces

set_option autoImplicit false

/-!
# LD-2 `BPProfileEnergyStep`: sub-step `Prop`s (E-62)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.7, L3803–L3886
(`thm:boundedprofile#profile-energy-bound`), with the shear bounds L3780–L3788 as input.
Target: `RieszPoincare.Providers.BPLimit.BPProfileEnergyStep` (frozen, `BPLimit/Interfaces.lean`).

Every `…Step` below is a `Prop` (NOT a theorem).  `Assembly.lean` proves

* `bpThetaEnergy_of_steps : LD2EmpiricalStep → LD2CylLscStep → BPThetaEnergyStep` (the shared

* `bpProfileEnergy_of_steps : LD2EmpiricalStep → LD2CylLscStep → BPProfileEnergyStep`.

## Route (Fourier form of L3806–L3886)
For `R ≥ 1` and `ε > 0` put `a_R(ζ) = min(|ζ|², R²)|ζ|^{-p}` (`p = d − s`) and the damped weight
`w_{R,ε}(ζ) = a_R(ζ) e^{-ε|ζ|²}` (`ld2Weight`), an integrable weight.  The damping `e^{-ε|ζ|²}`
is the squared characteristic function of a Gaussian mollifier `γ` (the source's `|η̂_ε|²` for a
Gaussian `η_ε`).

* **LD-2a** `LD2EmpiricalStep` (L3815–L3831, finite `N`, deterministic): the mollified empirical
  Fourier energy is bounded by the annular pair sum, a small multiple of the distinct-pair
  `t`-moment, a small constant and the diagonal `O(1/N)`:
  `∫ w_{R,ε} |μ̃̂|² ≤ A N^{-2} ∑_{i≠j} negT_R + η N^{-2} ∑_{i≠j}|xᵢ−xⱼ|^{-t} + η + D/N`, with `A`
  independent of `R`, `η`, `ε`, `N` (`−T̂_R ≥ c a_R`, `annular_identity` for `μ̃ * γ`).
* **LD-2b** `LD2CylLscStep` (L3832–L3851): for an integrable weight `w ≥ 0`, the functional
  `μ ↦ ∫ w |μ̂|²` is lower semicontinuous along cylinder law limits of tagged empirical
  measures: `E_Θ[∫ w|μ̂|²] ≤ liminf_k E_{ν_k}[∫ w|μ̃̂|²]` (the "portmanteau" step).
* **Assembly** (L3852–L3886): the shear bounds give `E_ν[N^{-2}∑ negT] ≤ C/(β_k b)` and
  `E_ν[N^{-2}∑|z|^{-t}] ≤ C/β_k`; LD-2a, LD-2b, `ε ↓ 0` (monotone), `η ↓ 0`, `R ↑ ∞` (monotone)
  give `E_Θ ∫ |ζ|^{2−p}|μ̂|² ≤ A C/(β b)`.  Then `μ̂ ∈ L²` (mass `≤ 1`), so `μ ≪ dx`
  (`absolutelyContinuous_of_charFun`), the high-frequency energy is finite, and the Fourier form
  of the Riesz `t`-energy (`t < s + 2`) gives `E_Θ[pairEnergy t μ] < ∞`.

**Route deviation.** The source proves the lower semicontinuity of `μ ↦ ∫ a_R|μ̂ η̂_ε|²` by the
sup-over-`h` duality formula (L3832–L3840) and applies the portmanteau theorem.  LD-2b instead
localises with a smooth partition `χ_L² + χ_L'² = 1` (IMS identity; the discarded far part is
`∫ w |(χ_L' μ)^|² ≥ 0`, the localisation error is `O(sup_z |ŵ(z)| min(1, |z|²/L²)) → 0` by
Riemann–Lebesgue) and passes `∫ w |(χ_L μ)^|²` through the cylinder class frequency by
frequency.  The finite-`t`-energy conclusion (source L3806–L3810: "continuous truncations … then
`M`") is obtained from the Fourier bound instead (the same `t`, via `t < s + 2`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace RieszPoincare.Providers.LD2

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.BPLimit
open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier

variable {d : ℕ}

/-- The damped Fourier weight `w_{R,ε}(ζ) = min(|ζ|², R²) |ζ|^{s−d} e^{−ε|ζ|²}`. -/
noncomputable def ld2Weight (s R ε : ℝ) (ζ : OneParticle d) : ℝ :=
  min (‖ζ‖ ^ 2) (R ^ 2) * ‖ζ‖ ^ (s - d) * Real.exp (-ε * ‖ζ‖ ^ 2)

/-- The weighted Fourier energy `∫ w(ζ) |μ̂(ζ)|² dζ` (in `ℝ≥0∞`). -/
noncomputable def fourierW (w : OneParticle d → ℝ) (μ : Measure (OneParticle d)) : ℝ≥0∞ :=
  ∫⁻ ζ, ENNReal.ofReal (w ζ * ‖charFun μ ζ‖ ^ 2)

/-- **LD-2a** (L3815–L3831; finite `N`, deterministic).  For `s < t < d` there is `A ≥ 0` such
that for every `R ≥ 1` and `η > 0`, for all small `ε > 0` there is `D` with: for every
configuration of `N ≥ 1` labels at distinct positions,
`∫ w_{R,ε} |μ̃̂|² ≤ A N^{-2} ∑_{i≠j} negT_R(xᵢ−xⱼ) + η N^{-2} ∑_{i≠j}|xᵢ−xⱼ|^{-t} + η + D/N`. -/
def LD2EmpiricalStep : Prop :=
  ∀ (d : ℕ) (s : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d → ∀ t : ℝ, s < t → t < d →
  ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 1 ≤ R → ∀ η : ℝ, 0 < η →
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ D : ℝ, ∀ N : ℕ, 0 < N →
  ∀ X : ParticleConfig d N, (∀ i j, i ≠ j → ParticlePosition X i ≠ ParticlePosition X j) →
    ∫ ζ, ld2Weight s R ε ζ * ‖charFun (tagMeasure X) ζ‖ ^ 2 ≤
      A * (pairNegT s R X / (N : ℝ) ^ 2) + η * (distinctPairSum t X / (N : ℝ) ^ 2) + η +
        D / (N : ℝ)

/-- **LD-2b** (L3832–L3851): lower semicontinuity of `μ ↦ ∫ w |μ̂|²` (`w ≥ 0` integrable) along
cylinder law limits of tagged empirical measures, for sub-probability limits `Θ`. -/
def LD2CylLscStep : Prop :=
  ∀ (d : ℕ) (N : ℕ → ℕ) (ν : ∀ k, Measure (ParticleConfig d (N k))),
    (∀ k, IsProbabilityMeasure (ν k)) → (∀ k, 0 < N k) →
  ∀ Θ : Measure (Measure (OneParticle d)), IsProbabilityMeasure Θ →
    (∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) → CylLawLimit ν Θ →
  ∀ w : OneParticle d → ℝ, Integrable w → (∀ ζ, 0 ≤ w ζ) →
    ∫⁻ μ, fourierW w μ ∂Θ ≤ liminf (fun k => ∫⁻ X, fourierW w (tagMeasure X) ∂(ν k)) atTop

/-- **Shared lemma (LD-2 → LD-4):** the `Θ`-integrated mean `t`-energy is finite (L3806–L3810;
-/
def BPThetaEnergyStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L C₁ κ α : ℝ,
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    BPTestSeq d s bds B L C₁ κ α N βs bs g →
  ∀ t C : ℝ, s < t → t < d → BPSeqShearBound d s bds N βs bs g t C →
  ∀ τ : ℕ → ℕ, StrictMono τ → ∀ β : ℝ, Tendsto (fun k => βs (τ k)) atTop (𝓝 β) → 0 < β →
  ∀ Θ : Measure (Measure (OneParticle d)), IsProbabilityMeasure Θ →
    (∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) → CylLawLimit (fun k => bpNu d s bds N βs bs g (τ k)) Θ →
  ∫⁻ μ, pairEnergy t μ ∂Θ < ⊤

end RieszPoincare.Providers.LD2
