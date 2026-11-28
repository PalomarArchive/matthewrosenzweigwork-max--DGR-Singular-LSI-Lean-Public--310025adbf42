import RieszPoincare.Providers.LD4.Steps

set_option autoImplicit false

/-!
# Assembly of LD-4 `BPLimit.BPLimitEquationStep` from its sub-steps (E-64)

`bpLimitEquation_of_steps : LD4ThetaEnergyStep → LD4FiniteNStep → LD4LimitPassStep →
LD4LocalizeStep → LD4DenseStep → BPLimitEquationStep`.

For each `v ∈ C_c^∞` and `σ = ±1`: LD4-F bounds the cylinder-weighted pre-limit functional by
`ε_{τ k} → 0`; LD4-L identifies its limit as `∫ G·(σ·ldDefect − L∫|v|) dΘ`, which is therefore
`≤ 0`; LD4-Loc localizes to `Θ`-a.e.  The two signs give `BPMarkedIneq` (`bpMarkedIneq_iff`).
The countable family of LD4-D is handled by `ae_ball_iff`, and LD4-D extends to every `v`, using
mass `≤ 1` and, for `β > 0`, the `t₁`-energy of the `BPLimitReg` premise.  LD4-E supplies the
`Θ`-integrated energy that LD4-L needs at `β > 0`.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.LD4

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.BPLimit
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore

variable {d : ℕ}

/-- `BPMarkedIneq` is `|ldDefect| ≤ L∫|v|dμ` (the well term is `⟨v, ∇0⟩ = 0`). -/
theorem bpMarkedIneq_iff (s bds β L : ℝ) (v : OneParticle d → OneParticle d)
    (μ : Measure (OneParticle d)) :
    BPMarkedIneq s bds β L v μ ↔ |ldDefect s bds β v μ| ≤ L * ∫ x, ‖v x‖ ∂μ := by
  have h0 : ∀ x : OneParticle d,
      divergence v x - ⟪v x, gradient (fun _ : OneParticle d => (0 : ℝ)) x⟫ = divergence v x := by
    intro x
    rw [show (fun _ : OneParticle d => (0 : ℝ)) = Function.const _ 0 from rfl, gradient_const,
      inner_zero_right, sub_zero]
  unfold BPMarkedIneq ldDefect
  simp only [h0]

/-- The two one-sided halves give the dual inequality. -/
theorem bpMarkedIneq_of_halves {s bds β L : ℝ} {v : OneParticle d → OneParticle d}
    {μ : Measure (OneParticle d)} (h1 : ldIntegrand s bds β L 1 v μ ≤ 0)
    (h2 : ldIntegrand s bds β L (-1) v μ ≤ 0) : BPMarkedIneq s bds β L v μ := by
  rw [bpMarkedIneq_iff]
  unfold ldIntegrand at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- One sign: the one-sided integrand is `≤ 0` `Θ`-a.e. -/
theorem ae_ldIntegrand_nonpos (hF : LD4FiniteNStep) (hLP : LD4LimitPassStep)
    (hLoc : LD4LocalizeStep) {s bds : ℝ} (hP : BPParams d s bds) {B L C₁ κ α : ℝ}
    {N : ℕ → ℕ} {βs : ℕ → ℝ} {bs : ℕ → OneParticle d → ℝ}
    {g : ∀ k, ParticleConfig d (N k) → ℝ} (hseq : BPTestSeq d s bds B L C₁ κ α N βs bs g)
    {t C : ℝ} (hst : s < t) (htd : t < d) (hSB : BPSeqShearBound d s bds N βs bs g t C)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {β : ℝ} (hβ : Tendsto (fun k => βs (τ k)) atTop (𝓝 β))
    {Θ : Measure (Measure (OneParticle d))} (hΘ : IsProbabilityMeasure Θ)
    (hmass : ∀ᵐ μ ∂Θ, μ Set.univ ≤ 1)
    (hcyl : CylLawLimit (fun k => bpNu d s bds N βs bs g (τ k)) Θ)
    (hEn : 0 < β → ∫⁻ μ, pairEnergy t μ ∂Θ < ⊤)
    {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    {σ : ℝ} (hσ : |σ| ≤ 1) :
    ∀ᵐ μ ∂Θ, ldIntegrand s bds β L σ v μ ≤ 0 := by
  obtain ⟨hInt, hlim⟩ := hLP d s bds hP B L C₁ κ α N βs bs g hseq t C hst htd hSB τ hτ β hβ Θ
    hΘ hmass hcyl hEn v hv hvc σ hσ
  refine hLoc d Θ hΘ hmass _ hInt fun n φ Φ hΦ => ?_
  obtain ⟨ε, hε, hle⟩ := hF d s bds hP B L C₁ κ α N βs bs g hseq v hv hvc σ hσ n φ Φ hΦ
  exact le_of_tendsto_of_tendsto' (hlim n φ Φ hΦ) (hε.comp hτ.tendsto_atTop)
    fun k => hle (τ k)

/-- **Assembly of LD-4**: the sub-steps give `BPLimit.BPLimitEquationStep`. -/
theorem bpLimitEquation_of_steps (hE : LD4ThetaEnergyStep) (hF : LD4FiniteNStep)
    (hLP : LD4LimitPassStep) (hLoc : LD4LocalizeStep) (hD : LD4DenseStep) :
    BPLimitEquationStep := by
  intro d s bds hP B L C₁ κ α N βs bs g hseq t C hst htd hSB τ hτ β hβ Θ hΘ hmass hcyl hreg
  have hβ0 : 0 ≤ β := ge_of_tendsto' hβ fun k => (hseq.2.2.1 (τ k)).1
  have hEn : 0 < β → ∫⁻ μ, pairEnergy t μ ∂Θ < ⊤ := fun hb =>
    lt_of_le_of_lt (hE d s bds hP B L C₁ κ α N βs bs g hseq t C hst htd hSB τ hτ β hβ hb Θ hΘ
      hmass hcyl) ENNReal.ofReal_lt_top
  obtain ⟨𝒱, h𝒱c, h𝒱s, hext⟩ := hD d s bds β L hP hβ0
  have hfam : ∀ᵐ μ ∂Θ, ∀ v ∈ 𝒱, BPMarkedIneq s bds β L v μ := by
    rw [ae_ball_iff h𝒱c]
    intro v hv
    have h1 := ae_ldIntegrand_nonpos hF hLP hLoc hP hseq hst htd hSB hτ hβ hΘ hmass hcyl hEn
      (h𝒱s v hv).1 (h𝒱s v hv).2 (σ := 1) (by norm_num)
    have h2 := ae_ldIntegrand_nonpos hF hLP hLoc hP hseq hst htd hSB hτ hβ hΘ hmass hcyl hEn
      (h𝒱s v hv).1 (h𝒱s v hv).2 (σ := -1) (by norm_num)
    filter_upwards [h1, h2] with μ hμ1 hμ2 using bpMarkedIneq_of_halves hμ1 hμ2
  have hreg' : ∀ᵐ μ ∂Θ, 0 < β → ∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ μ < ⊤ := by
    by_cases hb : 0 < β
    · filter_upwards [hreg hb] with μ h _ using h.2.1
    · exact Eventually.of_forall fun μ h => absurd h hb
  filter_upwards [hmass, hfam, hreg'] with μ hμ hI hR
  have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ ENNReal.one_lt_top⟩
  exact hext μ inferInstance hR hI

end RieszPoincare.Providers.LD4
