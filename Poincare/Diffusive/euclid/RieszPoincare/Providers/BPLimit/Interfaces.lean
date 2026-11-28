import RieszPoincare.Providers.BPFixed.Steps
import RieszPoincare.Providers.EuclidFourier.LimitPrep
import RieszPoincare.Providers.PFixedScale.Interfaces

set_option autoImplicit false

/-!
# Lane `Prop`s for `BPFixed.BPLimitDensityBoundStep` (E-55)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.7, L3776–L4003
(`thm:boundedprofile#limit-density-bound`, with `#shear-moment-bounds`, `#profile-energy-bound`,



Every `…Step` below is a `Prop` (NOT a theorem).  `Assembly.lean` proves
`bpLimitDensity_of_lanes : BPShearMomentStep → BPProfileEnergyStep → BPLimitEquationStep →
BPMarkRepresentStep → BPDensityFromEquationStep → BPFixed.BPLimitDensityBoundStep`.

## Lanes
* **LD-1** `BPShearMomentStep` (L3780–L3802, finite `N`): for `s < t < d`, uniformly over the
  smooth class (`b` in the Hessian alternative, or `s+1−α < t`) and smooth compactly supported `f`,
  `(β/N²) E_ν[∑_{i≠j}|xᵢ−xⱼ|^{-t}] ≤ C(E f² + ℰ f)` and, for every `R ≥ 1`,
  `−(β/N²) E_ν[∑_{i≠j} T_R(xᵢ−xⱼ)] ≤ C(E f² + ℰ f)`, `ν = f²P`.  Here `−T_R = b_{d,s}·negT s R`
  (`EuclidFourier.negT` is `−T_R/b`).  Split into `BPShearMomentHessStep` (LD-1H) and
  `BPShearMomentModStep` (LD-1M).  The sequence form `BPSeqShearBound` follows (`E g² = 1`,
  `ℰ` bounded).
* **LD-2** `BPProfileEnergyStep` (L3803–L3886): for `β > 0`, `Θ`-a.e. limit profile is
  absolutely continuous with finite mean `t₁`-energy and finite high-frequency energy
  (`BPLimitReg`, the audited `LimitRegularityStmt` form, now for sub-probability profiles).
* **LD-4** `BPLimitEquationStep` (L3887–L3955 with L3918–L3926): `Θ`-a.e. profile satisfies the
  marked first-order relation in dual form, `BPMarkedIneq`, for every `v ∈ C_c^∞`.
* **LD-3** `BPMarkRepresentStep` (L3918–L3926, L3944): deterministic; the dual inequality gives a
  measurable mark `F`, `|F| ≤ L`, with the marked equation `BPMarkedEq`.
* **LD-5** `BPDensityFromEquationStep` (L3956–L4003): deterministic; the marked equation gives
  `μ ≤ C·Leb` with `C` depending only on `d, s, b_{d,s}, B, L`.  Proved in `Assembly.lean` from
  * **LD-5a** `BPMarkedLogDensityStep` (L3951–L3994): `μ ≪ dx` and `ρ = c e^{Ψ − βg*ρ}`, `Ψ`
    `L`-Lipschitz; and
  * **LD-5b** `BPJensenBoundStep` (L3978–L4003): Jensen on `B(x,1)` and the `C_g` bound.


The source extracts the marked measures and a conditional-mean mark `F_μ` over the random limit
(L3918–L3926).  Here (as in E-51's lane (c)) the limit passage records the mark only through
`|∫ div v dμ − (β/2)∬(v(x)−v(y))·∇g(x−y)| ≤ L∫|v|dμ` (pre-limit `|v·∇b_N| ≤ L|v|`), and the mark is
produced per profile by duality (LD-3).  No joint measurability of `F` over `Θ` is needed.


* `BPMarkedIneq s b β L v μ` and `BPMarkedEq s b β F v μ` have the bodies of E-51's
  `MarkedFirstOrderIneq s b β L V v μ` and `MarkedFirstOrderEq s b β V F v μ` at
  `V = fun _ => 0` verbatim (the instance is `Iff.rfl`).

  the unused premise `μ ≪ volume` dropped.

  recommends: premise `μ ≪ volume` only when `β > 0`, and `μ ≪ volume` added to the conclusion.
  This absorbs the planned separate `β = 0` absolute-continuity piece (LD-5z, L3951–L3955).
  Once E-51's restated steps are integrated, both BP Props follow by instantiating `V := 0`
  (`WeakWell 0` is trivial).
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.BPLimit

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.WholeMain (testMeasure)
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier
open RieszPoincare.Providers.PFixedScale (pertWell)

variable {d : ℕ}

/-! ### LD-1: shear moments at finite `N` -/

/-- The two shear bounds of L3780–L3788 for the test law `ν = f²P`, `P = bpLaw`:
`(β/N²) E_ν[∑_{i≠j}|xᵢ−xⱼ|^{-t}] ≤ C(E_P f² + ℰ_P f)` (lower integral) and, for every `R ≥ 1`,
`(β b_{d,s}/N²) E_ν[∑_{i≠j} negT s R (xᵢ−xⱼ)] ≤ C(E_P f² + ℰ_P f)` (`−T_R = b_{d,s} negT`), with
the annular integrand `ν`-integrable. -/
def BPShearBound (d N : ℕ) (s bds β : ℝ) (b : OneParticle d → ℝ)
    (f : ParticleConfig d N → ℝ) (t C : ℝ) : Prop :=
  ENNReal.ofReal (β / (N : ℝ) ^ 2) *
      ∫⁻ X, ENNReal.ofReal (distinctPairSum t X) ∂(testMeasure (bpLaw d N s bds β b) f)
    ≤ ENNReal.ofReal (C * (∫ X, f X ^ 2 ∂(bpLaw d N s bds β b) +
        PhysicalEnergy (bpLaw d N s bds β b) f)) ∧
  ∀ R : ℝ, 1 ≤ R →
    Integrable (pairNegT s R) (testMeasure (bpLaw d N s bds β b) f) ∧
    β * bds / (N : ℝ) ^ 2 * ∫ X, pairNegT s R X ∂(testMeasure (bpLaw d N s bds β b) f)
      ≤ C * (∫ X, f X ^ 2 ∂(bpLaw d N s bds β b) + PhysicalEnergy (bpLaw d N s bds β b) f)

/-- **LD-1H**: the shear bounds under the lower-Hessian alternative (L3789–L3790: "each one-body
source is bounded below by `−CκN`"), for every `s < t < d`. -/
def BPShearMomentHessStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L C₁ κ α t : ℝ, s < t → t < d →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b → HessLowerAlt κ b →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    BPShearBound d N s bds β b f t C

/-- **LD-1M**: the shear bounds under the gradient-modulus alternative (L3791–L3802: integrate
`∑ div(A∇b)(xᵢ)` once; absorb `|z|^{-s-1+α}` in the `t`-moment), for `max(s, s+1−α) < t < d`. -/
def BPShearMomentModStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L C₁ κ α t : ℝ, s < t → t < d →
    s + 1 - α < t →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b → ModulusAlt s L α b →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    BPShearBound d N s bds β b f t C

/-- **LD-1** `#shear-moment-bounds` (L3780–L3802), finite `N`: for `s < t < d`, uniformly over the
smooth class members that are in the Hessian alternative or satisfy `s+1−α < t` (the source's
choice `max(s, s+1−α) < t < d`). -/
def BPShearMomentStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L C₁ κ α t : ℝ, s < t → t < d →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b → (HessLowerAlt κ b ∨ s + 1 - α < t) →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    BPShearBound d N s bds β b f t C

/-- The shear bounds along a `BPTestSeq`, under `ν_k` (L3780–L3788 as used downstream). -/
def BPSeqShearBound (d : ℕ) (s bds : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ)
    (bs : ℕ → OneParticle d → ℝ) (g : ∀ k, ParticleConfig d (N k) → ℝ) (t C : ℝ) : Prop :=
  ∀ k, ENNReal.ofReal (βs k / (N k : ℝ) ^ 2) *
      ∫⁻ X, ENNReal.ofReal (distinctPairSum t X) ∂(bpNu d s bds N βs bs g k) ≤ ENNReal.ofReal C ∧
    ∀ R : ℝ, 1 ≤ R → Integrable (pairNegT s R) (bpNu d s bds N βs bs g k) ∧
      βs k * bds / (N k : ℝ) ^ 2 * ∫ X, pairNegT s R X ∂(bpNu d s bds N βs bs g k) ≤ C

/-! ### LD-2: profile energy -/

/-- Regularity of a limit profile for `β > 0` (L3870–L3886): `μ ≪ dx`, finite mean `t₁`-energy
for some `s < t₁ < d`, finite high-frequency energy. -/
def BPLimitReg (d : ℕ) (s : ℝ) (μ : Measure (OneParticle d)) : Prop :=
  μ ≪ volume ∧ (∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ μ < ⊤) ∧ highFreqEnergy d s μ < ⊤

/-- **LD-2** `#profile-energy-bound` (L3803–L3886): given the sequence shear bounds, for `β > 0`
every subsequential vague law limit `Θ` (with `β_{τ k} → β`) is carried by regular profiles. -/
def BPProfileEnergyStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L C₁ κ α : ℝ,
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    BPTestSeq d s bds B L C₁ κ α N βs bs g →
  ∀ t C : ℝ, s < t → t < d → BPSeqShearBound d s bds N βs bs g t C →
  ∀ τ : ℕ → ℕ, StrictMono τ → ∀ β : ℝ, Tendsto (fun k => βs (τ k)) atTop (𝓝 β) → 0 < β →
  ∀ Θ : Measure (Measure (OneParticle d)), IsProbabilityMeasure Θ →
    (∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) → CylLawLimit (fun k => bpNu d s bds N βs bs g (τ k)) Θ →
  ∀ᵐ μ ∂Θ, BPLimitReg d s μ

/-! ### LD-4, LD-3: the limit equation and the mark -/

/-- The marked first-order relation in dual form, `V = 0` (body of E-51's
`MarkedFirstOrderIneq` at `V = fun _ => 0`). -/
def BPMarkedIneq (s bds β L : ℝ) (v : OneParticle d → OneParticle d)
    (μ : Measure (OneParticle d)) : Prop :=
  |∫ x, (divergence v x - ⟪v x, gradient (fun _ : OneParticle d => (0 : ℝ)) x⟫) ∂μ -
      β / 2 * ∫ p, ⟪v p.1 - v p.2, gradient (rieszG s bds) (p.1 - p.2)⟫ ∂(μ.prod μ)|
    ≤ L * ∫ x, ‖v x‖ ∂μ

/-- The marked first-order equation with mark `F`, `V = 0` (body of E-51's `MarkedFirstOrderEq`
at `V = fun _ => 0`): `∫(div v + v·F) dμ = (β/2)∬(v(x)−v(y))·∇g(x−y) dμdμ`, the weak form of
`∇ρ = ρ(F − β∇g*ρ)` (L3944–L3948). -/
def BPMarkedEq (s bds β : ℝ) (F : OneParticle d → OneParticle d)
    (v : OneParticle d → OneParticle d) (μ : Measure (OneParticle d)) : Prop :=
  ∫ x, (divergence v x - ⟪v x, gradient (fun _ : OneParticle d => (0 : ℝ)) x - F x⟫) ∂μ =
    β / 2 * ∫ p, ⟪v p.1 - v p.2, gradient (rieszG s bds) (p.1 - p.2)⟫ ∂(μ.prod μ)

/-- **LD-4** `#tagged-first-order-equation`, limit part (L3887–L3955): from
`BPFixed.taggedFirstOrderIdentity` with cylinder weights, the shear bounds, and (for `β > 0`) the
LD-2 regularity, every subsequential vague law limit `Θ` (with `β_{τ k} → β`) is carried by
profiles satisfying the dual marked relation for every `v ∈ C_c^∞`. -/
def BPLimitEquationStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L C₁ κ α : ℝ,
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    BPTestSeq d s bds B L C₁ κ α N βs bs g →
  ∀ t C : ℝ, s < t → t < d → BPSeqShearBound d s bds N βs bs g t C →
  ∀ τ : ℕ → ℕ, StrictMono τ → ∀ β : ℝ, Tendsto (fun k => βs (τ k)) atTop (𝓝 β) →
  ∀ Θ : Measure (Measure (OneParticle d)), IsProbabilityMeasure Θ →
    (∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) → CylLawLimit (fun k => bpNu d s bds N βs bs g (τ k)) Θ →
    (0 < β → ∀ᵐ μ ∂Θ, BPLimitReg d s μ) →
  ∀ᵐ μ ∂Θ, ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
    BPMarkedIneq s bds β L v μ

/-- **LD-3** the mark (L3918–L3926, L3944; deterministic; E-51 `MarkRepresentStep` at `V = 0`

for every `v ∈ C_c^∞` (with finite mean `t₁`-energy when `β > 0`) satisfies the marked equation
for a measurable mark `F` with `|F| ≤ L` everywhere. -/
def BPMarkRepresentStep : Prop :=
  ∀ (d : ℕ) (s bds β L : ℝ), KernelRange d s bds → 0 ≤ β → 0 ≤ L →
  ∀ μ : Measure (OneParticle d), IsFiniteMeasure μ →
    (0 < β → ∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ μ < ⊤) →
    (∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      BPMarkedIneq s bds β L v μ) →
  ∃ F : OneParticle d → OneParticle d, Measurable F ∧ (∀ x, ‖F x‖ ≤ L) ∧
    ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      BPMarkedEq s bds β F v μ

/-! ### LD-5: the deterministic density bound -/

/-- **LD-5a** the log-density equation (L3951–L3994; deterministic; E-51 `MarkedLogDensityStep`

`dμ/dx = c e^{Ψ − β g*ρ}` a.e. with `Ψ` `L`-Lipschitz, `Ψ(0) = 0`. -/
def BPMarkedLogDensityStep : Prop :=
  ∀ (d : ℕ) (s bds β L : ℝ), KernelRange d s bds → 0 ≤ β →
  ∀ μ : Measure (OneParticle d), IsFiniteMeasure μ → (0 < β → μ ≪ volume) →
    (0 < β → (∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ μ < ⊤) ∧ highFreqEnergy d s μ < ⊤) →
  ∀ F : OneParticle d → OneParticle d, Measurable F → (∀ x, ‖F x‖ ≤ L) →
    (∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      BPMarkedEq s bds β F v μ) →
  μ ≪ volume ∧ ∃ (c : ℝ) (Ψ : OneParticle d → ℝ), LipschitzWith (Real.toNNReal L) Ψ ∧ Ψ 0 = 0 ∧
    (fun x => (μ.rnDeriv volume x).toReal) =ᵐ[volume]
      fun x => c * Real.exp (-pertWell (fun _ : OneParticle d => (0 : ℝ)) Ψ x - β *
        rieszConv s bds (fun y => (μ.rnDeriv volume y).toReal) x)

/-- **LD-5b** Jensen and the potential bound (L3978–L4003): a sub-probability `μ ≪ dx` with
`dμ/dx = c e^{Ψ − β g*ρ}` a.e., `Ψ` `L`-Lipschitz, `0 ≤ β ≤ B`, has density at most `C`, with `C`
depending only on `d, s, b_{d,s}, B, L` (the source's `C_* = |B₁|^{-1}e^{L + BC_g/|B₁|}`). -/
def BPJensenBoundStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L : ℝ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ μ : Measure (OneParticle d), μ Set.univ ≤ 1 → μ ≪ volume →
  ∀ (c : ℝ) (Ψ : OneParticle d → ℝ), LipschitzWith (Real.toNNReal L) Ψ → Ψ 0 = 0 →
    (fun x => (μ.rnDeriv volume x).toReal) =ᵐ[volume]
      (fun x => c * Real.exp (-pertWell (fun _ : OneParticle d => (0 : ℝ)) Ψ x - β *
        rieszConv s bds (fun y => (μ.rnDeriv volume y).toReal) x)) →
    μ ≤ ENNReal.ofReal C • (volume : Measure (OneParticle d))

/-- **LD-5** the deterministic density bound (L3956–L4003): there is `C` depending only on
`d, s, b_{d,s}, B, L` such that every sub-probability profile satisfying the marked equation with
a measurable mark `|F| ≤ L` (and, for `β > 0`, the LD-2 regularity) has density at most `C`
(the zero measure included). -/
def BPDensityFromEquationStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L : ℝ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ μ : Measure (OneParticle d), μ Set.univ ≤ 1 →
    (0 < β → BPLimitReg d s μ) →
  ∀ F : OneParticle d → OneParticle d, Measurable F → (∀ x, ‖F x‖ ≤ L) →
    (∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      BPMarkedEq s bds β F v μ) →
    μ ≤ ENNReal.ofReal C • (volume : Measure (OneParticle d))

end RieszPoincare.Providers.BPLimit
