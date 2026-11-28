import RieszPoincare.Providers.PFixedScale.Interfaces

set_option autoImplicit false

/-!
# Step `Prop`s for lane (c), `PFixedScale.PLimitLogEquationStmt` (§4.6, L3532–L3557)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.6, L3532–L3557
(graph node `cor:Rperturb#limit-log-equation`), which re-runs `pr:macroeu` L2724–L2866 with
the well `V₀,k − b_k`.  Every `…Stmt` below is a `Prop` (NOT a theorem): internal step nodes of
lane (c), never presented as source nodes.  `Assembly.lean` proves
`pLimitLogEquation_of_steps : PBetaZeroACStmt → PMarkedFirstOrderStmt → MarkRepresentStep →
MarkedLogDensityStep → PFixedScale.PLimitLogEquationStmt`.

## The mark in dual form (proof-route deviation, recorded)
The source extracts a bounded limiting gradient mark `F_b`, `|F_b| ≤ L` (L3532–L3535,
L3550–L3553).  Here the limit passage (`PMarkedFirstOrderStmt`) records the mark only through
the inequality it implies, `MarkedFirstOrderIneq`:
`|∫(div v − v·∇V₀) dμ − (β/2)∬(v(x)−v(y))·∇g(x−y) dμdμ| ≤ L ∫|v| dμ`.  Pre-limit this holds up to
the fluctuation because `|v·∇b_k| ≤ L|v|`; both sides are continuous in `μ`, so it passes to every
law limit `Θ`, `Θ`-a.e., with no marked empirical measures, no disintegration and no measurable
selection of `F_b` over a random limit.  The field `F_b` is then produced deterministically, per
`μ`, by duality (`MarkRepresentStep`: the functional is `L`-bounded in `L¹(μ)`).  The step Props
are each implied by the source's argument (the source's `F_b` gives the inequality at once).


The deterministic steps `MarkRepresentStep`, `MarkedLogDensityStep` are stated for a generic
finite measure `μ` (no `ProbabilityMeasure`) and a generic `WeakWell` well, so the bounded-profile
LD-5a is the instance `V = 0`.  The limit-level steps `PBetaZeroACStmt`, `PMarkedFirstOrderStmt`
remain PFixedScale-specific (they identify the `V₀,k`-drift through the one-sided Hessian and are
copy-adaptations of the `ProbabilityMeasure`/`LawLimit` chain of `EuclidLimFirst`).

## Steps
* `PBetaZeroACStmt` (L3539–L3549): at `β = 0`, `Θ`-a.e. `μ ≪ dx`.
* `PMarkedFirstOrderStmt` (L3532–L3538 with L2724–L2817): `Θ`-a.e. absolutely continuous `μ`
  satisfies `MarkedFirstOrderIneq` for all compactly supported smooth `v` (the one-sided Hessian
  identifies the `V₀,k`-part with `∇V₀`, L3536–L3538).
* `MarkRepresentStep` (L3550–L3552, deterministic, generic finite `μ` and `WeakWell` well): the inequality for all `v` gives a
  measurable `F_b` with `|F_b| ≤ L` and the marked first-order equation `MarkedFirstOrderEq`.
* `MarkedLogDensityStep` (L3550–L3557, deterministic, generic finite `μ` and `WeakWell` well; the analogue of the audited
  `EuclidStationary.StationaryPosCore`, now also at `β = 0`): the marked equation gives
  `ρ₀ = c e^{−(V₀−Ψ) − β g*ρ₀}` a.e., `ρ₀ = dμ/dx`, with `Ψ` `L`-Lipschitz, `Ψ(0) = 0`
  (`Ψ` = the normalised Lipschitz representative of `log ρ + V₀ + βg*ρ`, `∇Ψ = F_b`).

  cube-Poincaré + Fatou route with `G = −∇V₀ − βF + F_b`.
* The pointwise representative (L3558–L3562) is proved in `Solution.lean`
  (`solution_of_density_eq_pert`), not a step `Prop`.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PLimLog

open RieszPoincare.Providers.PFixedScale RieszPoincare.Providers.Rperturb
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore

variable {d : ℕ}

/-- The limiting first-order relation with a mark of size `≤ L`, in dual form:
`|∫(div v − v·∇V) dμ − (β/2)∬(v(x)−v(y))·∇g(x−y) dμdμ| ≤ L ∫|v| dμ`. -/
def MarkedFirstOrderIneq (s b β L : ℝ) (V : OneParticle d → ℝ)
    (v : OneParticle d → OneParticle d) (μ : Measure (OneParticle d)) : Prop :=
  |∫ x, (divergence v x - ⟪v x, gradient V x⟫) ∂μ -
      β / 2 * ∫ p, ⟪v p.1 - v p.2, gradient (rieszG s b) (p.1 - p.2)⟫ ∂(μ.prod μ)|
    ≤ L * ∫ x, ‖v x‖ ∂μ

/-- The limiting first-order equation with the mark `F` (source L3550–L3553, `F = F_b`):
`∫(div v − v·(∇V − F)) dμ = (β/2)∬(v(x)−v(y))·∇g(x−y) dμdμ`, i.e. `eq:eufirst` for the well
`V − b` with `∇b` replaced by the mark. -/
def MarkedFirstOrderEq (s b β : ℝ) (V : OneParticle d → ℝ) (F : OneParticle d → OneParticle d)
    (v : OneParticle d → OneParticle d) (μ : Measure (OneParticle d)) : Prop :=
  ∫ x, (divergence v x - ⟪v x, gradient V x - F x⟫) ∂μ =
    β / 2 * ∫ p, ⟪v p.1 - v p.2, gradient (rieszG s b) (p.1 - p.2)⟫ ∂(μ.prod μ)

/-- **Step (c1), `β = 0` absolute continuity** (L3539–L3549): at `β = 0`, every subsequential law
limit `Θ` is carried by absolutely continuous `μ`. -/
def PBetaZeroACStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ L α : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ) (β : ℝ)
    (V₀s ws : ℕ → OneParticle d → ℝ) (V₀ : OneParticle d → ℝ)
    (f : ∀ k, ParticleConfig d (N k) → ℝ),
    PMacroSetting d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f →
    (∃ t₀ C : ℝ, max s (s + 1 - α) < t₀ ∧ t₀ < d ∧ SeqShearMoment d s b N βs V₀s ws f t₀ C) →
    β = 0 →
  ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)),
    IsProbabilityMeasure Θ →
    LawLimit (fun k => pTestLaw d s b N βs V₀s ws f (σ k)) Θ →
  ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, (μ : Measure (OneParticle d)) ≪ volume

/-- **Step (c2), the marked first-order limit** (L3532–L3538 with `pr:macroeu` L2724–L2817):
every subsequential law limit `Θ` is carried by `μ` which, when absolutely continuous, satisfy the
marked first-order inequality with the limit well `V₀` and mark bound `L`, for every compactly
supported smooth `v`. -/
def PMarkedFirstOrderStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ L α : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ) (β : ℝ)
    (V₀s ws : ℕ → OneParticle d → ℝ) (V₀ : OneParticle d → ℝ)
    (f : ∀ k, ParticleConfig d (N k) → ℝ),
    PMacroSetting d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f →
    (∃ t₀ C : ℝ, max s (s + 1 - α) < t₀ ∧ t₀ < d ∧ SeqShearMoment d s b N βs V₀s ws f t₀ C) →
  ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)),
    IsProbabilityMeasure Θ →
    LawLimit (fun k => pTestLaw d s b N βs V₀s ws f (σ k)) Θ →
  ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, (μ : Measure (OneParticle d)) ≪ volume →
    ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      MarkedFirstOrderIneq s b β L V₀ v (μ : Measure (OneParticle d))

/-- A continuous well whose derivative is locally bounded and is its weak gradient (the only
properties of the limit well used by the deterministic steps; the audited
`EuclidPosCore.wellWeakStep` and `limitWell_norm_gradient_le` give it for every `WellSeq` limit,
and it holds trivially for `V = 0`, the bounded-profile case). -/
def WeakWell (V : OneParticle d → ℝ) : Prop :=
  Continuous V ∧ (∀ R : ℝ, ∃ K : ℝ, ∀ x : OneParticle d, ‖x‖ ≤ R → ‖fderiv ℝ V x‖ ≤ K) ∧
    ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ w : OneParticle d,
      ∫ x, fderiv ℝ ψ x w * V x = -∫ x, ψ x * fderiv ℝ V x w

/-- **Step (c3), the mark** (L3550–L3552; deterministic; generic finite `μ`, generic well): a
finite measure satisfying the marked first-order inequality for every
compactly supported smooth `v` (with, when `β > 0`, finite mean `t₁`-energy for some
`s < t₁ < d`, so that the pair term is a genuine integral) satisfies the marked first-order
equation for a measurable mark `F` with `|F| ≤ L` everywhere. -/
def MarkRepresentStep : Prop :=
  ∀ (d : ℕ) (s b β L : ℝ) (V : OneParticle d → ℝ),
    KernelRange d s b → 0 ≤ β → 0 ≤ L → WeakWell V →
  ∀ μ : Measure (OneParticle d), IsFiniteMeasure μ →
    (0 < β → ∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ μ < ⊤) →
    (∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      MarkedFirstOrderIneq s b β L V v μ) →
  ∃ F : OneParticle d → OneParticle d, Measurable F ∧ (∀ x, ‖F x‖ ≤ L) ∧
    ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      MarkedFirstOrderEq s b β V F v μ

/-- **Step (c4), the log-density equation** (L3550–L3557; deterministic; generic finite `μ`,
generic well; the analogue of the audited `EuclidStationary.StationaryPosCore` with the mark,

absolute continuity and the regularity of lane (b), and the marked first-order equation with a
measurable mark `|F| ≤ L`, is absolutely continuous (at `β = 0` this is part of the conclusion,

an `L`-Lipschitz `Ψ` with `Ψ(0) = 0`. -/
def MarkedLogDensityStep : Prop :=
  ∀ (d : ℕ) (s b β L : ℝ) (V : OneParticle d → ℝ),
    KernelRange d s b → 0 ≤ β → WeakWell V →
  ∀ μ : Measure (OneParticle d), IsFiniteMeasure μ → (0 < β → μ ≪ volume) →
    (0 < β → (∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ μ < ⊤) ∧ highFreqEnergy d s μ < ⊤) →
  ∀ F : OneParticle d → OneParticle d, Measurable F → (∀ x, ‖F x‖ ≤ L) →
    (∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      MarkedFirstOrderEq s b β V F v μ) →
  μ ≪ volume ∧ ∃ (c : ℝ) (Ψ : OneParticle d → ℝ), LipschitzWith (Real.toNNReal L) Ψ ∧ Ψ 0 = 0 ∧
    (fun x => (μ.rnDeriv volume x).toReal) =ᵐ[volume]
      fun x => c * Real.exp (-pertWell V Ψ x - β *
        rieszConv s b (fun y => (μ.rnDeriv volume y).toReal) x)

end RieszPoincare.Providers.PLimLog
