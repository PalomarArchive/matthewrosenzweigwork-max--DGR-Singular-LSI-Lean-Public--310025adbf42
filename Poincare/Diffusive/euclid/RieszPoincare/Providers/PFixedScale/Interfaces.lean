import RieszPoincare.Providers.Rperturb.Interfaces
import RieszPoincare.Providers.EuclidMacroCore.Interfaces

set_option autoImplicit false

/-!
# Lane interfaces for `Rperturb.PFixedScaleExclusionStmt` (§4.6, L3492–L3601)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.6
`sec:Rperturb`, paragraph "Macroscopic and shrinking scales" L3492–L3601, consumed by
`sec:closeeu#fixed-scale-exclusion` L3357–L3363.  Graph nodes:
`cor:Rperturb#global-shear-moment`, `#annular-macro-regularity`, `#limit-log-equation`,
`#uniform-density-bound`.

Every `…Stmt` below is a `Prop` (NOT a theorem).  `Assembly.lean` proves
`pFixedScale_of_lanes : PGlobalShearMomentStmt → PAnnularRegularityStmt →
PLimitLogEquationStmt → PUniformDensityBoundStmt → Rperturb.PFixedScaleExclusionStmt`.

## What the perturbed macroscopic limit needs (versus `pr:macroeu`)
`MacroEuStmt` asks `D²V_k ≤ Λ` for the whole well.  For `V_k = V₀,k − b_k` only `V₀,k` has
that bound (`SmoothWellClass`, normalised `V₀,k(0) = 0`); `b_k` is a `SmoothBackground`
(`|∇b_k| ≤ L`, Hölder gradient if `α > 0`, `b_k(0) = 0`, L3532).  The extracted data are
`β_k → β` and `V₀,k → V₀` locally uniformly (`PWellSeq`); no limit of `b_k` is part of the
setting (a lane proof may extract one along a further subsequence, which keeps every law limit).
The limit object is NOT required to be unique or deterministic: for `α = 0` the mark `F_b`
is only a bounded field (L3555–L3557, L3600–L3601), so the lanes speak about every
subsequential law limit `Θ` of the empirical measures, and the assembly proves the fixed-scale
exclusion from "`Θ`-a.e. `μ` has a density `≤ Kρ`" by a law-limit Markov argument (the
source's "continuous mapping theorem", L3361).

## Lanes
* (a) `PGlobalShearMomentStmt` (L3492–L3521): `Q_t(f) ≤ C(E f² + ℰ f)` for
  `t = (s+1−α+d)/2` only, uniformly over normalised perturbed wells (finite `N`).
* (b) `PAnnularRegularityStmt` (L3522–L3530): at `β > 0`, every subsequential limit is a.e.
  absolutely continuous with finite `t₀`-energy and finite high-frequency energy, GIVEN the
  global-shear moment bound along the sequence (premise discharged in the assembly by (a);
  "now uses this established moment bound", L3522–L3523).  The regularity forms are those of
  the audited `LimitRegularityStmt` (FINDINGS 2026-11-25: no stronger forms are cited).
* (c) `PLimitLogEquationStmt` (L3532–L3557): a.e. limit `μ` (with, at `β > 0`, the regularity of
  (b) as a per-`μ` premise, exactly as the audited `StationarySolutionStmt`) is `ρ dx` with
  `ρ = q_Ψ e^{−β g*ρ}/∫ q_Ψ e^{−β g*ρ}`, `q_Ψ ∝ e^{−V₀+Ψ}`, `Ψ` `L`-Lipschitz, `Ψ(0) = 0`.
  Encoded as `IsMacroSolution s b β (V₀ − Ψ) ρ` (`refDensity (V₀ − Ψ) = q_Ψ`).  Like (b) it takes
  the sequence moment premise (for every `β`), discharged by (a) in the assembly.
* (d) `PUniformDensityBoundStmt` (L3558–L3601): every such `ρ` is `≤ Kρ` with `Kρ` depending
  only on `d,s,b,B,λ,Λ,C₀,L,α` (the source's `e^{BC₃}C₂`).
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PFixedScale

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain
open RieszPoincare.Providers.Rperturb RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore

variable {d : ℕ}

/-! ### Carriers -/

/-- The perturbed well `V₀ − w`. -/
noncomputable def pertWell (V₀ w : OneParticle d → ℝ) : OneParticle d → ℝ :=
  fun x => V₀ x - w x

/-- The extracted perturbed wells of L3532–L3535: `V₀,k` smooth centred wells of the `th:whole`
class with `V₀,k(0) = 0`, `w_k` smooth backgrounds with `w_k(0) = 0`, and `V₀,k → V₀` locally
uniformly. -/
def PWellSeq (lam Lam C₀ L α : ℝ) (V₀s ws : ℕ → OneParticle d → ℝ)
    (V₀ : OneParticle d → ℝ) : Prop :=
  (∀ k, SmoothWellClass d lam Lam C₀ (V₀s k) ∧ V₀s k 0 = 0) ∧
    (∀ k, SmoothBackground d L α (ws k) ∧ ws k 0 = 0) ∧
    TendstoLocallyUniformly V₀s V₀ atTop

/-- The standing data of the perturbed macroscopic limit (L3532–L3535 with `sec:macroeu`
L2521–L2526): parameters of `cor:Rperturb`, `N` strictly increasing, `β_k ∈ [0,B]`,
`β_k → β`, extracted perturbed wells, smooth compactly supported tests with `E f_k² = 1` and
`ℰ(f_k) → 0` under `P_k = macroLaw … (V₀,k − w_k)`. -/
def PMacroSetting (d : ℕ) (s b B lam Lam C₀ L α : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ) (β : ℝ)
    (V₀s ws : ℕ → OneParticle d → ℝ) (V₀ : OneParticle d → ℝ)
    (f : ∀ k, ParticleConfig d (N k) → ℝ) : Prop :=
  RperturbParams d s b lam Lam C₀ L α ∧ StrictMono N ∧ (∀ k, 0 ≤ βs k ∧ βs k ≤ B) ∧
    Tendsto βs atTop (𝓝 β) ∧ PWellSeq lam Lam C₀ L α V₀s ws V₀ ∧
    (∀ k, ContDiff ℝ ∞ (f k)) ∧ (∀ k, HasCompactSupport (f k)) ∧
    (∀ k, ∫ X, f k X ^ 2 ∂(macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k))) = 1) ∧
    Tendsto (fun k => PhysicalEnergy (macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k)))
      (f k)) atTop (𝓝 0)

/-- `ν_k = f_k² P_k` for the perturbed setting. -/
noncomputable def pTestLaw (d : ℕ) (s b : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ)
    (V₀s ws : ℕ → OneParticle d → ℝ) (f : ∀ k, ParticleConfig d (N k) → ℝ) (k : ℕ) :
    Measure (ParticleConfig d (N k)) :=
  testLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k)) (f k)

/-- The global-shear moment bound along a sequence (the conclusion of lane (a) instantiated on
the sequence): `(β_k/N_k²) E[f_k² ∑_{i≠j}|xᵢ−xⱼ|^{-t₀}] ≤ C(E f_k² + ℰ f_k)`. -/
def SeqShearMoment (d : ℕ) (s b : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ)
    (V₀s ws : ℕ → OneParticle d → ℝ) (f : ∀ k, ParticleConfig d (N k) → ℝ) (t₀ C : ℝ) :
    Prop :=
  ∀ k, ENNReal.ofReal (βs k / (N k : ℝ) ^ 2) *
      ∫⁻ X, ENNReal.ofReal (f k X ^ 2 * distinctPairSum t₀ X)
        ∂(macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k)))
    ≤ ENNReal.ofReal (C * (∫ X, f k X ^ 2 ∂(macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k)))
        + PhysicalEnergy (macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k))) (f k)))

/-! ### Lane statements -/

/-- **(a) `cor:Rperturb#global-shear-moment`** (L3492–L3521), at the single exponent
`t = (s+1−α+d)/2` (so `max(s, s+1−α) = s+1−α < t < d`; the only value consumed, and the `t` of

with `Q_t(f) = (β/N²) E[f² ∑_{i≠j}|xᵢ−xⱼ|^{-t}] ≤ C(E f² + ℰ f)` for all `N ≥ 2`, `β ∈ [0,B]`,
normalised smooth perturbed wells and smooth compactly supported `f` (left side a lower
integral).  The proof uses the proved confining estimate `PConfining.pConfiningEstimate` for
the drift term (L3509–L3512). -/
def PGlobalShearMomentStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ L α : ℝ), RperturbParams d s b lam Lam C₀ L α →
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, PerturbedNormClass d lam Lam C₀ L α V →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ENNReal.ofReal (β / (N : ℝ) ^ 2) *
        ∫⁻ X, ENNReal.ofReal (f X ^ 2 * distinctPairSum ((s + 1 - α + d) / 2) X) ∂(macroLaw d N s b β V)
      ≤ ENNReal.ofReal (C * (∫ X, f X ^ 2 ∂(macroLaw d N s b β V)
          + PhysicalEnergy (macroLaw d N s b β V) f))

/-- **(b) `cor:Rperturb#annular-macro-regularity`** (L3522–L3530, with
`pr:macroeu#fourier-regularity`
L2658–L2707): at `β > 0`, given the global-shear moment bound along the sequence for some
`max(s, s+1−α) < t₀ < d`, every subsequential law limit `Θ` of the empirical measures under
`ν_k` is carried by absolutely continuous `μ` with finite mean `t₁`-energy for some
`s < t₁ < d` and finite high-frequency energy (the audited `LimitRegularityStmt` forms). -/
def PAnnularRegularityStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ L α : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ) (β : ℝ)
    (V₀s ws : ℕ → OneParticle d → ℝ) (V₀ : OneParticle d → ℝ)
    (f : ∀ k, ParticleConfig d (N k) → ℝ),
    PMacroSetting d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f → 0 < β →
    (∃ t₀ C : ℝ, max s (s + 1 - α) < t₀ ∧ t₀ < d ∧ SeqShearMoment d s b N βs V₀s ws f t₀ C) →
  ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)),
    IsProbabilityMeasure Θ →
    LawLimit (fun k => pTestLaw d s b N βs V₀s ws f (σ k)) Θ →
  ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, (μ : Measure (OneParticle d)) ≪ volume ∧
    (∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ (μ : Measure (OneParticle d)) < ⊤) ∧
    highFreqEnergy d s (μ : Measure (OneParticle d)) < ⊤

/-- **(c) `cor:Rperturb#limit-log-equation`** (L3532–L3557): for every subsequential law limit
`Θ`, `Θ`-a.e. `μ` satisfying (when `β > 0`) the regularity of (b) is `ρ dx` for a probability
density `ρ` with `g*ρ` a genuine integral at every point and
`ρ = q_Ψ e^{−β g*ρ} / ∫ q_Ψ e^{−β g*ρ}`, `q_Ψ = Z_Ψ^{-1} e^{−V₀+Ψ}`, for an `L`-Lipschitz
`Ψ` with `Ψ(0) = 0` (`Ψ` = the normalised Lipschitz representative of
`log ρ + V₀ + β g*ρ`, `∇Ψ = F_b`, `|F_b| ≤ L`).  At `β = 0` absolute continuity is part of the
conclusion (L3539–L3549).  For every `β`, the global-shear moment bound along the sequence is a
premise (discharged by (a) in the assembly): passing the pre-limit first-order identity to the
limit needs the diagonal cutoff of the pair force, controlled by `Q_t` (L3521), as `euMoment`
-/
def PLimitLogEquationStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ L α : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ) (β : ℝ)
    (V₀s ws : ℕ → OneParticle d → ℝ) (V₀ : OneParticle d → ℝ)
    (f : ∀ k, ParticleConfig d (N k) → ℝ),
    PMacroSetting d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f →
    (∃ t₀ C : ℝ, max s (s + 1 - α) < t₀ ∧ t₀ < d ∧ SeqShearMoment d s b N βs V₀s ws f t₀ C) →
  ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)),
    IsProbabilityMeasure Θ →
    LawLimit (fun k => pTestLaw d s b N βs V₀s ws f (σ k)) Θ →
  ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ,
    (0 < β → (μ : Measure (OneParticle d)) ≪ volume ∧
      (∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ (μ : Measure (OneParticle d)) < ⊤) ∧
      highFreqEnergy d s (μ : Measure (OneParticle d)) < ⊤) →
    ∃ (ρ Ψ : OneParticle d → ℝ), LipschitzWith (Real.toNNReal L) Ψ ∧ Ψ 0 = 0 ∧
      IsMacroSolution s b β (pertWell V₀ Ψ) ρ ∧
      (μ : Measure (OneParticle d)) = volume.withDensity (fun x => ENNReal.ofReal (ρ x))

/-- **(d) `cor:Rperturb#uniform-density-bound`** (L3558–L3601): there is `Kρ` depending only on
`d,s,b,B,λ,Λ,C₀,L,α` such that for every `β ∈ [0,B]`, every locally uniform limit `V₀` of
normalised smooth wells of the `th:whole` class, every `L`-Lipschitz `Ψ` with `Ψ(0) = 0` and
every probability solution `ρ` of `ρ = q_Ψ e^{−β g*ρ}/∫ q_Ψ e^{−β g*ρ}`, `ρ ≤ Kρ`
(the source's `ρ ≤ e^{BC₃} q_Ψ ≤ e^{BC₃} C₂`). -/
def PUniformDensityBoundStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ L α : ℝ), RperturbParams d s b lam Lam C₀ L α →
  ∃ Kρ : ℝ, ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ (V₀s : ℕ → OneParticle d → ℝ) (V₀ : OneParticle d → ℝ),
    (∀ k, SmoothWellClass d lam Lam C₀ (V₀s k) ∧ V₀s k 0 = 0) →
    TendstoLocallyUniformly V₀s V₀ atTop →
  ∀ Ψ : OneParticle d → ℝ, LipschitzWith (Real.toNNReal L) Ψ → Ψ 0 = 0 →
  ∀ ρ : OneParticle d → ℝ, IsMacroSolution s b β (pertWell V₀ Ψ) ρ → ∀ x, ρ x ≤ Kρ

end RieszPoincare.Providers.PFixedScale
