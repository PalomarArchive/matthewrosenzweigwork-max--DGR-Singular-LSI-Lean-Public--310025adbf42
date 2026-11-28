import RieszPoincare.Providers.EuclidMacro.Reduction
import RieszPoincare.Providers.WholeTail.SoftmaxField
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Node interfaces for the residual core `MacroEuCore` of `pr:macroeu`

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.3b
`sec:macroeu`, L2520–L2902.  Graph: `depgraph/DEPGRAPH.md`, nodes `pr:macroeu#*`,
`eq:eumoment`, `eq:eumult`, `eq:eufirst`.

Every `…Stmt` below is a `Prop` (a statement, NOT a theorem).  `Assembly.lean` proves
`macroEuCore_of_parts : EmpiricalTightnessStmt → LimitRegularityStmt → LimitFirstOrderStmt →
StationarySolutionStmt → (RieszKernelPSD …) → MacroEuCore`.

## Carriers
* `ν_N = f_N² P_N` is `testLaw`; `μ_N = N^{-1}∑ δ_{xᵢ}` is `empiricalMeasure`, packaged as a
  `ProbabilityMeasure` by `empiricalProb` (for `N = 0`, where `μ_N` is undefined, a Dirac mass;
  only `N → ∞` matters).
* A law `Θ` of a random probability measure is a probability measure on
  `ProbabilityMeasure (OneParticle d)` (Giry σ-algebra, Mathlib instance).  "The laws of `μ_N`
  under `ν_N` converge weakly to `Θ`" is `LawLimit`, stated through its defining test class:
  `E_{ν_N}[F(μ_N)] → ∫ F dΘ` for every bounded continuous `F` on `P(ℝ^d)` (weak topology).
* `pairEnergy t μ = ∬ |x−y|^{-t} dμ dμ` in `ℝ≥0∞`, with the diagonal counted as `+∞`
  (`edist x x ^ (-t) = ⊤`), so finiteness excludes atoms exactly as the source's `K_M`
  truncation does (L2660–L2669).
* `highFreqEnergy d s μ = ∫_{|ℓ|≥1} |ℓ|^{2−p} |μ̂(ℓ)|² dℓ`, `p = d − s`, with `μ̂ = charFun μ`
  (L2701–L2704).
* `FirstOrderEq` is `eq:eufirst` with the mark already identified (`F_μ = ∇V`, node
  `pr:macroeu#gradient-mark-identification`, L2804–L2817).  Here `∇V` is `gradient V` (the
  Fréchet gradient where `V` is differentiable; the limit well is locally Lipschitz, so this is
  the a.e. gradient by Rademacher).  The pair term is integrated against `μ ⊗ μ`.

## Residual map (E-11's (1)–(7) → nodes)
* `EmpiricalTightnessStmt`: Prokhorov half of `pr:macroeu#tightness` (L2558–L2562), general.
* `LimitRegularityStmt` (`β > 0`): `pr:macroeu#finite-pair-energy` (L2660–L2669) and
  `pr:macroeu#limit-density-regularity` (L2701–L2707), i.e. the template
  `pr:macroeu#fourier-regularity` fed by `eq:eumoment` and `pr:macroeu#annular-shear-bound`.
* `LimitFirstOrderStmt`: `pr:macroeu#finite-n-first-order-identity`, `#marked-limit`,
  `#cylinder-localization`, `eq:eufirst`, `#beta-zero-density`, `#gradient-mark-identification`
  (L2724–L2817).
* `StationarySolutionStmt` (deterministic): `pr:macroeu#desymmetrized-equation`,
  `#anchored-ball-poincare`, `#log-density-fixed-point` (L2819–L2866).
* `pr:macroeu#uniqueness` is E-11's `fixedPoint_unique`, conditional on the E-10 premise
  `RieszKernelPSD`; `pr:macroeu#existence-and-point-mass` and the passage "every subsequential
  limit is the point mass ⇒ convergence in probability" are proved in `Assembly.lean`.
* Leaf nodes offered for parallel work, consumed inside the proofs of the nodes above (not by
  the assembly): `EuMomentStmt` (`eq:eumoment`), `EuMultStmt` (`eq:eumult`).


bound exists only in finite-cutoff form (`softmaxPair_trunc`, explicit high-frequency error
`→ 0`).  No statement here states or assumes the pointwise full-frequency `a = 0` form.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal BoundedContinuousFunction

namespace RieszPoincare.EuclidMacroCore

open RieszPoincare.EuclidMacro RieszPoincare.WholeTail

variable {d : ℕ}

/-! ### Carriers -/

/-- `ν_N = f_N² P_N` (source L2523). -/
noncomputable def testLaw (d N : ℕ) (s b β : ℝ) (V : OneParticle d → ℝ)
    (f : ParticleConfig d N → ℝ) : Measure (ParticleConfig d N) :=
  (macroLaw d N s b β V).withDensity (fun X => ENNReal.ofReal (f X ^ 2))

/-- The empirical measure `μ_N = N^{-1}∑ᵢ δ_{xᵢ}` (source L2529). -/
noncomputable def empiricalMeasure {N : ℕ} (X : ParticleConfig d N) : Measure (OneParticle d) :=
  (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (ParticlePosition X i)

lemma isProbabilityMeasure_empiricalMeasure {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N) :
    IsProbabilityMeasure (empiricalMeasure X) := by
  constructor
  have hN' : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  simp [empiricalMeasure, ENNReal.inv_mul_cancel hN' (ENNReal.natCast_ne_top N)]

/-- `μ_N` as a point of `P(ℝ^d)`; for `N = 0` (no particles) the Dirac mass at `0`. -/
noncomputable def empiricalProb {N : ℕ} (X : ParticleConfig d N) :
    ProbabilityMeasure (OneParticle d) :=
  if hN : 0 < N then ⟨empiricalMeasure X, isProbabilityMeasure_empiricalMeasure hN X⟩
  else ⟨Measure.dirac 0, inferInstance⟩

/-- "The laws of `μ_N` under `ν_N` converge weakly to `Θ`": `E_{ν_k}[F(μ_{N_k})] → ∫ F dΘ`
for every bounded continuous `F : P(ℝ^d) → ℝ` (source L2562 "let `Π` be any subsequential
limit"; `Θ` plays the role of `Π`). -/
def LawLimit {N : ℕ → ℕ} (ν : ∀ k, Measure (ParticleConfig d (N k)))
    (Θ : Measure (ProbabilityMeasure (OneParticle d))) : Prop :=
  ∀ F : ProbabilityMeasure (OneParticle d) →ᵇ ℝ,
    Tendsto (fun k => ∫ X, F (empiricalProb X) ∂(ν k)) atTop (𝓝 (∫ μ, F μ ∂Θ))

/-- Section-standing kernel data (L1912, L65): `d ≥ 2`, `d−2 < s < d`, `b > 0`. -/
def KernelRange (d : ℕ) (s b : ℝ) : Prop :=
  2 ≤ d ∧ (d : ℝ) - 2 < s ∧ s < d ∧ 0 < b

/-- Smooth wells with the common bounds of `th:whole` (eq:wellassumptions, L180–L184),
normalised by `V_N(0) = 0`, converging locally uniformly to `V` (L2523–L2526). -/
def WellSeq (lam Lam C₀ : ℝ) (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ) : Prop :=
  0 < lam ∧ 0 < Lam ∧ 0 ≤ C₀ ∧ (∀ k, ContDiff ℝ ∞ (Vs k)) ∧
    (∀ k x u, fderiv ℝ (fderiv ℝ (Vs k)) x u u ≤ Lam * ‖u‖ ^ 2) ∧
    (∀ k x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient (Vs k) x⟫) ∧ (∀ k, Vs k 0 = 0) ∧
    TendstoLocallyUniformly Vs V atTop

/-- The standing data of `sec:macroeu` (L2521–L2526): exactly the premises of `MacroEuCore`. -/
def MacroSetting (d : ℕ) (s b B lam Lam C₀ : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ) (β : ℝ)
    (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ)
    (f : ∀ k, ParticleConfig d (N k) → ℝ) : Prop :=
  KernelRange d s b ∧ StrictMono N ∧ (∀ k, 0 ≤ βs k ∧ βs k ≤ B) ∧
    Tendsto βs atTop (𝓝 β) ∧ WellSeq lam Lam C₀ Vs V ∧
    (∀ k, ContDiff ℝ ∞ (f k)) ∧ (∀ k, HasCompactSupport (f k)) ∧
    (∀ k, ∫ X, f k X ^ 2 ∂(macroLaw d (N k) s b (βs k) (Vs k)) = 1) ∧
    Tendsto (fun k => PhysicalEnergy (macroLaw d (N k) s b (βs k) (Vs k)) (f k)) atTop (𝓝 0)

/-- A probability solution of the fixed-point equation `ρ = q e^{-β g*ρ}/∫ q e^{-β g*ρ}`
(L2531–L2535), with `g*ρ` a genuine integral at every point: the conclusion shape of
`MacroEuCore`. -/
def IsMacroSolution (s b β : ℝ) (V ρ : OneParticle d → ℝ) : Prop :=
  Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ ∫ x, ρ x = 1 ∧
    (∀ x, Integrable (fun y => rieszG s b (x - y) * ρ y)) ∧
    (∀ x, ρ x = refDensity V x * Real.exp (-β * rieszConv s b ρ x) /
        ∫ y, refDensity V y * Real.exp (-β * rieszConv s b ρ y))

/-- Mean `t`-energy `∬ |x−y|^{-t} dμ(x) dμ(y)`, diagonal counted as `+∞` (L2660–L2669). -/
noncomputable def pairEnergy (t : ℝ) (μ : Measure (OneParticle d)) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, edist x y ^ (-t) ∂μ ∂μ

/-- High-frequency Sobolev energy `∫_{|ℓ|≥1} |ℓ|^{2−p} |μ̂(ℓ)|² dℓ`, `p = d − s`
(L2701–L2704). -/
noncomputable def highFreqEnergy (d : ℕ) (s : ℝ) (μ : Measure (OneParticle d)) : ℝ≥0∞ :=
  ∫⁻ ℓ in {ℓ : OneParticle d | 1 ≤ ‖ℓ‖},
    ENNReal.ofReal (‖ℓ‖ ^ (2 - ((d : ℝ) - s)) * ‖charFun μ ℓ‖ ^ 2)

/-- Divergence `div v = ∑ᵢ ∂ᵢ vᵢ` of a vector field on `ℝ^d`. -/
noncomputable def divergence (v : OneParticle d → OneParticle d) (x : OneParticle d) : ℝ :=
  ∑ i : Fin d, ⟪fderiv ℝ v x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫

/-- `eq:eufirst` (L2770–L2773) with the mark identified, `F_μ = ∇V` (L2804–L2817):
`∫ (div v − v·∇V) dμ = (β/2) ∬ (v(x)−v(y))·∇g(x−y) dμ(x) dμ(y)`. -/
def FirstOrderEq (s b β : ℝ) (V : OneParticle d → ℝ) (v : OneParticle d → OneParticle d)
    (μ : Measure (OneParticle d)) : Prop :=
  ∫ x, (divergence v x - ⟪v x, gradient V x⟫) ∂μ =
    β / 2 * ∫ p, ⟪v p.1 - v p.2, gradient (rieszG s b) (p.1 - p.2)⟫ ∂(μ.prod μ)

/-! ### Node statements -/

/-- **`pr:macroeu#tightness`, Prokhorov half** (L2558–L2562).  If the expected empirical
first moment `E_{ν_k}[∫⟨x⟩ dμ_{N_k}]` is eventually bounded, the laws of `μ_{N_k}` under the
probability measures `ν_k` have a weakly convergent subsequence (`{μ : ∫⟨x⟩dμ ≤ M}` is weakly
compact, Markov gives tightness, Prokhorov gives the limit `Π`). -/
def EmpiricalTightnessStmt : Prop :=
  ∀ (d : ℕ) (N : ℕ → ℕ) (ν : ∀ k, Measure (ParticleConfig d (N k))),
    (∀ k, IsProbabilityMeasure (ν k)) → ∀ C : ℝ≥0∞, C ≠ ⊤ →
    (∀ᶠ k in atTop, ∫⁻ X, ENNReal.ofReal (empiricalPairing X bracket) ∂(ν k) ≤ C) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Θ : Measure (ProbabilityMeasure (OneParticle d)),
      IsProbabilityMeasure Θ ∧ LawLimit (fun k => ν (σ k)) Θ

/-- **`pr:macroeu#finite-pair-energy` + `pr:macroeu#limit-density-regularity`**
(L2658–L2707), at `β > 0`.  For every subsequential limit `Π` (here `Θ`) of the laws of `μ_N`
under `ν_N`, `Π`-a.e. `μ` is absolutely continuous, has finite mean `t₀`-energy for some
`s < t₀ < d`, and `∫_{|ℓ|≥1} |ℓ|^{2−p}|μ̂|² < ∞`. -/
def LimitRegularityStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ) (β : ℝ)
    (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ)
    (f : ∀ k, ParticleConfig d (N k) → ℝ),
    MacroSetting d s b B lam Lam C₀ N βs β Vs V f → 0 < β →
  ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)),
    IsProbabilityMeasure Θ →
    LawLimit (fun k => testLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k)) (f (σ k))) Θ →
  ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, (μ : Measure (OneParticle d)) ≪ volume ∧
    (∃ t₀ : ℝ, s < t₀ ∧ t₀ < d ∧ pairEnergy t₀ (μ : Measure (OneParticle d)) < ⊤) ∧
    highFreqEnergy d s (μ : Measure (OneParticle d)) < ⊤

/-- **`eq:eufirst` with the mark identified** (L2724–L2817: `#finite-n-first-order-identity`,
`#marked-limit`, `#cylinder-localization`, `eq:eufirst`, `#beta-zero-density`,
`#gradient-mark-identification`).  For every subsequential limit `Π` (here `Θ`): at `β = 0`,
`Π`-a.e. `μ` is absolutely continuous (L2775–L2803); and `Π`-a.e. absolutely continuous `μ`
satisfies `∫(div v − v·∇V)dμ = (β/2)∬(v(x)−v(y))·∇g(x−y)dμdμ` for every compactly
supported smooth `v`. -/
def LimitFirstOrderStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ) (β : ℝ)
    (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ)
    (f : ∀ k, ParticleConfig d (N k) → ℝ),
    MacroSetting d s b B lam Lam C₀ N βs β Vs V f →
  ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)),
    IsProbabilityMeasure Θ →
    LawLimit (fun k => testLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k)) (f (σ k))) Θ →
  ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, (β = 0 → (μ : Measure (OneParticle d)) ≪ volume) ∧
    ((μ : Measure (OneParticle d)) ≪ volume →
      ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
        FirstOrderEq s b β V v (μ : Measure (OneParticle d)))

/-- **Desymmetrization and the log-density fixed point** (deterministic; L2819–L2866:
`#desymmetrized-equation`, `#anchored-ball-poincare`, `#log-density-fixed-point`).  An
absolutely continuous probability measure `μ` satisfying the identified first-order equation for
all compactly supported smooth `v`, with (when `β > 0`) finite mean `t₀`-energy for some
`s < t₀ < d` and finite high-frequency energy, is `ρ dx` for a probability solution `ρ` of the
fixed-point equation with the limit well `V`. -/
def StationarySolutionStmt : Prop :=
  ∀ (d : ℕ) (s b β lam Lam C₀ : ℝ) (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ),
    KernelRange d s b → 0 ≤ β → WellSeq lam Lam C₀ Vs V →
  ∀ μ : ProbabilityMeasure (OneParticle d), (μ : Measure (OneParticle d)) ≪ volume →
    (0 < β → (∃ t₀ : ℝ, s < t₀ ∧ t₀ < d ∧ pairEnergy t₀ (μ : Measure (OneParticle d)) < ⊤) ∧
      highFreqEnergy d s (μ : Measure (OneParticle d)) < ⊤) →
    (∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      FirstOrderEq s b β V v (μ : Measure (OneParticle d))) →
  ∃ ρ : OneParticle d → ℝ, IsMacroSolution s b β V ρ ∧
    (μ : Measure (OneParticle d)) = volume.withDensity (fun x => ENNReal.ofReal (ρ x))

/-- **Limit identification** (`Π`-a.e. `μ` is `ρ dx` with `ρ` a probability fixed point;
L2658–L2866).  Not a separate graph node: the conjunction proved in `Assembly.lean` from
`LimitRegularityStmt`, `LimitFirstOrderStmt` and `StationarySolutionStmt`. -/
def LimitSolutionStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ) (β : ℝ)
    (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ)
    (f : ∀ k, ParticleConfig d (N k) → ℝ),
    MacroSetting d s b B lam Lam C₀ N βs β Vs V f →
  ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)),
    IsProbabilityMeasure Θ →
    LawLimit (fun k => testLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k)) (f (σ k))) Θ →
  ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, ∃ ρ : OneParticle d → ℝ, IsMacroSolution s b β V ρ ∧
    (μ : Measure (OneParticle d)) = volume.withDensity (fun x => ENNReal.ofReal (ρ x))

/-! ### Leaf nodes (consumed inside the proofs of the nodes above, not by the assembly) -/

/-- `∑_{i≠j} |xᵢ−xⱼ|^{-t}`. -/
noncomputable def distinctPairSum {N : ℕ} (t : ℝ) (X : ParticleConfig d N) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N,
    if i ≠ j then ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0

/-- **`eq:eumoment`** (L2571–L2590): for `s < t₀ < d` there is `C` such that for all `N ≥ 2`,
`β ∈ [0,B]`, smooth wells with the common bounds and smooth compactly supported `f`,
`(β/N²) E_P[f² ∑_{i≠j}|xᵢ−xⱼ|^{-t₀}] ≤ C[𝓔_P(f) + (Λ+β) E_P f²]`.  (The left side is a lower

must be used through `softmaxPair_trunc` with a limit passage. -/
def EuMomentStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ t₀ : ℝ), KernelRange d s b → 0 ≤ B → 0 < lam → 0 < Lam →
    0 ≤ C₀ → s < t₀ → t₀ < d →
  ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ V : OneParticle d → ℝ, ContDiff ℝ ∞ V →
    (∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2) →
    (∀ x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient V x⟫) → V 0 = 0 →
    ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ENNReal.ofReal (β / (N : ℝ) ^ 2) *
          ∫⁻ X, ENNReal.ofReal (f X ^ 2 * distinctPairSum t₀ X) ∂(macroLaw d N s b β V)
        ≤ ENNReal.ofReal (C * (PhysicalEnergy (macroLaw d N s b β V) f
            + (Lam + β) * ∫ X, f X ^ 2 ∂(macroLaw d N s b β V)))

/-- The frequency annulus `R ≤ |k| ≤ 2R`. -/
def freqAnnulus (R : ℝ) : Set (OneParticle d) := {k | R ≤ ‖k‖ ∧ ‖k‖ ≤ 2 * R}

/-- The annular shear multiplier with `ĝ` replaced by `|ℓ|^{-p}` (the positive constant
`c_{d,s}` of `pr:macroeu#kernel-fourier-transform` factored out; L2607–L2611):
`avg_{R≤|k|≤2R} |(I−k̂⊗k̂)ℓ|² [|ℓ+k|^{-p} + |ℓ−k|^{-p} − 2|ℓ|^{-p}]`. -/
noncomputable def annularMultiplier (d : ℕ) (s R : ℝ) (ℓ : OneParticle d) : ℝ :=
  (volume.real (freqAnnulus (d := d) R))⁻¹ *
    ∫ k in freqAnnulus R, (‖ℓ‖ ^ 2 - ⟪k, ℓ⟫ ^ 2 / ‖k‖ ^ 2) *
      (‖ℓ + k‖ ^ (-((d : ℝ) - s)) + ‖ℓ - k‖ ^ (-((d : ℝ) - s)) - 2 * ‖ℓ‖ ^ (-((d : ℝ) - s)))

/-- **`eq:eumult`** (L2612–L2654): `−T̂_R(ℓ) ≥ c min(|ℓ|²,R²)|ℓ|^{-p}` for `ℓ ≠ 0`, `R > 0`,
stated for the multiplier with `c_{d,s}` factored out. -/
def EuMultStmt : Prop :=
  ∀ (d : ℕ) (s : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d →
  ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → ∀ ℓ : OneParticle d, ℓ ≠ 0 →
    c * min (‖ℓ‖ ^ 2) (R ^ 2) * ‖ℓ‖ ^ (-((d : ℝ) - s)) ≤ -annularMultiplier d s R ℓ

end RieszPoincare.EuclidMacroCore
