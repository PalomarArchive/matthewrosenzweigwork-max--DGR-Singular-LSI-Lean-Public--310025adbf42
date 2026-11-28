import RieszPoincare.Providers.EuclidBulk.Statement
import RieszPoincare.Providers.EuclidMacro.Statement
import RieszPoincare.Providers.WholeTail.WholeTailStatement
import Tablet.LawVariance
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

set_option autoImplicit false

/-!
# Interfaces for the `th:whole` chain (§4.4 `sec:Rlocal`, §4.5 `sec:closeeu`)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`.
Statement of `th:whole` L178–L187; §4.4 `sec:Rlocal` L2903–L3330; §4.5 `sec:closeeu`
L3331–L3391.  Graph: `depgraph/DEPGRAPH.md`, nodes `th:whole`, `sec:closeeu#*`, `sec:Rlocal#*`,
`eq:Rmeso`.

Every `…Stmt` below is a `Prop` (not a theorem): one per substantive open node of the chain.
`Assembly.lean` proves the frozen `th:whole` type from these `Prop`s together with the audited
`EuclideanBulkStmt` (`pr:euclidean-bulk`) and `MacroEuStmt` (`pr:macroeu`).

Carriers (as in the audited `WholeTailStatement`, `EuclidMacro.Statement`, `EuclidBulk.Statement`
and the frozen `th_whole_DRAFT`):
* `P = GibbsLaw (ReferenceLaw V 1) s (s b β) 0`: density `∝ exp(−(β/N)∑_{i<j} b|xᵢ−xⱼ|^{-s}
  − ∑ V(xᵢ))` (Tablet pair term `(coupling/N)∑_{i<j}|z|^{-s}/s`), source L2904–L2906.
* `u = (d+s)/2` (L2910); caps `k(r) = max(M, ⌈KNr^u⌉)` and the dyadic grid `bulkCap`,
  `cellCount` of `EuclidBulk.Statement` (L2911–L2913); `G_N = bulkGood` (L2256).
* `F(r)`, `r = 2^{-j}`: a violation at side `r` and compliance on all coarser levels (L2913–L2914),
  for retained sides `h_N ≤ r ≤ 1`, i.e. `N^{-1/s} ≤ 2^{-j}`, `j ≥ 0` (L2911–L2912).
* `A = a⁻¹ log(N⁻¹∑ᵢ e^{a⟨xᵢ⟩})` (L2915–L2918), written with `softmaxNorm`/`radii` of
  `prop:whole-tail`.
* `ν_N = f_N² P_N` as the measure `P.withDensity (f²)` (L3343).
* sequences "`N → ∞`" are strictly increasing particle numbers `N k`; tests are smooth and
  compactly supported (L82), normalized `E[f²] = 1`, `ℰ(f) → 0` (L2938, L3334).
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.WholeMain

open RieszPoincare.Providers.EuclidBulk
open RieszPoincare.WholeTail

variable {d : ℕ}

/-! ### Carriers -/

/-- The whole-space Gibbs law of `th:whole` (frozen coupling form `s * b * β`). -/
noncomputable abbrev wholeLaw (d N : ℕ) (s b β : ℝ) (V : OneParticle d → ℝ) :
    Measure (ParticleConfig d N) :=
  GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (s * b * β) 0

/-- The parameter range of `th:whole` (L178–L184, standing L1912, kernel L65). -/
def WholeParams (d : ℕ) (s b lam Lam C₀ : ℝ) : Prop :=
  2 ≤ d ∧ (d : ℝ) - 2 < s ∧ s < d ∧ 0 < b ∧ 0 < lam ∧ 0 < Lam ∧ 0 ≤ C₀

/-- Smooth wells of `th:whole`, centred at the origin (`eq:wellassumptions`, L180–L184, for
smooth `V`; the class of `sec:closeeu` L3332, L3370–L3373 and of `pr:macroeu` L2524–L2525). -/
def SmoothWellClass (d : ℕ) (lam Lam C₀ : ℝ) (V : OneParticle d → ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧ (∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2) ∧
    (∀ x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient V x⟫)

/-- The standing well hypotheses of `sec:Rlocal` (L2906–L2909): `V` smooth, `D²V ≤ ΛI`,
`|∇V(x)| ≤ Λ⟨x⟩`. -/
def RlocalWell (d : ℕ) (Lam : ℝ) (V : OneParticle d → ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧ (∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2) ∧
    (∀ x, ‖gradient V x‖ ≤ Lam * bracket x)

/-- `u = (d+s)/2` (L2910, L3345). -/
noncomputable def wholeU (d : ℕ) (s : ℝ) : ℝ := ((d : ℝ) + s) / 2

/-- `A(X) = a⁻¹ log(N⁻¹ ∑ᵢ e^{a⟨xᵢ⟩})` (L2915–L2918). -/
noncomputable def logMax {N : ℕ} (a : ℝ) (X : ParticleConfig d N) : ℝ :=
  a⁻¹ * Real.log (softmaxNorm a (radii X) / N)

/-- The level `j` (side `2^{-j}`) is retained: `N^{-1/s} ≤ 2^{-j}` (L2911–L2912, L2255). -/
def Retained (s : ℝ) (N j : ℕ) : Prop := (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ j)⁻¹

/-- `F(2^{-j})`: a violation of the cap at side `2^{-j}` and compliance on all coarser levels
(L2913–L2914). -/
def FirstViolation {N : ℕ} (K u : ℝ) (M j : ℕ) (X : ParticleConfig d N) : Prop :=
  (∃ κ : Fin d → ℤ, bulkCap K u M N j < cellCount j κ X) ∧
    ∀ j' < j, ∀ κ : Fin d → ℤ, cellCount j' κ X ≤ bulkCap K u M N j'

/-- `Ω_N^N`: all particles in `(-R_N, R_N)^d` (L2255). -/
def inBox (d N : ℕ) : Set (ParticleConfig d N) :=
  {X | ∀ i, ParticlePosition X i ∈ openCube d (bulkRadius N)}

/-- `ν = f² P` (L3343). -/
noncomputable def testMeasure {N : ℕ} (P : Measure (ParticleConfig d N))
    (f : ParticleConfig d N → ℝ) : Measure (ParticleConfig d N) :=
  P.withDensity fun X => ENNReal.ofReal (f X ^ 2)

/-- Relabeling `X ↦ X ∘ σ` of a configuration. -/
noncomputable def relabel {N : ℕ} (σ : Equiv.Perm (Fin N)) (X : ParticleConfig d N) :
    ParticleConfig d N :=
  WithLp.toLp 2 fun p : Fin N × Fin d => X (σ p.1, p.2)

/-- A test symmetric in all labels (L3338, L3304). -/
def SymmetricTest {N : ℕ} (f : ParticleConfig d N → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (X : ParticleConfig d N), f (relabel σ X) = f X

/-- The configuration with every particle at `x₀`. -/
noncomputable def shiftConfig (N : ℕ) (x₀ : OneParticle d) : ParticleConfig d N :=
  WithLp.toLp 2 fun p : Fin N × Fin d => x₀ p.2

/-- A sequence of normalized tests along `N → ∞` (L2938, L3334, L3338–L3340): `N k` strictly
increasing, `β_k ∈ [0,B]`, smooth compactly supported tests with `E_{P_k}[f_k²] = 1` and
`ℰ_{P_k}(f_k) → 0`, where `P_k = wholeLaw … (N k) … (βs k) (Vs k)`. Well hypotheses are stated
separately by each consumer. -/
def NormalizedTestSeq (d : ℕ) (s b B : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ)
    (Vs : ℕ → OneParticle d → ℝ) (g : ∀ k, ParticleConfig d (N k) → ℝ) : Prop :=
  StrictMono N ∧ (∀ k, 2 ≤ N k) ∧ (∀ k, 0 ≤ βs k ∧ βs k ≤ B) ∧
    (∀ k, ContDiff ℝ ∞ (g k) ∧ HasCompactSupport (g k)) ∧
    (∀ k, ∫ X, g k X ^ 2 ∂wholeLaw d (N k) s b (βs k) (Vs k) = 1) ∧
    Tendsto (fun k => PhysicalEnergy (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)) atTop (𝓝 0)

/-- `{A ≤ T} ∩ ⋃_{r > r₀} F(r)` (fixed scales, L3357–L3363). -/
def fixedScaleEvent (s K u : ℝ) (M N : ℕ) (a T r₀ : ℝ) : Set (ParticleConfig d N) :=
  {X | logMax a X ≤ T ∧
    ∃ j : ℕ, Retained s N j ∧ r₀ < ((2 : ℝ) ^ j)⁻¹ ∧ FirstViolation K u M j X}

/-- `{A ≤ T} ∩ ⋃_{N^{-η} ≤ r ≤ r₀} F(r)` (intermediate scales, `eq:Rmeso` L2939–L2945). -/
def mesoEvent (s K u : ℝ) (M N : ℕ) (a T η r₀ : ℝ) : Set (ParticleConfig d N) :=
  {X | logMax a X ≤ T ∧
    ∃ j : ℕ, Retained s N j ∧ (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹ ∧ ((2 : ℝ) ^ j)⁻¹ ≤ r₀ ∧
      FirstViolation K u M j X}

/-- `{A ≤ T} ∩ ⋃_{h_N ≤ r ≤ N^{-η}} F(r)` (microscopic scales, L3308–L3329). -/
def microEvent (s K u : ℝ) (M N : ℕ) (a T η : ℝ) : Set (ParticleConfig d N) :=
  {X | logMax a X ≤ T ∧
    ∃ j : ℕ, Retained s N j ∧ ((2 : ℝ) ^ j)⁻¹ ≤ (N : ℝ) ^ (-η) ∧ FirstViolation K u M j X}

/-- The smooth-well inequality with constant `C` over the normalized class (`V(0) = 0`). -/
def SmoothWellIneq (d : ℕ) (s b B lam Lam C₀ C : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V → V 0 = 0 →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    LawVariance (wholeLaw d N s b β V) f ≤ C * PhysicalEnergy (wholeLaw d N s b β V) f

/-! ### §4.5 `sec:closeeu` -/

/-- **`sec:closeeu#smooth-well-application`** (L3332–L3368): the labeled inequality for smooth
wells in the class of `th:whole` (centred), with `C` depending only on `d,s,b,B,λ,Λ,C₀`.
(Derived in `Assembly.lean` from the parts below; recorded here as the node statement.) -/
def SmoothWellApplicationStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ : ℝ), WholeParams d s b lam Lam C₀ →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    LawVariance (wholeLaw d N s b β V) f ≤ C * PhysicalEnergy (wholeLaw d N s b β V) f

/-- **`sec:closeeu#failing-test-reduction`** (L3332–L3343). For caps above the bulk thresholds,
if the smooth-well inequality fails for every constant, then (bounded `N` being excluded) there
are `N k → ∞`, `β_k ∈ [0,B]`, normalized smooth wells and symmetric nonnegative smooth compact
tests with `E[f²] = 1`, `ℰ(f) → 0` and `E[f² 1_{G_N}] → 0`.  (Consumes `pr:euclidean-bulk`,
`#bounded-n-exclusion`, `#well-reference-hypotheses`, the centering/square-symmetrization
calculation and core closure.) -/
def FailingTestReductionStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ : ℝ), WholeParams d s b lam Lam C₀ →
  ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
    (¬ ∃ C : ℝ, 0 ≤ C ∧ SmoothWellIneq d s b B lam Lam C₀ C) →
    ∃ (N : ℕ → ℕ) (βs : ℕ → ℝ) (Vs : ℕ → OneParticle d → ℝ)
      (g : ∀ k, ParticleConfig d (N k) → ℝ),
      NormalizedTestSeq d s b B N βs Vs g ∧
      (∀ k, SmoothWellClass d lam Lam C₀ (Vs k) ∧ Vs k 0 = 0) ∧
      (∀ k, SymmetricTest (g k) ∧ ∀ X, 0 ≤ g k X) ∧
      Tendsto (fun k => testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)
        (bulkGood d s K (wholeU d s) M (N k))) atTop (𝓝 0)

/-- **`sec:closeeu#confinement-tail-under-nu`** (L3351–L3356): with the `a > 0` of
`prop:whole-tail`, `ν_N(A > T) ≤ C/T` for large `N`, and `ν_N((Ω_N^N)^c) → 0`. -/
def ConfinementTailStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ : ℝ), WholeParams d s b lam Lam C₀ →
  ∃ a C : ℝ, 0 < a ∧
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (Vs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    NormalizedTestSeq d s b B N βs Vs g →
    (∀ k, SmoothWellClass d lam Lam C₀ (Vs k) ∧ Vs k 0 = 0) →
    (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop,
      testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k) {X | T < logMax a X} ≤
        ENNReal.ofReal (C / T)) ∧
    Tendsto (fun k => testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)
      (inBox d (N k))ᶜ) atTop (𝓝 0)

/-- **`sec:closeeu#fixed-scale-exclusion`** (L3357–L3363): for `K` strictly above the common
density bound of `pr:macroeu`, `ν_N(F(r) ∩ {A ≤ T} for some r > r₀) → 0`.  (Consumes
`pr:macroeu`, with the Arzelà–Ascoli extraction, centring and `V_N − V_N(0)` shift.) -/
def FixedScaleExclusionStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ : ℝ), WholeParams d s b lam Lam C₀ →
  ∃ Kρ : ℝ, ∀ K : ℝ, Kρ < K → ∀ M : ℕ, ∀ a : ℝ, 0 < a → ∀ T r₀ : ℝ, 0 < r₀ →
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (Vs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    NormalizedTestSeq d s b B N βs Vs g →
    (∀ k, SmoothWellClass d lam Lam C₀ (Vs k) ∧ Vs k 0 = 0) →
    Tendsto (fun k => testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)
      (fixedScaleEvent s K (wholeU d s) M (N k) a T r₀)) atTop (𝓝 0)

/-- **`sec:closeeu#mollified-wells`** (L3370–L3385), centre `x₀`: a locally Lipschitz `V` with
`D²V ≤ ΛI` in distributions and `(x−x₀)·∇V ≥ λ|x−x₀|² − C₀` a.e. is the locally uniform limit of
smooth wells `V_ε` (mollifications) which, translated to `x₀`, lie in the class with constants
`λ/2, Λ, C'`, `C'` depending only on `d, λ, Λ, C₀`. -/
def MollifiedWellsStmt : Prop :=
  ∀ (d : ℕ) (lam Lam C₀ : ℝ), 0 < lam → 0 < Lam → 0 ≤ C₀ →
  ∃ C' : ℝ, 0 ≤ C' ∧
  ∀ V : OneParticle d → ℝ, LocallyLipschitz V → ∀ x₀ : OneParticle d,
    (∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∀ ξ : OneParticle d,
      ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) →
    (∀ᵐ x, lam * ‖x - x₀‖ ^ 2 - C₀ ≤ inner ℝ (x - x₀) (gradient V x)) →
    ∃ Vs : ℕ → OneParticle d → ℝ,
      (∀ k, SmoothWellClass d (lam / 2) Lam C' (fun y => Vs k (y + x₀))) ∧
      TendstoLocallyUniformly Vs V atTop

/-- **`sec:closeeu#smooth-to-rough-limit`** (L3386–L3390): at fixed `N, β`, if continuous wells
`V_k → V` locally uniformly with a common Gaussian envelope `V_k(x) ≥ c|x|² − C₁` (so the
normalized densities have a common Gaussian majorant), then the inequality with a common
constant `C` for compact smooth tests passes to `V` (dominated convergence; the interaction
weight is at most one and the limiting partition function is positive). -/
def SmoothToRoughLimitStmt : Prop :=
  ∀ (d N : ℕ) (s b β C : ℝ), 2 ≤ d → 2 ≤ N → 0 < s → s < d → 0 < b → 0 ≤ β →
  ∀ (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ),
    (∀ k, Continuous (Vs k)) → TendstoLocallyUniformly Vs V atTop →
    (∃ c C₁ : ℝ, 0 < c ∧ ∀ k x, c * ‖x‖ ^ 2 - C₁ ≤ Vs k x) →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ k, LawVariance (wholeLaw d N s b β (Vs k)) f ≤
      C * PhysicalEnergy (wholeLaw d N s b β (Vs k)) f) →
    LawVariance (wholeLaw d N s b β V) f ≤ C * PhysicalEnergy (wholeLaw d N s b β V) f

/--
inequality is translation invariant.  Translating the well by `x₀` and the test by the
configuration `(x₀,…,x₀)` leaves variance and energy unchanged. -/
def WholeLawTranslationStmt : Prop :=
  ∀ (d N : ℕ) (s b β : ℝ) (V : OneParticle d → ℝ) (x₀ : OneParticle d)
    (f : ParticleConfig d N → ℝ), Continuous V → ContDiff ℝ ∞ f → HasCompactSupport f →
    LawVariance (wholeLaw d N s b β (fun y => V (y + x₀))) (fun Y => f (Y + shiftConfig N x₀)) =
        LawVariance (wholeLaw d N s b β V) f ∧
      PhysicalEnergy (wholeLaw d N s b β (fun y => V (y + x₀)))
          (fun Y => f (Y + shiftConfig N x₀)) =
        PhysicalEnergy (wholeLaw d N s b β V) f

/-! ### §4.4 `sec:Rlocal` -/

/-- **`eq:Rmeso`** (L2936–L2945, proof L2946–L3200): for fixed `T`, `0 < η < 1/u`, caps with
`K > 1`, and normalized tests along `N → ∞` (wells and `β` varying within the bounds),
`lim_{r₀↓0} limsup_N ν_N({A ≤ T} ∩ ⋃_{N^{-η} ≤ r ≤ r₀} F(r)) = 0`. -/
def RmesoStmt : Prop :=
  ∀ (d : ℕ) (s b B Lam : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d → 0 < b → 0 < Lam →
  ∀ K : ℝ, 1 < K → ∀ M : ℕ, ∀ a : ℝ, 0 < a → ∀ T η : ℝ, 0 < η → η < 1 / wholeU d s →
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (Vs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    NormalizedTestSeq d s b B N βs Vs g → (∀ k, RlocalWell d Lam (Vs k)) →
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ k in atTop,
    testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)
      (mesoEvent s K (wholeU d s) M (N k) a T η r₀) ≤ ENNReal.ofReal ε

/-- **`sec:Rlocal#micro-exclusion`** (L3208–L3329): with `D = 2s+3` and
`D/((D+1)u−s) < η < 1/u`, for all sufficiently large `M` (`(1−α)(d−u)M > d`), every `K > 1`, and
symmetric normalized tests along `N → ∞`, `ν_N({A ≤ T} ∩ ⋃_{h_N ≤ r ≤ N^{-η}} F(r)) → 0`. -/
def MicroExclusionStmt : Prop :=
  ∀ (d : ℕ) (s b B Lam : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d → 0 < b → 0 < Lam →
  ∀ η : ℝ, (2 * s + 3) / ((2 * s + 4) * wholeU d s - s) < η → η < 1 / wholeU d s →
  ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∀ K : ℝ, 1 < K → ∀ a : ℝ, 0 < a → ∀ T : ℝ,
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (Vs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    NormalizedTestSeq d s b B N βs Vs g → (∀ k, RlocalWell d Lam (Vs k)) →
    (∀ k, SymmetricTest (g k)) →
    Tendsto (fun k => testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)
      (microEvent s K (wholeU d s) M (N k) a T η)) atTop (𝓝 0)

end RieszPoincare.Providers.WholeMain
