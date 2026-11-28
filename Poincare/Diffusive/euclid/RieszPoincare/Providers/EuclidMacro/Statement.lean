import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.PhysicalEnergy
import Tablet.ParticlePosition
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Source reading of `pr:macroeu` (as a `Prop`, not a theorem)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.3b
`sec:macroeu`, setup paragraph L2521–L2526, proposition L2528–L2539 (proof L2540–L2901);
section standing data L1912 (`d ≥ 2`, `d−2 < s < d`, `0 ≤ β ≤ B`), the Euclidean kernel
L65 (`g(z) = b_{d,s}|z|^{-s}`, `b_{d,s} > 0`), the Gibbs law L2020–L2022, the test class
L82 (smooth compactly supported tests in Euclidean space), and the well hypotheses of
`th:whole` L180–L184 (`eq:wellassumptions`).

Reading recorded for audit:
* Carriers as in `WholeTailStatement.lean` and the frozen `th_whole_DRAFT`:
  `P = GibbsLaw (ReferenceLaw V 1) s (β b s) 0` has density `∝ exp(−(β/N)∑_{i<j} b|xᵢ−xⱼ|^{-s}
  − ∑ V(xᵢ))` (the Tablet pair term is `(coupling/N)∑_{i<j}|z|^{-s}/s`).
* "smooth wells with the common bounds of Theorem th:whole": `V_N ∈ C^∞` with
  `D²V_N ≤ ΛI` and `x·∇V_N(x) ≥ λ|x|² − C₀` (eq:wellassumptions) for FIXED `λ, Λ > 0`,
  `C₀ ≥ 0`, translation normalised to the origin (the source subtracts `V(0)` at the centre,
  L1931, and normalises `V_N(0) = 0`, L2525).
* "after extraction": the extracted particle numbers are `N k` with `N` strictly increasing;
  along it `β_N → β` and `V_N → V` locally uniformly (L2523–L2525). These are premises.
* tests `f_N`: smooth, compactly supported (L82), `E_{P_N}[f_N²] = 1`, `𝓔_{P_N}(f_N) → 0`.
* `ν_N = f_N² P_N`; `μ_N = N^{-1}∑ δ_{xᵢ}`; `q = Z_V^{-1} e^{-V}`.
* "converges in probability in the weak topology to `ρ dx`": for every bounded continuous
  `φ` and `ε > 0`, `ν_N(|⟨μ_N, φ⟩ − ∫ φ ρ| > ε) → 0`. Since the limit is deterministic and
  basic weak neighbourhoods are finite intersections of such sets, this is equivalent to
  `ν_N(μ_N ∉ U) → 0` for every weak neighbourhood `U` of `ρ dx`.
* `ρ` is a probability density, with the fixed-point equation and the explicit bound
  `ρ ≤ e^{B‖g*q‖_∞} q` stated pointwise.  The convolutions are stated together with
  their (per-point) integrability, so the Bochner integrals are the genuine values.
  `g*q ≥ 0`, so `‖g*q‖_∞` is the supremum `⨆ x, (g*q)(x)` (stated with `BddAbove`).
* "In particular the limiting density has an upper bound depending only on the data of
  Theorem th:whole" (L2537–L2538; consumed at L3347–L3348): `∃ K` placed after
  `d,s,b,B,λ,Λ,C₀` and before the sequence data, with `ρ ≤ K`.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.EuclidMacro

variable {d : ℕ}

/-- The Euclidean Riesz kernel `g(z) = b|z|^{-s}` (source L65). -/
noncomputable def rieszG (s b : ℝ) (z : OneParticle d) : ℝ := b * ‖z‖ ^ (-s)

/-- The convolution `(g*ρ)(x) = ∫ g(x−y) ρ(y) dy`. -/
noncomputable def rieszConv (s b : ℝ) (ρ : OneParticle d → ℝ) (x : OneParticle d) : ℝ :=
  ∫ y, rieszG s b (x - y) * ρ y

/-- The reference density `q = Z_V^{-1} e^{-V}`, `Z_V = ∫ e^{-V}`. -/
noncomputable def refDensity (V : OneParticle d → ℝ) (x : OneParticle d) : ℝ :=
  (∫ y, Real.exp (-V y))⁻¹ * Real.exp (-V x)

/-- The whole-space Gibbs law `P_N` with coupling `β`, kernel `b|z|^{-s}` and well `V`
(density `∝ exp(−(β/N)∑_{i<j} b|xᵢ−xⱼ|^{-s} − ∑ V(xᵢ))`). -/
noncomputable def macroLaw (d N : ℕ) (s b β : ℝ) (V : OneParticle d → ℝ) :
    Measure (ParticleConfig d N) :=
  GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0

/-- `⟨μ_N, φ⟩ = N^{-1}∑ᵢ φ(xᵢ)` for the empirical measure `μ_N = N^{-1}∑ᵢ δ_{xᵢ}`. -/
noncomputable def empiricalPairing {N : ℕ} (X : ParticleConfig d N)
    (φ : OneParticle d → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, φ (ParticlePosition X i)

/-- **Source reading of `pr:macroeu`** (L2521–L2539). -/
def MacroEuStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ : ℝ),
    2 ≤ d → (d : ℝ) - 2 < s → s < d → 0 < b → 0 < lam → 0 < Lam → 0 ≤ C₀ →
  ∃ K : ℝ,
  ∀ (N : ℕ → ℕ), StrictMono N →
  ∀ (βs : ℕ → ℝ) (β : ℝ), (∀ k, 0 ≤ βs k ∧ βs k ≤ B) → Tendsto βs atTop (𝓝 β) →
  ∀ (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ),
    (∀ k, ContDiff ℝ ∞ (Vs k)) →
    (∀ k x u, fderiv ℝ (fderiv ℝ (Vs k)) x u u ≤ Lam * ‖u‖ ^ 2) →
    (∀ k x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient (Vs k) x⟫) →
    (∀ k, Vs k 0 = 0) →
    TendstoLocallyUniformly Vs V atTop →
  ∀ (f : ∀ k, ParticleConfig d (N k) → ℝ),
    (∀ k, ContDiff ℝ ∞ (f k)) → (∀ k, HasCompactSupport (f k)) →
    (∀ k, ∫ X, f k X ^ 2 ∂(macroLaw d (N k) s b (βs k) (Vs k)) = 1) →
    Tendsto (fun k => PhysicalEnergy (macroLaw d (N k) s b (βs k) (Vs k)) (f k))
      atTop (𝓝 0) →
  ∃ ρ : OneParticle d → ℝ,
    -- `ρ` is a probability density
    Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ ∫ x, ρ x = 1 ∧
    -- `Z_V` is a genuine integral
    Integrable (fun x => Real.exp (-V x)) ∧
    -- `g*ρ` is a genuine integral at every point
    (∀ x, Integrable (fun y => rieszG s b (x - y) * ρ y)) ∧
    -- fixed-point equation `ρ = q e^{-β g*ρ} / ∫ q e^{-β g*ρ}`
    (∀ x, ρ x = refDensity V x * Real.exp (-β * rieszConv s b ρ x) /
        ∫ y, refDensity V y * Real.exp (-β * rieszConv s b ρ y)) ∧
    -- `g*q` is a genuine, bounded function, and `ρ ≤ e^{B‖g*q‖_∞} q`
    (∀ x, Integrable (fun y => rieszG s b (x - y) * refDensity V y)) ∧
    BddAbove (Set.range (rieszConv s b (refDensity V))) ∧
    (∀ x, ρ x ≤ Real.exp (B * ⨆ z, rieszConv s b (refDensity V) z) * refDensity V x) ∧
    -- upper bound depending only on the data of `th:whole`
    (∀ x, ρ x ≤ K) ∧
    -- `μ_N → ρ dx` in probability under `ν_N = f_N² P_N`, in the weak topology
    (∀ (φ : BoundedContinuousFunction (OneParticle d) ℝ) (ε : ℝ), 0 < ε →
      Tendsto (fun k =>
        ((macroLaw d (N k) s b (βs k) (Vs k)).withDensity
            (fun X => ENNReal.ofReal (f k X ^ 2)))
          {X | ε < |empiricalPairing X φ - ∫ x, φ x * ρ x|})
        atTop (𝓝 0))

end RieszPoincare.EuclidMacro
