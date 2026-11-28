import RieszPoincare.Providers.EuclidBulk.Statement
import RieszPoincare.Providers.WholeMain.Interfaces
import Tablet.LawVariance

set_option autoImplicit false

/-!
# Interfaces for the `thm:boundedprofile` chain (§4.7 `sec:Rbounded`)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`.
Statement of `thm:boundedprofile` L203–L218 (with the remarks L219–L221); proof §4.7
`sec:Rbounded` L3666–L4172.  Graph: `depgraph/DEPGRAPH.md`, nodes `thm:boundedprofile`,
`thm:boundedprofile#*`.

Every `…Stmt` below is a `Prop` (not a theorem): one per substantive node of the chain.
`Assembly.lean` proves the frozen `thm_boundedprofile_DRAFT` type from these `Prop`s.

Carriers (as in the frozen `thm_boundedprofile_DRAFT` and the audited `th:whole` interfaces):
* `q = e^b dx` is `bpRef b = ReferenceLaw (-b) 1` (density `e^{b}/∫e^{b}`; under the class
  `∫ e^b = 1`);
* `P = bpLaw d N s bds β b = GibbsLaw (bpRef b) s (s bds β) 0`: pair energy
  `(β/N) ∑_{i<j} bds |xᵢ−xⱼ|^{-s}` (Tablet pair term `(coupling/N)∑_{i<j}|z|^{-s}/s`);
* the two regularity alternatives of L206–L211 are copied verbatim from the frozen statement
  (`HessLowerAlt`: `D²b ≥ −κI` in distributions; `ModulusAlt`: `0 ≤ α ≤ 1`, `s+1−α < d`,
  `[∇b]_{C^{0,α}} ≤ L` if `α > 0`);
* `C_P(q dx) ≤ C₁` is `OneBodyPI C₁ b` (smooth compactly supported tests, L82);
* the bulk grid, caps `k(r) = max(M, ⌈KNr^u⌉)`, `u = (d+s)/2`, first violations `F(r)` and
  `ν_N = f_N² P_N` are those of `EuclidBulk.Statement` / `WholeMain.Interfaces`; on all of
  space the admissibility event is `𝒜_N` alone (`admissible`, L3683–L3710: no box `Ω_N`).
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.BoundedProfile

open RieszPoincare.Providers.EuclidBulk
open RieszPoincare.Providers.WholeMain (testMeasure SymmetricTest Retained FirstViolation wholeU)

variable {d : ℕ}

/-! ### Carriers -/

/-- The reference law `q dx`, `q = e^b` (frozen `ReferenceLaw (fun x => -b x) (fun _ => 1)`). -/
noncomputable abbrev bpRef (b : OneParticle d → ℝ) : Measure (OneParticle d) :=
  ReferenceLaw (fun x => -b x) (fun _ => 1)

/-- The Gibbs law of `thm:boundedprofile` (frozen coupling form `s * bds * β`). -/
noncomputable abbrev bpLaw (d N : ℕ) (s bds β : ℝ) (b : OneParticle d → ℝ) :
    Measure (ParticleConfig d N) :=
  GibbsLaw (N := N) (bpRef b) s (s * bds * β) 0

/-- The standing parameter range (L203–L204 with L63): `d ≥ 2`, `d−2 < s < d`, `b_{d,s} > 0`. -/
def BPParams (d : ℕ) (s bds : ℝ) : Prop :=
  2 ≤ d ∧ (d : ℝ) - 2 < s ∧ s < d ∧ 0 < bds

/-- Alternative (1) (L207): `D²b ≥ −κI` in distributions (frozen encoding, verbatim). -/
def HessLowerAlt (κ : ℝ) (b : OneParticle d → ℝ) : Prop :=
  ∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
    ∀ ξ : OneParticle d,
    -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, b x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ

/-- Alternative (2) (L208–L210): `0 ≤ α ≤ 1`, `s+1−α < d`, and `[∇b]_{C^{0,α}} ≤ L` if
`α > 0` (frozen encoding, verbatim). -/
def ModulusAlt (s L α : ℝ) (b : OneParticle d → ℝ) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
    (0 < α → Differentiable ℝ b ∧
      ∀ x y, ‖fderiv ℝ b x - fderiv ℝ b y‖ ≤ L * ‖x - y‖ ^ α)

/-- The class of `thm:boundedprofile` (L204–L211): `q = e^b` a probability density, `b`
globally `L`-Lipschitz, and alternative (1) with `κ` or (2) with `α`. -/
def BPClass (s L κ α : ℝ) (b : OneParticle d → ℝ) : Prop :=
  0 ≤ L ∧ LipschitzWith L.toNNReal b ∧ ∫ x, Real.exp (b x) = 1 ∧
    (HessLowerAlt κ b ∨ ModulusAlt s L α b)

/-- `C_P(q dx) ≤ C₁` (L212), tested on smooth compactly supported functions. -/
def OneBodyPI (C₁ : ℝ) (b : OneParticle d → ℝ) : Prop :=
  ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
    LawVariance (bpRef b) h ≤ C₁ * ∫ x, ‖gradient h x‖ ^ 2 ∂(bpRef b)

/-- The smooth class of the reduced problem (L3676: "We first treat smooth `b`"). -/
def SmoothBPClass (s L κ α C₁ : ℝ) (b : OneParticle d → ℝ) : Prop :=
  ContDiff ℝ ∞ b ∧ BPClass s L κ α b ∧ OneBodyPI C₁ b

/-- The labeled inequality with constant `C` over the smooth class. -/
def BPIneq (d : ℕ) (s bds B L C₁ κ α C : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    LawVariance (bpLaw d N s bds β b) f ≤ C * PhysicalEnergy (bpLaw d N s bds β b) f

/-- `𝒜_N`: admissibility on all of space (L3683–L3710; caps of L2256, no box). -/
def admissible (d : ℕ) (s K u : ℝ) (M N : ℕ) : Set (ParticleConfig d N) :=
  {X | BulkAdmissible s K u M N X}

/-- Failing tests along `N → ∞` in the smooth class (L3755–L3761): `N k` strictly increasing,
`β_k ∈ [0,B]`, `b_k` in the smooth class, smooth compactly supported symmetric tests with
`E[f²] = 1` and `ℰ(f) → 0`. -/
def BPTestSeq (d : ℕ) (s bds B L C₁ κ α : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ)
    (bs : ℕ → OneParticle d → ℝ) (g : ∀ k, ParticleConfig d (N k) → ℝ) : Prop :=
  StrictMono N ∧ (∀ k, 2 ≤ N k) ∧ (∀ k, 0 ≤ βs k ∧ βs k ≤ B) ∧
    (∀ k, SmoothBPClass s L κ α C₁ (bs k)) ∧
    (∀ k, ContDiff ℝ ∞ (g k) ∧ HasCompactSupport (g k)) ∧ (∀ k, SymmetricTest (g k)) ∧
    (∀ k, ∫ X, g k X ^ 2 ∂bpLaw d (N k) s bds (βs k) (bs k) = 1) ∧
    Tendsto (fun k => PhysicalEnergy (bpLaw d (N k) s bds (βs k) (bs k)) (g k)) atTop (𝓝 0)

/-- `⋃_{r > r₀} F(r)` (fixed levels, L4005–L4030, L4163–L4164). -/
def fixedLevelEvent (s K u : ℝ) (M N : ℕ) (r₀ : ℝ) : Set (ParticleConfig d N) :=
  {X | ∃ j : ℕ, Retained s N j ∧ r₀ < ((2 : ℝ) ^ j)⁻¹ ∧ FirstViolation K u M j X}

/-- `⋃_{N^{-η} ≤ r ≤ r₀} F(r)` (intermediate levels, L4088–L4128). -/
def mesoLevelEvent (s K u : ℝ) (M N : ℕ) (η r₀ : ℝ) : Set (ParticleConfig d N) :=
  {X | ∃ j : ℕ, Retained s N j ∧ (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹ ∧ ((2 : ℝ) ^ j)⁻¹ ≤ r₀ ∧
    FirstViolation K u M j X}

/-- `⋃_{h_N ≤ r ≤ N^{-η}} F(r)` (microscopic levels, L4130–L4161). -/
def microLevelEvent (s K u : ℝ) (M N : ℕ) (η : ℝ) : Set (ParticleConfig d N) :=
  {X | ∃ j : ℕ, Retained s N j ∧ ((2 : ℝ) ^ j)⁻¹ ≤ (N : ℝ) ^ (-η) ∧ FirstViolation K u M j X}

/-! ### Top-level nodes -/

/-- Sufficiency half of **`thm:boundedprofile`** (L203–L215), for general Lipschitz `b`. -/
def SufficiencyStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ b : OneParticle d → ℝ, BPClass s L κ α b → OneBodyPI C₁ b →
    ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      LawVariance (bpLaw d N s bds β b) f ≤ C * PhysicalEnergy (bpLaw d N s bds β b) f

/-- **`thm:boundedprofile#sufficiency-smooth`** (L3676, L4161–L4169): sufficiency for smooth
`b`, with `C` depending only on `d, s, b_{d,s}, B, L, C₁, κ, α`. (Derived in `Assembly.lean`
from the nodes below.) -/
def SufficiencySmoothStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∃ C : ℝ, 0 ≤ C ∧ BPIneq d s bds B L C₁ κ α C

/-- **`thm:boundedprofile#mollify-reference`** (L3676–L3681): the general sufficiency follows from
the smooth case (mollification of `b`, bounded density comparison at fixed `N, β`, closure). -/
def MollifyReferenceStmt : Prop :=
  SufficiencySmoothStmt → SufficiencyStmt

/-- **`thm:boundedprofile#converse`** (L214–L218, L219–L221, L4170–L4171): if `C_P(q dx) = ∞`
then `C_P(ℙ) = ∞` for each `N ≥ 2` and each finite `β ≥ 0`. -/
def ConverseStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ L κ α : ℝ, ∀ b : OneParticle d → ℝ, BPClass s L κ α b →
    (¬ ∃ C₁ : ℝ, OneBodyPI C₁ b) →
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
      ¬ ∃ C : ℝ, ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        LawVariance (bpLaw d N s bds β b) f ≤ C * PhysicalEnergy (bpLaw d N s bds β b) f

/-! ### Nodes of the smooth sufficiency proof (L3683–L4169) -/

/-- **`thm:boundedprofile#whole-space-bulk`** (L3683–L3710, with
`#whole-space-cap-probability` L3689–L3699 and `#density-sup-bound`): `pr:euclidean-bulk` with
`Ω = ℝ^d`, `σ = q dx`, `u = (d+s)/2`.  For all sufficiently large caps `K, M`,
`P(𝒜_N^c) = o(1)` uniformly in `β ∈ [0,B]` and the class, and the centered bulk inequality
`∫_{𝒜_N} |f − E_P[f | 𝒜_N]|² dP ≤ C ℰ_P(f)` holds for smooth compactly supported tests. -/
def WholeSpaceBulkStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
        (bpLaw d N s bds β b).real (admissible d s K (wholeU d s) M N)ᶜ ≤ ε) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
      ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∫ X in admissible d s K (wholeU d s) M N,
            (f X - (∫ Y in admissible d s K (wholeU d s) M N, f Y ∂bpLaw d N s bds β b) /
              (bpLaw d N s bds β b).real (admissible d s K (wholeU d s) M N)) ^ 2
            ∂bpLaw d N s bds β b ≤
          C * PhysicalEnergy (bpLaw d N s bds β b) f

/-- **`thm:boundedprofile#fixed-n-gap`** (L3712–L3753, with `#heat-bath-minorization`): at each
fixed `N = n ≥ 2` the full labeled inequality holds with a constant uniform over `β ∈ [0,B]`
and the class. -/
def FixedNGapStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 ≤ C ∧
    ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
    ∀ f : ParticleConfig d n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      LawVariance (bpLaw d n s bds β b) f ≤ C * PhysicalEnergy (bpLaw d n s bds β b) f

/-- **`thm:boundedprofile#failing-test-reduction`** (L3755–L3761): for caps above the bulk
thresholds, if the smooth-class inequality fails for every constant, there are `N k → ∞`,
`β_k ∈ [0,B]`, `b_k` in the smooth class and symmetric nonnegative smooth compactly supported
tests with `E[f²] = 1`, `ℰ(f) → 0` and `ν_N(𝒜_N) → 0`.  (Consumes `#whole-space-bulk`,
`#fixed-n-gap`, the centering calculation, square symmetrization and core closure.) -/
def BPFailingTestReductionStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
    (¬ ∃ C : ℝ, 0 ≤ C ∧ BPIneq d s bds B L C₁ κ α C) →
    ∃ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
      (g : ∀ k, ParticleConfig d (N k) → ℝ),
      BPTestSeq d s bds B L C₁ κ α N βs bs g ∧ (∀ k X, 0 ≤ g k X) ∧
      Tendsto (fun k => testMeasure (bpLaw d (N k) s bds (βs k) (bs k)) (g k)
        (admissible d s K (wholeU d s) M (N k))) atTop (𝓝 0)

/-- **`thm:boundedprofile#fixed-level-exclusion`** (L3763–L4030, with
`#tagged-profile-compactness`, `#shear-moment-bounds`, `#profile-energy-bound`,
`#tagged-first-order-equation`, `#limit-density-bound`): for `K` above `C_*|B_1|d^{d/2}`,
`ν_N(F(r)) → 0` for every level `r > r₀`, observed from a tag. -/
def BPFixedLevelExclusionStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∃ Kρ : ℝ, ∀ K : ℝ, Kρ < K → ∀ M : ℕ, ∀ r₀ : ℝ, 0 < r₀ →
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    BPTestSeq d s bds B L C₁ κ α N βs bs g →
    Tendsto (fun k => testMeasure (bpLaw d (N k) s bds (βs k) (bs k)) (g k)
      (fixedLevelEvent s K (wholeU d s) M (N k) r₀)) atTop (𝓝 0)

/-- **`thm:boundedprofile#intermediate-exclusion`** (L4032–L4128, with
`#selection-without-cutoff`, `#background-hessian-case`, `#background-modulus-case`): for
`K > 5`, `0 < η < 1/u`, `lim_{r₀↓0} limsup_N ν_N(⋃_{N^{-η} ≤ r ≤ r₀} F(r)) = 0` on the entire
space. -/
def BPIntermediateExclusionStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∀ K : ℝ, 5 < K → ∀ M : ℕ, ∀ η : ℝ, 0 < η → η < 1 / wholeU d s →
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    BPTestSeq d s bds B L C₁ κ α N βs bs g →
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ k in atTop,
    testMeasure (bpLaw d (N k) s bds (βs k) (bs k)) (g k)
      (mesoLevelEvent s K (wholeU d s) M (N k) η r₀) ≤ ENNReal.ofReal ε

/-- **`thm:boundedprofile#microscopic-exclusion`** (L4130–L4161): with `D = 2s+3` and
`D/((D+1)u−s) < η < 1/u`, for all sufficiently large `M`, every `K > 1`,
`ν_N(⋃_{h_N ≤ r ≤ N^{-η}} F(r)) → 0` on the entire space. -/
def BPMicroExclusionStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ,
  ∀ η : ℝ, (2 * s + 3) / ((2 * s + 4) * wholeU d s - s) < η → η < 1 / wholeU d s →
  ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∀ K : ℝ, 1 < K →
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (bs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    BPTestSeq d s bds B L C₁ κ α N βs bs g →
    Tendsto (fun k => testMeasure (bpLaw d (N k) s bds (βs k) (bs k)) (g k)
      (microLevelEvent s K (wholeU d s) M (N k) η)) atTop (𝓝 0)

end RieszPoincare.Providers.BoundedProfile
