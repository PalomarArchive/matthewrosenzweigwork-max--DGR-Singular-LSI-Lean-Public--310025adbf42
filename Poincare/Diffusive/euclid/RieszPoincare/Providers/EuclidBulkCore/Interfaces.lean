import RieszPoincare.Providers.EuclidBulk.Reduction
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Node interfaces for `pr:euclidean-bulk#centered-bulk-assembly` (E-13)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.3, proof of
`pr:euclidean-bulk`, L2361–L2512 (constrained replacement process, weighted spatial grid, mobile
blocks, J-comparison, small `N`).  Graph: `depgraph/DEPGRAPH.md`.

Every `…Stmt` below is a `Prop` (no proof here).  `Assembly.lean` proves
`euclideanCenteredCore_of_parts` from the four *top-level* node Props
(`ReplacementGapStmt`, `JComparisonStmt`, `CondVarSumStmt`, `SmallNStmt`).  The other node Props
are the source's sub-steps, stated for parallel authors; they are not consumed by the assembly.
`RieszKernelPosDefStmt` and `LocLipOscillationStmt` are the two inputs of the separate lane E-14
(premises for node proofs, never for the assembly).

## Model (all objects are the source's, on labelled positions `Fin N → ℝ^d`)
* `piLaw` is the frozen full Gibbs law `P = bulkLaw` transported to `Fin N → ℝ^d` by
  `X ↦ (x_i)_i` (`ofCfg`, a measurable bijection with inverse `cfgOf`);
* `cubeLaw = P(· | X_N ∈ Ω_N^N) = P^Ω`, `starLaw = P^Ω(· | 𝒜_N) = P*` (L2255, L2362);
* `bulkSigma = σ = q dx / q(Ω_N)` on `Ω_N` (L2255);
* `euAdm s K u M N` is admissibility with caps calibrated at `N`, for configurations of any size
  (L2256); `extAdm i X` is admissibility of the exterior `Y = X_{-i}`;
* `insRate X z = b_X(z) = e^{-U_X(z)} 1{X+z admissible}`, `U_X(z) = a ∑_j G(z - x_j)`,
  `G = b|·|^{-s}`, `a = β/N` (L2362–L2363 via App. A L4403–L4410);
* `replJ f = J(f) = ½ ∑_i E_{P*}[∫ b_X(z) |f(X^{i→z}) - f(X)|² dσ(z)]` (App. A L4418);
* `tagLaw i X = ν_Y = Z_Y^{-1} e^{-U_Y} σ`, `tagZ i X = Z_Y`, `Y = X_{-i}` (L2324–L2327);
* `cubeEnergy F = ℰ_{P^Ω}(F) = ∫ |∇F|² dP^Ω`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidBulkCore

open RieszPoincare.Providers.EuclidBulk

/-! ### Carrier change -/

/-- Labelled positions `(x_i)_i ↦` configuration (the map used by `ConfigurationReference`). -/
noncomputable def cfgOf {d N : ℕ} (Y : Fin N → OneParticle d) : ParticleConfig d N :=
  WithLp.toLp 2 (fun ik : Fin N × Fin d => Y ik.1 ik.2)

/-- Configuration `↦` labelled positions. -/
noncomputable def ofCfg {d N : ℕ} (X : ParticleConfig d N) : Fin N → OneParticle d :=
  fun i => ParticlePosition X i

/-! ### The laws -/

/-- The full Gibbs law `P` on labelled positions. -/
noncomputable def piLaw (d N : ℕ) (s b β : ℝ) (q : OneParticle d → ℝ) :
    Measure (Fin N → OneParticle d) :=
  (bulkLaw d N s b β q).map ofCfg

/-- `Ω_N^N` on labelled positions. -/
def cubePi (d N : ℕ) : Set (Fin N → OneParticle d) :=
  {Y | ∀ i, Y i ∈ openCube d (bulkRadius N)}

/-- `P^Ω = P(· | X_N ∈ Ω_N^N)` (L2255). -/
noncomputable def cubeLaw (d N : ℕ) (s b β : ℝ) (q : OneParticle d → ℝ) :
    Measure (Fin N → OneParticle d) :=
  cond (piLaw d N s b β q) (cubePi d N)

/-- `σ = q dx / q(Ω_N)` on `Ω_N` (L2255). -/
noncomputable def bulkSigma (d N : ℕ) (q : OneParticle d → ℝ) : Measure (OneParticle d) :=
  cond (refLaw q) (openCube d (bulkRadius N))

/-- Admissibility of a configuration of any size `n`, caps calibrated at `N` (L2256). -/
def euAdm {d n : ℕ} (s K u : ℝ) (M N : ℕ) (Y : Fin n → OneParticle d) : Prop :=
  ∀ j : ℕ, (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ j)⁻¹ → ∀ κ : Fin d → ℤ,
    (Finset.univ.filter fun l => dyadicIndex j (Y l) = κ).card ≤ bulkCap K u M N j

/-- `𝒜_N` on labelled positions. -/
def admPi (d N : ℕ) (s K u : ℝ) (M : ℕ) : Set (Fin N → OneParticle d) :=
  {Y | euAdm s K u M N Y}

/-- `P* = P^Ω(· | 𝒜_N)` (L2362). -/
noncomputable def starLaw (d N : ℕ) (s b β K u : ℝ) (M : ℕ) (q : OneParticle d → ℝ) :
    Measure (Fin N → OneParticle d) :=
  cond (cubeLaw d N s b β q) (admPi d N s K u M)

/-- Admissibility of the exterior `Y = X_{-i}` (all labels except `i`), caps calibrated at `N`. -/
def extAdm {d N : ℕ} (s K u : ℝ) (M : ℕ) (i : Fin N) (X : Fin N → OneParticle d) : Prop :=
  ∀ j : ℕ, (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ j)⁻¹ → ∀ κ : Fin d → ℤ,
    (Finset.univ.filter fun l => l ≠ i ∧ dyadicIndex j (X l) = κ).card ≤ bulkCap K u M N j

/-! ### The replacement process -/

/-- The kernel `G(x - y) = b |x - y|^{-s}`. -/
noncomputable def euG {d : ℕ} (s b : ℝ) (x y : OneParticle d) : ℝ := b * ‖x - y‖ ^ (-s)

/-- `X + z` (the configuration retaining all old sites and the new site). -/
def addPt {d N : ℕ} (X : Fin N → OneParticle d) (z : OneParticle d) : Fin (N + 1) → OneParticle d :=
  Fin.snoc (α := fun _ => OneParticle d) X z

open Classical in
/-- The rate `b_X(z) = e^{-U_X(z)} 1{X + z admissible}`, `U_X(z) = a ∑_j G(z - x_j)`,
`a = β/N` (L2362–L2363). -/
noncomputable def insRate {d N : ℕ} (s b β K u : ℝ) (M : ℕ) (X : Fin N → OneParticle d)
    (z : OneParticle d) : ℝ :=
  Real.exp (-(β / N * ∑ j, euG s b z (X j))) * (if euAdm s K u M N (addPt X z) then 1 else 0)

/-- `J(f) = ½ ∑_i E_{P*}[∫ b_X(z) |f(X^{i→z}) - f(X)|² dσ(z)]` (App. A L4418, used at L2416). -/
noncomputable def replJ (d N : ℕ) (s b β K u : ℝ) (M : ℕ) (q : OneParticle d → ℝ)
    (f : (Fin N → OneParticle d) → ℝ) : ℝ :=
  ∑ i : Fin N, (1 / 2 : ℝ) * ∫ X, ∫ z, insRate s b β K u M X z *
      (f (Function.update X i z) - f X) ^ 2 ∂bulkSigma d N q ∂starLaw d N s b β K u M q

/-- `L_i f(X) = ∫ b_X(z) [f(X^{i→z}) - f(X)] dσ(z)` (App. A L4408). -/
noncomputable def genL (d N : ℕ) (s b β K u : ℝ) (M : ℕ) (q : OneParticle d → ℝ)
    (f : (Fin N → OneParticle d) → ℝ) (i : Fin N) (X : Fin N → OneParticle d) : ℝ :=
  ∫ z, insRate s b β K u M X z * (f (Function.update X i z) - f X) ∂bulkSigma d N q

open Classical in
/-- The remainder kernel actually used in the crossed terms, masked by the single insertions:
`1{X+z adm} 1{X+v adm} (1 - e^{-aG(z-v)} 1{X+z+v adm})`; on individually allowed pairs it is
`K_a + H_X - K_a H_X` (L2394–L2405). -/
noncomputable def maskKernel {d N : ℕ} (s b β K u : ℝ) (M : ℕ) (X : Fin N → OneParticle d)
    (z v : OneParticle d) : ℝ :=
  (if euAdm s K u M N (addPt X z) then 1 else 0) * (if euAdm s K u M N (addPt X v) then 1 else 0) *
    (1 - Real.exp (-(β / N * euG s b z v)) *
      (if euAdm s K u M N (addPt (addPt X z) v) then 1 else 0))

/-- Kernel quadratic form `⟨F, T H⟩_{L²(ν)} = ∫∫ F(z) T(z,v) H(v) dν dν`. -/
noncomputable def kform {α : Type*} [MeasurableSpace α] (ν : Measure α) (T : α → α → ℝ)
    (F H : α → ℝ) : ℝ :=
  ∫ p, F p.1 * T p.1 p.2 * H p.2 ∂(ν.prod ν)

/-! ### One-label conditional laws -/

/-- `U_Y(z) = a ∑_{j ≠ i} G(z - x_j)`, `Y = X_{-i}`. -/
noncomputable def tagPot {d N : ℕ} (s b β : ℝ) (i : Fin N) (X : Fin N → OneParticle d)
    (z : OneParticle d) : ℝ :=
  β / N * ∑ j ∈ Finset.univ.erase i, euG s b z (X j)

/-- `Z_Y = ∫ e^{-U_Y} dσ` (L2324). -/
noncomputable def tagZ (d N : ℕ) (s b β : ℝ) (q : OneParticle d → ℝ) (i : Fin N)
    (X : Fin N → OneParticle d) : ℝ :=
  ∫ z, Real.exp (-tagPot s b β i X z) ∂bulkSigma d N q

/-- `ν_Y = Z_Y^{-1} e^{-U_Y} σ` (L2327). -/
noncomputable def tagLaw (d N : ℕ) (s b β : ℝ) (q : OneParticle d → ℝ) (i : Fin N)
    (X : Fin N → OneParticle d) : Measure (OneParticle d) :=
  (bulkSigma d N q).withDensity fun z =>
    ENNReal.ofReal (Real.exp (-tagPot s b β i X z) / tagZ d N s b β q i X)

/-- `Var_{ν_Y} f(Y, ·)`. -/
noncomputable def tagVar (d N : ℕ) (s b β : ℝ) (q : OneParticle d → ℝ)
    (f : (Fin N → OneParticle d) → ℝ) (i : Fin N) (X : Fin N → OneParticle d) : ℝ :=
  Var[fun z => f (Function.update X i z); tagLaw d N s b β q i X]

/-- `ℰ_{P^Ω}(F) = ∫ |∇F|² dP^Ω`. -/
noncomputable def cubeEnergy (d N : ℕ) (s b β : ℝ) (q : OneParticle d → ℝ)
    (F : ParticleConfig d N → ℝ) : ℝ :=
  ∫ X, ‖EuclideanGradient F (cfgOf X)‖ ^ 2 ∂cubeLaw d N s b β q

/-- `|∇_k F|²`, the squared gradient in the coordinates of label `k`. -/
noncomputable def labelGradSq {d N : ℕ} (F : ParticleConfig d N → ℝ) (k : Fin N)
    (X : ParticleConfig d N) : ℝ :=
  ∑ c : Fin d, (EuclideanGradient F X (k, c)) ^ 2

/-! ### The spatial grid -/

/-- The finest retained level `J_N` (`h_N = 2^{-J_N}`, `N^{-1/s} ≤ h_N < 2N^{-1/s}`). -/
noncomputable def gridLevel (s : ℝ) (N : ℕ) : ℕ := ⌊Real.logb 2 N / s⌋₊

/-- The dyadic side `2^{-L}`. -/
noncomputable def side (L : ℕ) : ℝ := ((2 : ℝ) ^ L)⁻¹

/-- Neighbouring cells (`ℓ^∞` distance one). -/
def cellNbr {d : ℕ} (κ κ' : Fin d → ℤ) : Prop := κ ≠ κ' ∧ ∀ k, |κ k - κ' k| ≤ 1

instance {d : ℕ} : DecidableRel (cellNbr (d := d)) := fun κ κ' => by
  unfold cellNbr; infer_instance

/-- Center of the level-`L` cell `κ`. -/
noncomputable def cellCenter {d : ℕ} (L : ℕ) (κ : Fin d → ℤ) : OneParticle d :=
  WithLp.toLp 2 fun k => ((κ k : ℝ) + 1 / 2) * side L

/-- Clamping to the outermost centers `[-R + l/2, R - l/2]`. -/
noncomputable def clampC (R : ℕ) (L : ℕ) (t : ℝ) : ℝ :=
  max (-(R : ℝ) + side L / 2) (min ((R : ℝ) - side L / 2) t)

/-- The hat function `max(0, 1 - |t|)`. -/
noncomputable def hat (t : ℝ) : ℝ := max 0 (1 - |t|)

/-- Multilinear interpolation `I a` between the level-`L` cell centers of `(-R, R)^d`, clamped at
the outermost centers in each coordinate (L2443–L2445). -/
noncomputable def interp {d : ℕ} (R L : ℕ) (a : (Fin d → ℤ) → ℝ) (x : OneParticle d) : ℝ :=
  ∑ κ ∈ cellBox d R L, a κ * ∏ k : Fin d, hat (clampC R L (x k) / side L - ((κ k : ℝ) + 1 / 2))

/-! ### Common hypotheses -/

/-- The standing data of `pr:euclidean-bulk` (L2255–L2259). -/
def BulkSetting (d : ℕ) (s b u : ℝ) (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ) : Prop :=
  2 ≤ d ∧ 0 < s ∧ s < d ∧ 0 < b ∧ s < u ∧ u < d ∧ 0 < m ∧ BulkReferenceFamily d 𝒬 qh Cg CP m

/-! ### E-14 inputs (not proved in this lane; premises of node proofs only) -/

/-- `pr:euclidean-bulk#riesz-kernel-positive-definite` (L2383–L2390): for `0 < s < d`,
`|x - y|^{-s}` is a positive semidefinite kernel on `L²(σ)` for every finite `σ` with a bounded
density. -/
def RieszKernelPosDefStmt : Prop :=
  ∀ (d : ℕ) (s : ℝ), 1 ≤ d → 0 < s → s < d →
  ∀ (ρ : OneParticle d → ℝ) (Q : ℝ), Measurable ρ → (∀ x, 0 ≤ ρ x) → (∀ x, ρ x ≤ Q) →
    IsFiniteMeasure ((volume : Measure (OneParticle d)).withDensity fun x => ENNReal.ofReal (ρ x)) →
  ∀ F : OneParticle d → ℝ, Measurable F →
    Integrable (fun x => F x ^ 2)
      ((volume : Measure (OneParticle d)).withDensity fun x => ENNReal.ofReal (ρ x)) →
    0 ≤ kform ((volume : Measure (OneParticle d)).withDensity fun x => ENNReal.ofReal (ρ x))
      (fun x y => ‖x - y‖ ^ (-s)) F F

/-- Oscillation of a locally Lipschitz function with an a.e. gradient bound on an open convex
set: `|V x - V y| ≤ L |x - y|` (used as `osc V ≤ L diam`). -/
def LocLipOscillationStmt : Prop :=
  ∀ (d : ℕ) (V : OneParticle d → ℝ), LocallyLipschitz V →
  ∀ S : Set (OneParticle d), IsOpen S → Convex ℝ S →
  ∀ L : ℝ, (∀ᵐ x, x ∈ S → ‖gradient V x‖ ≤ L) →
  ∀ x ∈ S, ∀ y ∈ S, |V x - V y| ≤ L * ‖x - y‖

/-! ### Top-level node Props (consumed by `Assembly.lean`) -/

/-- **`pr:euclidean-bulk#replacement-gap`** (L2407–L2430): for `K`, then `N`, large,
`Var_{P*} f ≤ C J(f)`, uniformly in `β ∈ [0,B]` and the family (stated for bounded measurable
`f`). -/
def ReplacementGapStmt : Prop :=
  ∀ (d : ℕ) (s b B u : ℝ) (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ),
    BulkSetting d s b u 𝒬 qh Cg CP m →
  ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
    ∃ C : ℝ, ∃ N₀ : ℕ, 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q ∈ 𝒬,
      ∀ f : (Fin N → OneParticle d) → ℝ, Measurable f → (∃ c : ℝ, ∀ X, |f X| ≤ c) →
        Var[f; starLaw d N s b β K u M q] ≤ C * replJ d N s b β K u M q f

/-- **`pr:euclidean-bulk#J-comparison`** (L2505–L2509):
`p J(f) ≤ ∑_i E_{P^Ω}[1{Y admissible} Z_Y Var_{ν_Y} f]`, `p = P^Ω(𝒜_N)`, `Y = X_{-i}`. -/
def JComparisonStmt : Prop :=
  ∀ (d : ℕ) (s b B u : ℝ) (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ),
    BulkSetting d s b u 𝒬 qh Cg CP m →
  ∀ K : ℝ, 0 < K → ∀ M N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q ∈ 𝒬,
    ∀ f : (Fin N → OneParticle d) → ℝ, Measurable f → (∃ c : ℝ, ∀ X, |f X| ≤ c) →
      ENNReal.ofReal ((cubeLaw d N s b β q).real (admPi d N s K u M) *
          replJ d N s b β K u M q f) ≤
        ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal ({X | extAdm s K u M i X}.indicator
          (fun X => tagZ d N s b β q i X * tagVar d N s b β q f i X) X) ∂cubeLaw d N s b β q

/-- **`pr:euclidean-bulk#conditional-variance-sum`** (L2499–L2503):
`∑_i E_{P^Ω}[1{Y admissible} Var_{ν_Y} f] ≤ C ℰ_{P^Ω}(f)` for smooth labelled tests. -/
def CondVarSumStmt : Prop :=
  ∀ (d : ℕ) (s b B u : ℝ) (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ),
    BulkSetting d s b u 𝒬 qh Cg CP m →
  ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
    ∃ C : ℝ, ∃ N₀ : ℕ, 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q ∈ 𝒬,
      ∀ F : ParticleConfig d N → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
        ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal ({X | extAdm s K u M i X}.indicator
          (tagVar d N s b β q (F ∘ cfgOf) i) X) ∂cubeLaw d N s b β q ≤
        ENNReal.ofReal (C * cubeEnergy d N s b β q F)

/-- **Small `N`** (L2511, via `lem:periodic-bulk-cube` on the whole bounded `Ω_N`): for each fixed
`N`, the Poincaré inequality for `P^Ω`, uniformly in `β ∈ [0,B]` and the family. -/
def SmallNStmt : Prop :=
  ∀ (d : ℕ) (s b B u : ℝ) (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ),
    BulkSetting d s b u 𝒬 qh Cg CP m →
  ∀ N : ℕ, 2 ≤ N → ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q ∈ 𝒬,
    ∀ F : ParticleConfig d N → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      Var[F ∘ cfgOf; cubeLaw d N s b β q] ≤ C * cubeEnergy d N s b β q F

/-! ### Sub-node Props (route for the top-level nodes; not consumed by the assembly) -/

/-- **`pr:euclidean-bulk#replacement-single-coordinate`** (L2361–L2381): a normalizer
`z₀ = e^{-CB} - C/K > 0` chosen before `K`; for `K`, then `N`, large every admissible `X` has
one-tag insertion mass `≥ z₀`, and the single-coordinate terms of the squared generator dominate
`(z₀/2) J(f)`. -/
def ReplacementSingleCoordStmt : Prop :=
  ∀ (d : ℕ) (s b B u : ℝ) (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ),
    BulkSetting d s b u 𝒬 qh Cg CP m →
  ∃ z₀ : ℝ, 0 < z₀ ∧ ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q ∈ 𝒬,
      (∀ X ∈ admPi d N s K u M, z₀ ≤ ∫ z, insRate s b β K u M X z ∂bulkSigma d N q) ∧
      ∀ f : (Fin N → OneParticle d) → ℝ, Measurable f → (∃ c : ℝ, ∀ X, |f X| ≤ c) →
        z₀ / 2 * replJ d N s b β K u M q f ≤
          ∑ i : Fin N, ∫ X, genL d N s b β K u M q f i X ^ 2 ∂starLaw d N s b β K u M q

/-- **`pr:euclidean-bulk#kernel-bounds`** (L2390–L2407): with `L₀ = (2/K)^{1/u}`, `a = β/N` and
`ε(a) = o(a)`, the masked remainder kernel satisfies
`-(ε(a) + C a L₀^{d-s}) I ≤ T_X ≤ C (a + L₀^d) I` on `L²(σ)`. -/
def KernelBoundsStmt : Prop :=
  ∀ (d : ℕ) (s b B u : ℝ) (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ),
    BulkSetting d s b u 𝒬 qh Cg CP m →
  ∃ C : ℝ, ∃ ε : ℝ → ℝ, 0 ≤ C ∧ (∀ a, 0 ≤ ε a) ∧ Tendsto (fun a => ε a / a) (𝓝[>] 0) (𝓝 0) ∧
    ∀ K : ℝ, 0 < K → ∀ M : ℕ, 2 ≤ M → ∀ N : ℕ, 1 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q ∈ 𝒬,
      ∀ X : Fin N → OneParticle d, ∀ F : OneParticle d → ℝ, Measurable F →
        Integrable (fun z => F z ^ 2) (bulkSigma d N q) →
        -(ε (β / N) + C * (β / N) * ((2 / K) ^ (1 / u)) ^ (d - s)) *
            ∫ z, F z ^ 2 ∂bulkSigma d N q ≤
          kform (bulkSigma d N q) (maskKernel s b β K u M X) F F ∧
        kform (bulkSigma d N q) (maskKernel s b β K u M X) F F ≤
          C * (β / N + ((2 / K) ^ (1 / u)) ^ (d : ℝ)) * ∫ z, F z ^ 2 ∂bulkSigma d N q

/-- **`pr:euclidean-bulk#admissible-local-bounds`** (L2435–L2441): for admissible exteriors,
`sup_x #(Y ∩ B(x,h)) ≤ M₁`, `sup_x N^{-1} ∑_{y ∈ Y} (|x - y| ∨ h)^{-s} ≤ C`; and on the grid of
side `l = h/2^D`, `c p_C ≤ ν_Y(C) ≤ C₀ p_C`. -/
def AdmissibleLocalBoundsStmt : Prop :=
  ∀ (d : ℕ) (s b B u : ℝ) (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ),
    BulkSetting d s b u 𝒬 qh Cg CP m →
  ∀ K : ℝ, 0 < K → ∀ M : ℕ, 1 ≤ M →
    (∃ M₁ : ℕ, ∃ Cr : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ (i : Fin N) (X : Fin N → OneParticle d),
      extAdm s K u M i X →
      (∀ x : OneParticle d,
        (Finset.univ.filter fun l => l ≠ i ∧ ‖X l - x‖ < side (gridLevel s N)).card ≤ M₁) ∧
      (∀ x : OneParticle d, (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.erase i,
        (max ‖x - X l‖ (side (gridLevel s N))) ^ (-s) ≤ Cr)) ∧
    ∀ D : ℕ, ∃ c C₀ : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q ∈ 𝒬, ∀ (i : Fin N) (X : Fin N → OneParticle d), extAdm s K u M i X →
      ∀ κ ∈ cellBox d (bulkRadius N) (gridLevel s N + D),
        c * (bulkSigma d N q).real (dyadicCell d (gridLevel s N + D) κ) ≤
          (tagLaw d N s b β q i X).real (dyadicCell d (gridLevel s N + D) κ) ∧
        (tagLaw d N s b β q i X).real (dyadicCell d (gridLevel s N + D) κ) ≤
          C₀ * (bulkSigma d N q).real (dyadicCell d (gridLevel s N + D) κ)

/-- **`pr:euclidean-bulk#interpolation-bounds`** (L2443–L2460): for any finite measure whose
neighbouring level-`L` cell masses in `(-R,R)^d` have ratio at most `Λ`,
`∑_C ∫_C |Ia - a_C|² ≤ C ∑_{C∼C'} p_C |a_C - a_{C'}|²` and
`∫_{(-R,R)^d} |∇Ia|² ≤ C l^{-2} ∑_{C∼C'} p_C |a_C - a_{C'}|²`. -/
def InterpolationBoundsStmt : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 1 ≤ d → 1 ≤ Λ → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (R L : ℕ), 1 ≤ R → ∀ (σ : Measure (OneParticle d)), IsFiniteMeasure σ →
    (∀ κ ∈ cellBox d R L, ∀ κ' ∈ cellBox d R L, cellNbr κ κ' →
      σ.real (dyadicCell d L κ) ≤ Λ * σ.real (dyadicCell d L κ')) →
    ∀ a : (Fin d → ℤ) → ℝ,
      (∑ κ ∈ cellBox d R L, ∫ x in dyadicCell d L κ, (interp R L a x - a κ) ^ 2 ∂σ ≤
        C * ∑ κ ∈ cellBox d R L, ∑ κ' ∈ (cellBox d R L).filter (cellNbr κ),
          σ.real (dyadicCell d L κ) * (a κ - a κ') ^ 2) ∧
      ∫ x in openCube d R, ‖gradient (interp R L a) x‖ ^ 2 ∂σ ≤
        C * (side L)⁻¹ ^ 2 * ∑ κ ∈ cellBox d R L, ∑ κ' ∈ (cellBox d R L).filter (cellNbr κ),
          σ.real (dyadicCell d L κ) * (a κ - a κ') ^ 2

/-- **`eq:eu-weighted-grid`** (L2461–L2466): for `l ≤ 1` with `l R_N ≤ 1`,
`Var_p(a) ≤ C l^{-2} ∑_{C∼C'} p_C |a_C - a_{C'}|²`, `p_C = σ(C)`. -/
def WeightedGridStmt : Prop :=
  ∀ (d : ℕ) (s b _B u : ℝ) (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ),
    BulkSetting d s b u 𝒬 qh Cg CP m →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N L : ℕ, side L * bulkRadius N ≤ 1 → ∀ q ∈ 𝒬,
    ∀ a : (Fin d → ℤ) → ℝ,
      ∑ κ ∈ cellBox d (bulkRadius N) L, (bulkSigma d N q).real (dyadicCell d L κ) *
          (a κ - ∑ κ' ∈ cellBox d (bulkRadius N) L,
            (bulkSigma d N q).real (dyadicCell d L κ') * a κ') ^ 2 ≤
        C * (side L)⁻¹ ^ 2 * ∑ κ ∈ cellBox d (bulkRadius N) L,
          ∑ κ' ∈ (cellBox d (bulkRadius N) L).filter (cellNbr κ),
            (bulkSigma d N q).real (dyadicCell d L κ) * (a κ - a κ') ^ 2

/-- **`eq:eu-grid-increments`** (L2467–L2490): on the grid of side `l = h_N/2^D`,
`Var_{ν_Y} g ≤ C l^{-2} ∑_{C∼C' or C=C'} p_C^{-1} ∫_C ∫_{C'} |g(x) - g(z)|² dν_Y dν_Y`. -/
def GridIncrementsStmt : Prop :=
  ∀ (d : ℕ) (s b B u : ℝ) (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ),
    BulkSetting d s b u 𝒬 qh Cg CP m →
  ∀ K : ℝ, 0 < K → ∀ M : ℕ, 1 ≤ M → ∀ D : ℕ, ∃ C : ℝ, ∃ N₀ : ℕ, 0 ≤ C ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q ∈ 𝒬,
    ∀ (i : Fin N) (X : Fin N → OneParticle d), extAdm s K u M i X →
    ∀ g : OneParticle d → ℝ, Measurable g → (∃ c : ℝ, ∀ x, |g x| ≤ c) →
      Var[g; tagLaw d N s b β q i X] ≤
        C * (side (gridLevel s N + D))⁻¹ ^ 2 *
          ∑ κ ∈ cellBox d (bulkRadius N) (gridLevel s N + D),
          ∑ κ' ∈ (cellBox d (bulkRadius N) (gridLevel s N + D)).filter
              (fun κ' => cellNbr κ κ' ∨ κ' = κ),
            ((bulkSigma d N q).real (dyadicCell d (gridLevel s N + D) κ))⁻¹ *
              ∫ x in dyadicCell d (gridLevel s N + D) κ,
                ∫ z in dyadicCell d (gridLevel s N + D) κ', (g x - g z) ^ 2
                  ∂tagLaw d N s b β q i X ∂tagLaw d N s b β q i X

open Classical in
/-- **`pr:euclidean-bulk#mobile-block-poincare`** (L2491–L2499): for a fixed dyadic `D` and
enlargement `A`, each grid term integrated against the admissible exteriors is at most
`C l²` times the physical energy of the labels in the enlarged cube around `C`. -/
def MobileBlockStmt : Prop :=
  ∀ (d : ℕ) (s b B u : ℝ) (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ),
    BulkSetting d s b u 𝒬 qh Cg CP m →
  ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
    ∃ D A : ℕ, ∃ C : ℝ, ∃ N₀ : ℕ, 0 ≤ C ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q ∈ 𝒬,
    ∀ F : ParticleConfig d N → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
    ∀ κ ∈ cellBox d (bulkRadius N) (gridLevel s N + D),
    ∀ κ' ∈ cellBox d (bulkRadius N) (gridLevel s N + D), cellNbr κ κ' ∨ κ' = κ →
      ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal ({X | extAdm s K u M i X}.indicator (fun X =>
          ((bulkSigma d N q).real (dyadicCell d (gridLevel s N + D) κ))⁻¹ *
            ∫ x in dyadicCell d (gridLevel s N + D) κ,
              ∫ z in dyadicCell d (gridLevel s N + D) κ',
                (F (cfgOf (Function.update X i x)) - F (cfgOf (Function.update X i z))) ^ 2
                ∂tagLaw d N s b β q i X ∂tagLaw d N s b β q i X) X) ∂cubeLaw d N s b β q ≤
        ENNReal.ofReal (C * side (gridLevel s N + D) ^ 2 *
          ∫ X, ∑ k : Fin N, (if ∀ c, |X k c - cellCenter (gridLevel s N + D) κ c| <
              A * side (gridLevel s N + D) then 1 else 0) * labelGradSq F k (cfgOf X)
            ∂cubeLaw d N s b β q)

end RieszPoincare.Providers.EuclidBulkCore
