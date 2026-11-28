import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.PhysicalEnergy
import Tablet.ClosedPhysicalEnergy
import Mathlib.Probability.ConditionalProbability

/-!
# Source reading of `pr:euclidean-bulk` (as a `Prop`, not a theorem)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.3
`sec:euclidean-bulk`: set-up L2255–L2256, proposition L2257–L2264 (proof L2314–L2512).
Graph node `pr:euclidean-bulk` (`depgraph/DEPGRAPH.md`).

Reading recorded for audit (every item is a source premise or a source definition):
* `d ≥ 2`, `G(x) = b|x|^{-s}` with `b = b_{d,s} > 0` (L63), `0 < s < d`, `a = β/N`,
  `0 ≤ β ≤ B` (L2255).  In the frozen Tablet encoding
  `PairInteraction s coupling 0 = (coupling/N)∑_{i<j}|xᵢ-xⱼ|^{-s}/s`, so `coupling = s b β`
  gives the pair energy `a ∑_{i<j} G(xᵢ-xⱼ)`; `P = GibbsLaw (refLaw q) s (s*b*β) 0` is the full
  Gibbs law with reference `q(x) dx` (`refLaw q = ReferenceLaw 0 q`, the density convention of
  the frozen `pr_tag_euclid_DRAFT`).
* `R_N = 1 + ⌈log²(N+2)⌉`, `Ω_N = (-R_N,R_N)^d` (L2255).
* the standard nested dyadic grid (half-open cells `∏ₖ [κₖ 2^{-j}, (κₖ+1) 2^{-j})`), retained
  sides `1, 1/2, …, h_N` with `N^{-1/s} ≤ h_N < 2N^{-1/s}`: level `j` is retained iff
  `N^{-1/s} ≤ 2^{-j}` (L2255–L2256).
* caps `k(r) = max(M, ⌈K N r^u⌉)`, calibrated at `N` also for configurations of other sizes
  (`BulkAdmissible` takes the calibration `N` separately from the configuration size); `𝒜_N`
  admissibility, `G_N = 𝒜_N ∩ Ω_N^N` (L2256).
* the family of reference laws (L2258–L2259): positive densities with locally Lipschitz
  logarithms, a common density upper bound `qh`, `N q(Ω_N^c) = o(1)` uniformly over the family,
  `|∇ log q(x)| ≤ C(1+|x|)` a.e., a common ordinary Poincaré constant for the conditionings on
  `(-R,R)^d`, `R ≥ 1` (tested on smooth functions), and a common positive lower bound `m` for
  `q((-1,1)^d)`.
* "for sufficiently large fixed `K, M`" with "one may increase either cap after its threshold
  is met" (L2260, L2263): `∃ K₀ M₀, ∀ K ≥ K₀, ∀ M ≥ M₀`, after `d, s, b, B, u` and the family
  with its constants.
* `P(G_N^c) = o(1)`: the `ε–N₀` form, uniform over `β ∈ [0,B]` and the family.
* `E_P[f | G_N] = (∫_{G_N} f dP) / P(G_N)`; `ℰ_P(f) = ∫|∇f|² dP` (`PhysicalEnergy`); `C_{K,M}`
  chosen before `N, β, q, f`; all `N ≥ 2`.
* "for all smooth labeled tests and by closure on the form domain" (L2263–L2264): `f ∈ C_c^∞`
  (the project's smooth core), and `p ∈ ClosedGradientGraph P` with `ℰ = ClosedPhysicalEnergy`.
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincare.Providers.EuclidBulk

/-- The reference law `q(x) dx` of a probability density `q` (Tablet `ReferenceLaw 0 q`). -/
noncomputable abbrev refLaw {d : ℕ} (q : OneParticle d → ℝ) : Measure (OneParticle d) :=
  ReferenceLaw (fun _ => 0) q

/-- The full Gibbs law with reference `q(x) dx`, kernel `G = b|x|^{-s}` and `a = β/N`. -/
noncomputable abbrev bulkLaw (d N : ℕ) (s b β : ℝ) (q : OneParticle d → ℝ) :
    Measure (ParticleConfig d N) :=
  GibbsLaw (N := N) (refLaw q) s (s * b * β) 0

/-- `R_N = 1 + ⌈log²(N+2)⌉` (L2255). -/
noncomputable def bulkRadius (N : ℕ) : ℕ := 1 + ⌈Real.log ((N : ℝ) + 2) ^ 2⌉₊

/-- The open cube `(-R,R)^d`. -/
def openCube (d : ℕ) (R : ℝ) : Set (OneParticle d) := {x | ∀ k, |x k| < R}

/-- Index of the level-`j` dyadic cell `∏ₖ [κₖ 2^{-j}, (κₖ+1) 2^{-j})` containing `x`. -/
noncomputable def dyadicIndex {d : ℕ} (j : ℕ) (x : OneParticle d) : Fin d → ℤ :=
  fun k => ⌊(2 : ℝ) ^ j * x k⌋

/-- Number of labels of `X` in the level-`j` dyadic cell with index `κ`. -/
noncomputable def cellCount {d n : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d n) : ℕ :=
  (Finset.univ.filter fun i => dyadicIndex j (ParticlePosition X i) = κ).card

/-- The cap `k(r) = max(M, ⌈K N r^u⌉)` at side `r = 2^{-j}`, calibrated at `N` (L2256). -/
noncomputable def bulkCap (K u : ℝ) (M N j : ℕ) : ℕ :=
  max M ⌈K * N * (((2 : ℝ) ^ j)⁻¹) ^ u⌉₊

/-- Admissibility (L2256): every retained cell (side `2^{-j} ≥ N^{-1/s}`) carries at most
`k(2^{-j})` sites; caps calibrated at `N`, configuration of any size `n`. -/
def BulkAdmissible {d n : ℕ} (s K u : ℝ) (M N : ℕ) (X : ParticleConfig d n) : Prop :=
  ∀ j : ℕ, (N : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ j)⁻¹ →
    ∀ κ : Fin d → ℤ, cellCount j κ X ≤ bulkCap K u M N j

/-- `G_N = 𝒜_N ∩ Ω_N^N` (L2256). -/
def bulkGood (d : ℕ) (s K u : ℝ) (M N : ℕ) : Set (ParticleConfig d N) :=
  {X | BulkAdmissible s K u M N X ∧
    ∀ i, ParticlePosition X i ∈ openCube d (bulkRadius N)}

/-- The hypotheses of `pr:euclidean-bulk` on the family `𝒬` of reference densities
(L2258–L2259), with common constants `qh` (density bound), `Cg` (log-gradient growth), `CP`
(cube Poincaré constant) and `m` (mass of `(-1,1)^d`). -/
def BulkReferenceFamily (d : ℕ) (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ) : Prop :=
  -- positive probability densities with locally Lipschitz logarithms
  (∀ q ∈ 𝒬, (∀ x, 0 < q x) ∧ ∫ x, q x = 1 ∧ LocallyLipschitz fun x => Real.log (q x)) ∧
  -- a common density upper bound
  (∀ q ∈ 𝒬, ∀ x, q x ≤ qh) ∧
  -- `N q(Ω_N^c) = o(1)` uniformly over the family
  (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ q ∈ 𝒬,
    (N : ℝ) * (refLaw q).real (openCube d (bulkRadius N))ᶜ ≤ ε) ∧
  -- `|∇ log q(x)| ≤ C (1 + |x|)` almost everywhere
  (∀ q ∈ 𝒬, ∀ᵐ x, ‖gradient (fun y => Real.log (q y)) x‖ ≤ Cg * (1 + ‖x‖)) ∧
  -- the conditionings on `(-R,R)^d`, `R ≥ 1`, have a common ordinary Poincaré constant
  (∀ q ∈ 𝒬, ∀ R : ℝ, 1 ≤ R → ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h →
    variance h (cond (refLaw q) (openCube d R)) ≤
      CP * ∫ x, ‖gradient h x‖ ^ 2 ∂(cond (refLaw q) (openCube d R))) ∧
  -- `q((-1,1)^d)` has a common positive lower bound (`0 < m` is required separately)
  (∀ q ∈ 𝒬, m ≤ (refLaw q).real (openCube d 1))

/-- The second assertion of `pr:euclidean-bulk` for one `N, β, q` and constant `C`:
the centered bulk inequality on `G_N` for `C_c^∞` tests and on the closed form domain. -/
def BulkCentered (d N : ℕ) (s b β K u : ℝ) (M : ℕ) (q : OneParticle d → ℝ) (C : ℝ) : Prop :=
  (∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∫ X in bulkGood d s K u M N,
        (f X - (∫ Y in bulkGood d s K u M N, f Y ∂bulkLaw d N s b β q) /
          (bulkLaw d N s b β q).real (bulkGood d s K u M N)) ^ 2 ∂bulkLaw d N s b β q ≤
      C * PhysicalEnergy (bulkLaw d N s b β q) f) ∧
  (∀ p ∈ ClosedGradientGraph (bulkLaw d N s b β q),
    ∫ X in bulkGood d s K u M N,
        (p.1 X - (∫ Y in bulkGood d s K u M N, p.1 Y ∂bulkLaw d N s b β q) /
          (bulkLaw d N s b β q).real (bulkGood d s K u M N)) ^ 2 ∂bulkLaw d N s b β q ≤
      C * ClosedPhysicalEnergy p)

/-- **Source reading of `pr:euclidean-bulk`** (L2255–L2264): for every family of reference laws
with the stated common bounds, for all sufficiently large fixed caps `K, M` (either may be
increased after its threshold), `P(G_N^c) = o(1)` uniformly in `β ∈ [0,B]` and the family, and
`∫_{G_N} |f - E_P[f | G_N]|² dP ≤ C_{K,M} ℰ_P(f)` for all `N ≥ 2`, `β ∈ [0,B]`, `q` in the family,
smooth labeled tests and, by closure, the form domain. -/
def EuclideanBulkStmt : Prop :=
  ∀ (d : ℕ) (s b B u : ℝ), 2 ≤ d → 0 < s → s < d → 0 < b → s < u → u < d →
  ∀ (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ), 0 < m →
    BulkReferenceFamily d 𝒬 qh Cg CP m →
  ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q ∈ 𝒬,
      (bulkLaw d N s b β q).real (bulkGood d s K u M N)ᶜ ≤ ε) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q ∈ 𝒬,
      BulkCentered d N s b β K u M q C

end RieszPoincare.Providers.EuclidBulk
