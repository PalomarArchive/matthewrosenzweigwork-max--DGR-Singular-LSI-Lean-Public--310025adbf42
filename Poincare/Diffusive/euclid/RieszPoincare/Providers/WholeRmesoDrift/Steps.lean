import RieszPoincare.Providers.WholeRmeso.CoreSteps
import RieszPoincare.Providers.WholeTail.Kraichnan.ConfigSecond

set_option autoImplicit false

/-!
# Step decomposition of `DriftStep` (`eq:Rdrift` + `eq:Rplain-divergence`, source §4.4,
L3012–L3122)

INTERNAL PROVIDER PROPS (no frozen counterpart).  Target: `WholeRmeso.DriftStep`
(`WholeRmeso/CoreSteps.lean`).  Throughout `d = n + 1`, `r = side j`, `h = profH j c`,
`χ = chiP j c = h²`, `G = |·|^{-s}`, and `λ` is the lower frequency radius of the local family
`locField ξ j c` (`λ = K_j/r` in `DriftStep`).

Concrete objects:
* `aLoc n ξ λ = ((d−1)/d) ∫_{|k|≥λ} |k|^{-d-ξ} dk` — the constant `a_j` of the source
  (`S = a_j χ I`, `D = a_j h∇h`, `∫_v v·∇div v = a_j hΔh`, L3022–L3027);
* `contrLoc n ξ s λ z = ∫_{|k|≥λ} D²G(z) : |k|^{-d-ξ}(1 − cos k·z) P_k dk` — the
  homogeneous part of `D²G(z) : T(x,y)`;
* `pairLoc n ξ s λ j c x y = a(h_x − h_y)² ΔG(z) + 2h_xh_y contrLoc(z) + a(h_x∇h_x − h_y∇h_y)·∇G(z)`
  (`z = x − y`) — the summed pair second derivative `D²G : T(x,y) + ∇G·(D(x) − D(y))`;
* `PopBound A r u X` — every ball of radius `v ∈ [r, 4]` holds at most `A N v^u` particles.

Steps (one `Prop` per substantive source step):
* `FieldIdentitiesStep` — the local plane-wave identities (L3017–L3027) summed over the
  configuration: `∫_v D_v²U` and `∫_v D_v div D_v` off collisions, in closed form.
* `RshearStep` — **`eq:Rshear`** / **`eq:Rplain-divergence`** inputs: `0 ≤ a_λ ≤ Cλ^{-ξ}`,
  `|∇h| ≤ C h/r`, `|Δh| ≤ C h/r²` (L3027–L3035).
* `RlocalPairStep` — **`eq:Rlocalpair`** (L3036–L3060): `pairLoc ≤ −c₁ χ(x)|x−y|^{-t}` for
  `0 < |x−y| ≤ c₀/λ`, `λ ≥ 1/r`, `t = 2 + s − ξ`.
* `PairBoundStep` — the band/far bound of **`sec:Rlocal#pair-drift`** (L3071–L3091):
  `|pairLoc| ≤ C λ^{-ξ}(χ_x + χ_y)(|z|^{-s-2} + |z|^{-s-1}/r)`.
* `BallPopulationStep` — the covering clause of **`sec:Rlocal#occupation-envelope`**
  (L2951–L2952) for the particle-centred envelope `L♯ = Locc`: `PopBound (C L♯) r u X`.
* `ShellSumStep`, `ChiSumStep`, `NeighborSumStep` — **`sec:Rlocal#shell-sums`**
  (L3092–L3122): `∑χ_iR_i^σ ≤ C A N r^{u+δ}`, `∑χ_i ≤ C A N r^u`, and the dyadic neighbour
  sums `∑_{a≤ρ≤b} ρ^{-p}` under `PopBound A r u X`.

`drift_of_steps` (`WholeRmesoDrift/Assembly.lean`) proves `DriftStep` from these
(`sec:Rlocal#pair-drift` + confinement part, L3061–L3122).
-/

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.WholeRmesoDrift

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso RieszPoincare.WholeTail.Kraichnan

/-! ### Concrete objects -/

/-- `a_λ = ((d−1)/d) ∫_{|k| ≥ λ} |k|^{-d-ξ} dk` (`d = n + 1`). -/
noncomputable def aLoc (n : ℕ) (ξ lam : ℝ) : ℝ :=
  (n : ℝ) / (n + 1) * ∫ k : EuclideanSpace ℝ (Fin (n + 1)),
    (Set.Ici lam).indicator (fun _ => (1 : ℝ)) ‖k‖ * ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ))

/-- `∫_{|k| ≥ λ} ∑_{ab} ∂_a∂_bG(z) |k|^{-d-ξ}(1 − cos k·z)(δ_ab − k_ak_b/|k|²) dk`. -/
noncomputable def contrLoc (n : ℕ) (ξ s lam : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∫ k, (Set.Ici lam).indicator (fun _ => (1 : ℝ)) ‖k‖ * contrI n ξ s z k

/-- The summed pair second derivative
`a(h_x − h_y)² ΔG(z) + 2h_xh_y contrLoc(z) + a(h_x ∇h_x·∇G(z) − h_y ∇h_y·∇G(z))`. -/
noncomputable def pairLoc (n : ℕ) (ξ s lam : ℝ) (j : ℕ) (c x y : EuclideanSpace ℝ (Fin (n + 1))) :
    ℝ :=
  aLoc n ξ lam * (profH j c x - profH j c y) ^ 2 *
      ∑ a, hessG n s (x - y) (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) +
    2 * profH j c x * profH j c y * contrLoc n ξ s lam (x - y) +
    aLoc n ξ lam * (profH j c x * fderiv ℝ (profH j c) x
        (gradient (fun z : EuclideanSpace ℝ (Fin (n + 1)) => ‖z‖ ^ (-s)) (x - y)) -
      profH j c y * fderiv ℝ (profH j c) y
        (gradient (fun z : EuclideanSpace ℝ (Fin (n + 1)) => ‖z‖ ^ (-s)) (x - y)))

/-- Ball populations: every ball of radius `v ∈ [r, 4]` holds at most `A N v^u` particles. -/
def PopBound {d N : ℕ} (A r u : ℝ) (X : ParticleConfig d N) : Prop :=
  ∀ (y : OneParticle d) (v : ℝ), r ≤ v → v ≤ 4 →
    ((Finset.univ.filter fun i => ‖ParticlePosition X i - y‖ < v).card : ℝ) ≤ A * N * v ^ u

/-! ### Steps -/

/-- Local plane-wave identities summed over the configuration (L3017–L3027 with the pair
expansion of `eq:general-second`): off collisions (or with zero coupling),
`∫_v D_v²U = ∑_i a(χΔV + h∇h·∇V)(x_i) + (coupling/(Ns)) ∑_{i<l} pairLoc(x_i, x_l)` and
`∫_v D_v div D_v = ∑_i a hΔh(x_i)`. -/
def FieldIdentitiesStep : Prop :=
  ∀ (n N : ℕ), 1 ≤ n → ∀ ξ : ℝ, 0 < ξ → ξ < 2 → ∀ lam : ℝ, 0 < lam →
  ∀ (j : ℕ) (c : OneParticle (n + 1)) (V : OneParticle (n + 1) → ℝ), ContDiff ℝ 2 V →
  ∀ (s coupling : ℝ), 0 < s →
  ∀ X : ParticleConfig (n + 1) N, (coupling = 0 ∨ X ∉ CollisionSet (n + 1) N) →
    famSum lam (fun k m b' => dD (dD (gibbsEnergy (n + 1) N V s coupling)
        (commonField (locField ξ j c k m b'))) (commonField (locField ξ j c k m b')) X) =
      ∑ i, aLoc n ξ lam * (profH j c (ParticlePosition X i) ^ 2 *
          ∑ a, fderiv ℝ (fderiv ℝ V) (ParticlePosition X i) (EuclideanSpace.single a 1)
            (EuclideanSpace.single a 1) +
        profH j c (ParticlePosition X i) * fderiv ℝ (profH j c) (ParticlePosition X i)
          (gradient V (ParticlePosition X i))) +
      coupling / N / s * ∑ i, ∑ l, (if i < l then
        pairLoc n ξ s lam j c (ParticlePosition X i) (ParticlePosition X l) else 0) ∧
    famSum lam (fun k m b' => dD (cdiv (commonField (N := N) (locField ξ j c k m b')))
        (commonField (locField ξ j c k m b')) X) =
      ∑ i, aLoc n ξ lam * profH j c (ParticlePosition X i) *
        ∑ a, fderiv ℝ (fderiv ℝ (profH j c)) (ParticlePosition X i) (EuclideanSpace.single a 1)
          (EuclideanSpace.single a 1)

/-- **`eq:Rshear` / `eq:Rplain-divergence`** inputs (L3027–L3035): `0 ≤ a_λ ≤ C λ^{-ξ}`,
`|∇h| ≤ C h/r`, `|Δh| ≤ C h/r²`. -/
def RshearStep : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ξ : ℝ, 0 < ξ → ξ < 2 → ∃ C : ℝ, 0 ≤ C ∧
    (∀ lam : ℝ, 0 < lam → 0 ≤ aLoc n ξ lam ∧ aLoc n ξ lam ≤ C * lam ^ (-ξ)) ∧
    ∀ (j : ℕ) (c x : OneParticle (n + 1)),
      ‖fderiv ℝ (profH j c) x‖ ≤ C * profH j c x / side j ∧
      |∑ a, fderiv ℝ (fderiv ℝ (profH j c)) x (EuclideanSpace.single a 1)
          (EuclideanSpace.single a 1)| ≤ C * profH j c x / side j ^ 2

/-- **`eq:Rlocalpair`** (L3036–L3060): there are `c₀ ∈ (0,1]`, `c₁ > 0` such that, for every
lower frequency radius `λ ≥ 1/r`, `pairLoc(x,y) ≤ −c₁ χ(x)|x−y|^{-t}` (`t = 2 + s − ξ`) whenever
`0 < |x − y| ≤ c₀/λ`. -/
def RlocalPairStep : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ s ξ : ℝ, ((n + 1 : ℕ) : ℝ) - 2 < s → s + 2 - ((n + 1 : ℕ) : ℝ) < ξ →
    ξ < 2 → ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < c₁ ∧
    ∀ (lam : ℝ) (j : ℕ) (c x y : OneParticle (n + 1)), 1 / side j ≤ lam → x ≠ y →
      ‖x - y‖ ≤ c₀ / lam →
      pairLoc n ξ s lam j c x y ≤ -(c₁ * chiP j c x * ‖x - y‖ ^ (-(2 + s - ξ)))

/-- Band/far bound of **`sec:Rlocal#pair-drift`** (L3071–L3091):
`|pairLoc(x,y)| ≤ C λ^{-ξ} (χ(x) + χ(y)) (|x−y|^{-s-2} + |x−y|^{-s-1}/r)`. -/
def PairBoundStep : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ s ξ : ℝ, 0 < s → 0 < ξ → ξ < 2 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (lam : ℝ) (j : ℕ) (c x y : OneParticle (n + 1)), 0 < lam → x ≠ y →
      |pairLoc n ξ s lam j c x y| ≤ C * lam ^ (-ξ) * (chiP j c x + chiP j c y) *
        (‖x - y‖ ^ (-s - 2) + ‖x - y‖ ^ (-s - 1) / side j)

/-- Covering clause of **`sec:Rlocal#occupation-envelope`** (L2951–L2952) for `L♯ = Locc`:
every ball of radius `v ∈ [r, 4]` holds at most `C L♯ N v^u` particles. -/
def BallPopulationStep : Prop :=
  ∀ (d : ℕ) (u : ℝ), 0 ≤ u → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (N j : ℕ) (X : ParticleConfig d N), PopBound (C * Locc u j X) (side j) u X

/-- **`sec:Rlocal#shell-sums`** (L3092–L3113): `∑_i χ_i R_i^σ ≤ C A N r^u r^δ`
(`0 < δ < σ ≤ 2`, `δ ≤ d − u`). -/
def ShellSumStep : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u : ℝ, 0 < u → u < d → ∀ σ δ : ℝ, 0 < δ → δ < σ → σ ≤ 2 →
    δ ≤ d - u → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N j : ℕ) (A : ℝ) (c : OneParticle d) (X : ParticleConfig d N), 1 ≤ A →
      PopBound A (side j) u X →
      ∑ i, chiP j c (ParticlePosition X i) * RX j c (ParticlePosition X i) ^ σ ≤
        C * A * N * side j ^ u * side j ^ δ

/-- **`sec:Rlocal#shell-sums`** with `σ = 0` (L3114–L3116): `∑_i χ_i ≤ C A N r^u`. -/
def ChiSumStep : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u : ℝ, 0 < u → u < d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N j : ℕ) (A : ℝ) (c : OneParticle d) (X : ParticleConfig d N), 1 ≤ A →
      PopBound A (side j) u X →
      ∑ i, chiP j c (ParticlePosition X i) ≤ C * A * N * side j ^ u

/-- Dyadic neighbour sums of **`sec:Rlocal#shell-sums`** / **`#pair-drift`** (L3082–L3101):
for `r ≤ a ≤ b`, `∑_{a≤ρ_i≤b} ρ_i^{-p} ≤ C A N b^{u−p}` if `p < u`, and
`∑_{ρ_i ≥ a} ρ_i^{-p} ≤ C A N a^{u−p}` if `p > u` (`ρ_i = |x_i − y|`). -/
def NeighborSumStep : Prop :=
  ∀ d : ℕ, ∀ u p : ℝ, 0 < u → 0 ≤ p → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N j : ℕ) (A : ℝ) (y : OneParticle d) (X : ParticleConfig d N) (a b : ℝ), 1 ≤ A →
      PopBound A (side j) u X → side j ≤ a → a ≤ b →
      (p < u → ∑ i ∈ Finset.univ.filter (fun i => a ≤ ‖ParticlePosition X i - y‖ ∧
          ‖ParticlePosition X i - y‖ ≤ b), ‖ParticlePosition X i - y‖ ^ (-p) ≤
        C * A * N * b ^ (u - p)) ∧
      (u < p → ∑ i ∈ Finset.univ.filter (fun i => a ≤ ‖ParticlePosition X i - y‖),
          ‖ParticlePosition X i - y‖ ^ (-p) ≤ C * A * N * a ^ (u - p))

end RieszPoincare.Providers.WholeRmesoDrift
