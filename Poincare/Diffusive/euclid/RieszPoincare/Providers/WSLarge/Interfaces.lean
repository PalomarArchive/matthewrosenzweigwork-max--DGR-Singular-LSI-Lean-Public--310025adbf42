import RieszPoincare.Providers.WholeSpaceBulk.Interfaces

/-!
# Lane interfaces of E-39 for `WSCenteredLargeNStmt` (`ℝ^d` bulk, large `N`)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, L3683–L3710 ("Use
the proof of Proposition `pr:euclidean-bulk` with `Ω = ℝ^d` and `σ = q dx`") and the proof of


INTERNAL PROVIDER STATEMENTS.  Every `…Stmt` below is a `Prop` with a distinct name; none is
presented as a source node of the frozen interface.
* L1 `WSReplacementGapStmt`  (L2407–L2430): `Var_{P*} f ≤ C J(f)`, `P* = P(· | 𝒜_N)`.
* L2 `WSJComparisonStmt`     (L2505–L2509): `P(𝒜_N) J(f) ≤ ∑_i E_P[1{Y adm} Z_Y Var_{ν_Y} f]`.
* L3 `WSGridIncrementsStmt`  (eq:eu-grid-increments, L2435–L2490), parametric in the mesh level
  `J` (`h = 2^{-J}`), the local count `M₁` and the truncated row bound `Cr`.
* L4 `WSMobileBlockStmt`     (L2491–L2503), same parameters: the integrated grid terms are

  whole near cluster `S` jointly (mobile blocks); a uniform one-label Poincaré inequality is false.
* `WSCondVarParamStmt` (L3 + L4 combined, proved in `Assembly.lean`): the parametric
  conditional-variance sum; at `J = 0`, `M₁ = n`, `Cr = 1` it gives `FixedNCondVarStmt`
  (L3748–L3753), and at `J = J_N` with the admissible local bounds it serves the large-`N` lane.

Carriers: `σ = q dx = bpRef b` on all of `ℝ^d` (no box), `P = bpLaw`, its labelled-position image
`wsPiLaw`, `P* = wsStarLaw = P(· | 𝒜_N)`, caps `bulkCap` with `u = wholeU d s = (d+s)/2`.  The
one-label conditional `ν_{X,i}` (`wsTagLaw`), its normaliser `Z` (`wsTagZ`) and
`Var(f | X_{-i})` (`wsTagVar`) are the frozen ones of `WholeSpaceBulk/Interfaces.lean`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSLarge

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeSpaceBulk
open RieszPoincare.Providers.EuclidBulkCore (cfgOf ofCfg admPi extAdm insRate side cellNbr)
open RieszPoincare.Providers.WholeMain (wholeU)

variable {d : ℕ}

/-! ### Carriers -/

/-- The full Gibbs law `P = bpLaw` on labelled positions `Fin N → ℝ^d`. -/
noncomputable def wsPiLaw (d N : ℕ) (s bds β : ℝ) (b : OneParticle d → ℝ) :
    Measure (Fin N → OneParticle d) :=
  (bpLaw d N s bds β b).map ofCfg

/-- `P* = P(· | 𝒜_N)` on labelled positions (L2362 with `Ω = ℝ^d`: no box conditioning). -/
noncomputable def wsStarLaw (d N : ℕ) (s bds β K : ℝ) (M : ℕ) (b : OneParticle d → ℝ) :
    Measure (Fin N → OneParticle d) :=
  cond (wsPiLaw d N s bds β b) (admPi d N s K (wholeU d s) M)

/-- `J(f) = ½ ∑_i E_{P*}[∫ b_X(z) |f(X^{i→z}) - f(X)|² dσ(z)]`, `σ = q dx`, rates
`b_X(z) = e^{-U_X(z)} 1{X + z admissible}` (App. A L4418, used at L2416). -/
noncomputable def wsReplJ (d N : ℕ) (s bds β K : ℝ) (M : ℕ) (b : OneParticle d → ℝ)
    (f : (Fin N → OneParticle d) → ℝ) : ℝ :=
  ∑ i : Fin N, (1 / 2 : ℝ) * ∫ X, ∫ z, insRate s bds β K (wholeU d s) M X z *
      (f (Function.update X i z) - f X) ^ 2 ∂bpRef b ∂wsStarLaw d N s bds β K M b

/-- Local bounds of the exterior `Y = X_{-i}` at mesh `h = 2^{-J}` (L2435–L2441):
`sup_x #(Y ∩ B(x,h)) ≤ M₁` and `sup_x N^{-1} ∑_{y ∈ Y} (|x - y| ∨ h)^{-s} ≤ Cr`. -/
def WSLocalBounds {N : ℕ} (s : ℝ) (J M₁ : ℕ) (Cr : ℝ) (i : Fin N) (X : ParticleConfig d N) :
    Prop :=
  (∀ x : OneParticle d,
    (Finset.univ.filter fun l => l ≠ i ∧ ‖ParticlePosition X l - x‖ < side J).card ≤ M₁) ∧
  (∀ x : OneParticle d, (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.erase i,
    (max ‖x - ParticlePosition X l‖ (side J)) ^ (-s) ≤ Cr)

/-- The cell `κ` and its neighbours (`ℓ^∞` distance `≤ 1`): `C' ∼ C or C' = C`. -/
noncomputable def cellNbhd (κ : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun k => Finset.Icc (κ k - 1) (κ k + 1)

/-- The grid term `p_C^{-1} ∫_C ∫_{C'} |f(X^{i→x}) - f(X^{i→z})|² dν_Y(x) dν_Y(z)` on the
level-`L` dyadic grid of all of `ℝ^d`, `p_C = σ(C)` (eq:eu-grid-increments). -/
noncomputable def wsGridTerm {N : ℕ} (s bds β : ℝ) (b : OneParticle d → ℝ)
    (F : ParticleConfig d N → ℝ) (i : Fin N) (X : ParticleConfig d N) (L : ℕ)
    (κ κ' : Fin d → ℤ) : ℝ :=
  ((bpRef b).real (dyadicCell d L κ))⁻¹ *
    ∫ x in dyadicCell d L κ, ∫ z in dyadicCell d L κ',
      (F (cfgUpdate X i x) - F (cfgUpdate X i z)) ^ 2
      ∂wsTagLaw s bds β b i X ∂wsTagLaw s bds β b i X

/-- `∑_{C} ∑_{C' ∼ C or C' = C}` of the grid terms over the whole infinite level-`L` grid
(nonnegative sum, Tonelli; L3710). -/
noncomputable def wsGridSum {N : ℕ} (s bds β : ℝ) (b : OneParticle d → ℝ)
    (F : ParticleConfig d N → ℝ) (i : Fin N) (X : ParticleConfig d N) (L : ℕ) : ℝ≥0∞ :=
  ∑' κ : Fin d → ℤ, ∑ κ' ∈ cellNbhd κ, ENNReal.ofReal (wsGridTerm s bds β b F i X L κ κ')

/-! ### Lane Props -/

/-- **L1 `WSReplacementGapStmt`** (`pr:euclidean-bulk#replacement-gap`, L2407–L2430, rerun with
`Ω = ℝ^d`, `σ = q dx` per L3683–L3687): for `K`, then `N`, large, `Var_{P*} f ≤ C J(f)` for
bounded measurable `f`, uniformly in `β ∈ [0,B]` and the smooth class. -/
def WSReplacementGapStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
    ∃ C : ℝ, ∃ N₀ : ℕ, 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
      ∀ f : (Fin N → OneParticle d) → ℝ, Measurable f → (∃ c : ℝ, ∀ X, |f X| ≤ c) →
        Var[f; wsStarLaw d N s bds β K M b] ≤ C * wsReplJ d N s bds β K M b f

/-- **L2 `WSJComparisonStmt`** (`pr:euclidean-bulk#J-comparison`, L2505–L2509, with `Ω = ℝ^d`
and no `P(Ω_N^N)` factor): `p J(f) ≤ ∑_i E_P[1{Y admissible} Z_Y Var_{ν_Y} f]`, `p = P(𝒜_N)`,
`Y = X_{-i}`. -/
def WSJComparisonStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∀ K : ℝ, 0 < K → ∀ M N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
    ∀ F : ParticleConfig d N → ℝ, Measurable F → (∃ c : ℝ, ∀ X, |F X| ≤ c) →
      ENNReal.ofReal ((wsPiLaw d N s bds β b).real (admPi d N s K (wholeU d s) M) *
          wsReplJ d N s bds β K M b (F ∘ cfgOf)) ≤
        ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal
          ({X : ParticleConfig d N | extAdm s K (wholeU d s) M i (ofCfg X)}.indicator
            (fun X => wsTagZ s bds β b i X * wsTagVar s bds β b F i X) X)
          ∂bpLaw d N s bds β b

/-- **L3 `WSGridIncrementsStmt`** (eq:eu-weighted-grid + eq:eu-grid-increments, L2435–L2490, on
the unclamped grid of all of `ℝ^d`, L3700–L3705): for an exterior with local bounds `(M₁, Cr)` at
mesh `h = 2^{-J}`, with `N h^s ≥ 1`, on the grid of side `l = 2^{-(J+D)}`,
`Var_{ν_Y} f(Y,·) ≤ C l^{-2} ∑_{C' ∼ C or C' = C} p_C^{-1} ∫_C ∫_{C'} |f(Y,x) - f(Y,z)|² dν_Y dν_Y`.
Parametric in `(J, M₁, Cr)`; `C` depends on the parameters, `M₁`, `Cr` and `D` only. -/
def WSGridIncrementsStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∀ M₁ : ℕ, ∀ Cr : ℝ, ∀ D : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ J : ℕ, ((2 : ℝ) ^ s) ^ J ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
    ∀ F : ParticleConfig d N → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
    ∀ (i : Fin N) (X : ParticleConfig d N), WSLocalBounds s J M₁ Cr i X →
      ENNReal.ofReal (wsTagVar s bds β b F i X) ≤
        ENNReal.ofReal (C * (side (J + D))⁻¹ ^ 2) * wsGridSum s bds β b F i X (J + D)

/-- **L4 `WSMobileBlockStmt`** (`pr:euclidean-bulk#mobile-block-poincare` with the bounded-overlap
sum, L2491–L2503, unclipped cubes on `ℝ^d`, L3705–L3706): for some fixed dyadic `D`, the grid
terms integrated against the exteriors with local bounds `(M₁, Cr)` at mesh `2^{-J}`, summed over
all cells, neighbours and tags, are `≤ C l² ℰ_P(f)`, `l = 2^{-(J+D)}`.  (Proof route per source:
-/
def WSMobileBlockStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∀ M₁ : ℕ, ∀ Cr : ℝ, ∃ D : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ J : ℕ, ((2 : ℝ) ^ s) ^ J ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
    ∀ F : ParticleConfig d N → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      ∑ i : Fin N, ∫⁻ X, {X : ParticleConfig d N | WSLocalBounds s J M₁ Cr i X}.indicator
          (fun X => wsGridSum s bds β b F i X (J + D)) X ∂bpLaw d N s bds β b ≤
        ENNReal.ofReal (C * side (J + D) ^ 2 * PhysicalEnergy (bpLaw d N s bds β b) F)

/-- **Parametric conditional-variance sum** (L2499–L2503 on `ℝ^d`; L3748–L3753 at fixed `n`):
`∑_i E_P[1{Y has local bounds (M₁, Cr) at mesh 2^{-J}} Var_{ν_Y} f] ≤ C ℰ_P(f)`.
Proved from L3 and L4 (`wsCondVarParam_of_lanes`). -/
def WSCondVarParamStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∀ M₁ : ℕ, ∀ Cr : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ J : ℕ, ((2 : ℝ) ^ s) ^ J ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
    ∀ F : ParticleConfig d N → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
      ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal
          ({X : ParticleConfig d N | WSLocalBounds s J M₁ Cr i X}.indicator
            (wsTagVar s bds β b F i) X) ∂bpLaw d N s bds β b ≤
        ENNReal.ofReal (C * PhysicalEnergy (bpLaw d N s bds β b) F)

end RieszPoincare.Providers.WSLarge
