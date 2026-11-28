import RieszPoincare.Providers.WSLarge.Interfaces

/-!
# Sub-steps of lane L3 `WSGridIncrementsStmt` (E-44)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, L2435–L2490 (weighted
spatial grid, `eq:eu-weighted-grid`, `eq:eu-grid-increments`) rerun on all of `ℝ^d`

L3".

INTERNAL PROVIDER STATEMENTS (distinct names; none is a source node).
* `WSZLowerStmt` (brief item 1, L2325): `Z_{X,i} ≥ c₀ > 0` uniformly.
* `WSCellLowerStmt` (brief item 2, L2438–L2441): under the truncated row bound of
  `WSLocalBounds` at mesh `2^{-J}`, `c p_C ≤ ν_Y(C)` for every cell of level `J + D`.  (The upper
  bound `ν_Y ≤ Z⁻¹ σ` is a consequence of item 1 and is used directly in the assembly.)
* `WSUnclampedGridPIStmt` (brief item 3, `eq:eu-weighted-grid` without clamping): for every
  finitely supported array `a` on the level-`L` grid of `ℤ^d` there is a centering `m` with
  `∑_C p_C |a_C - m|² ≤ K l^{-2} ∑_C ∑_{C' ∼ C or C' = C} p_C |a_C - a_{C'}|²`.

**Route deviation (brief item 4, source note L3700–L3705).**  The cell averages `a_C` of
`f(Y, ·)` vanish off a finite set of cells because `f` has compact support; the smooth
partition-of-unity interpolant of a finitely supported array is itself `C_c^∞`, so `OneBodyPI`
applies directly and no cutoff/mollification closure is needed.  Only finitely supported arrays
appear in `WSUnclampedGridPIStmt`.

The assembly `wsGridIncrements_of_steps` is in `Assembly.lean`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSGrid

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeSpaceBulk RieszPoincare.Providers.WSLarge
open RieszPoincare.Providers.EuclidBulkCore (side)

/-- **Step 1 (normaliser, L2325).**  `Z_{X,i} = ∫ e^{-U_{X,i}} dσ ≥ c₀ > 0`, uniformly in `N`,
`β ∈ [0,B]`, the smooth class, the tag and the configuration. -/
def WSZLowerStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (N : ℕ) (β : ℝ), 0 ≤ β → β ≤ B →
    ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
    ∀ (i : Fin N) (X : ParticleConfig d N), c₀ ≤ wsTagZ s bds β b i X

/-- **Step 2 (cell lower bound, L2438–L2441).**  Under `WSLocalBounds s J M₁ Cr i X`, every cell
`C` of level `J + D` has `c p_C ≤ ν_{X,i}(C)`, `c > 0` depending only on the parameters, `Cr`
and `D`. -/
def WSCellLowerStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∀ Cr : ℝ, ∀ D : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (N J M₁ : ℕ) (β : ℝ), 0 ≤ β → β ≤ B →
    ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
    ∀ (i : Fin N) (X : ParticleConfig d N), WSLocalBounds s J M₁ Cr i X →
    ∀ γ : Fin d → ℤ,
      c * (bpRef b).real (dyadicCell d (J + D) γ) ≤
        (wsTagLaw s bds β b i X).real (dyadicCell d (J + D) γ)

/-- **Step 3 (unclamped weighted grid, `eq:eu-weighted-grid` on `ℤ^d`).**  From `OneBodyPI C₁ b`:
for every finitely supported array there is a centering `m` with
`∑_C p_C |a_C - m|² ≤ K l^{-2} ∑_C ∑_{C' ∈ cellNbhd C} p_C |a_C - a_{C'}|²` (as `ℝ≥0∞`
integrals and sums), `K = K(d, C₁)`. -/
def WSUnclampedGridPIStmt : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ C₁ : ℝ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ b : OneParticle d → ℝ, Measurable b → ∫ x, Real.exp (b x) = 1 → OneBodyPI C₁ b →
    ∀ (L : ℕ) (a : (Fin d → ℤ) → ℝ) (E : Finset (Fin d → ℤ)), (∀ γ ∉ E, a γ = 0) →
      ∃ m : ℝ,
        ∫⁻ x, ENNReal.ofReal ((a (dyadicIndex L x) - m) ^ 2) ∂bpRef b ≤
          ENNReal.ofReal (K * (side L)⁻¹ ^ 2) *
            ∑' γ : Fin d → ℤ, ∑ γ' ∈ cellNbhd γ,
              ENNReal.ofReal ((bpRef b).real (dyadicCell d L γ) * (a γ - a γ') ^ 2)

end RieszPoincare.Providers.WSGrid
