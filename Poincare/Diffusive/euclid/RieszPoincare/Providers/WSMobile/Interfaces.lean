import RieszPoincare.Providers.WSLarge.JComparison
import RieszPoincare.Providers.EuclidMobile.Steps

/-!
# Sub-step interfaces of E-45 for `WSLarge.WSMobileBlockStmt` (lane L4)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, L2491–L2503
(mobile blocks and the bounded-overlap sum, `pr:euclidean-bulk`), rerun on `Ω = ℝ^d`,


INTERNAL PROVIDER STATEMENTS.  Every `…Stmt` below is a `Prop` with a distinct name; none is
presented as a source node.  Labelled positions `Fin N → ℝ^d`; `P = wsPiLaw`.
* `GenSlot P ν` (L2493–L2494, "the tagged law is `ν_Y`"): the label-`i` disintegration of `P`
  with conditional law `ν i X` (not depending on `x_i`), plus measurability of tagged integrals;
* `WSSlotStmt`: `GenSlot` holds for every Gibbs form `κ • gasW σ^{⊗N}` with `ν = tagLawS σ`;
* `WSTagUpperStmt` (L2497 via L2325): `ν_Y ≤ e^{A₀} σ`, uniformly in the exterior;
* `WSBlockPoincareStmt` (L2494–L2497, unclipped cube `Q^S ⊆ (ℝ^d)^S`): the block Poincaré

* `WSCellBlockStmt` (L2491–L2499): for one cell `C` and `C' ∼ C or C' = C`, the lower-integral
  grid terms integrated on the local-bounds event are `≤ C l² E_P[localised energy near C]`.

`Assembly.lean`: `wsMobileBlock_of_cell : WSCellBlockStmt → WSMobileBlockStmt` (bounded overlap,
L2499–L2503) and `wsCellBlock_of_parts : WSSlotStmt → WSTagUpperStmt → WSBlockPoincareStmt →
WSCellBlockStmt`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.WholeSpaceBulk RieszPoincare.Providers.WSLarge
open RieszPoincare.Providers.EuclidBulkCore (cfgOf ofCfg tagPot euG side cellCenter labelGradSq)
open RieszPoincare.Providers.EuclidMobile (supCube blkSet)
open RieszPoincare.Providers.TagEuclid (gasW rieszG)

variable {d N : ℕ}

/-! ### Labelled one-label objects -/

/-- `ν_{X,i} = Z⁻¹ e^{-U_{X,i}} σ` on labelled positions, for an abstract one-body law `σ`
(at `σ = bpRef b`, `X = ofCfg Y` this is the frozen `wsTagLaw`, `wsTagLaw_eq`). -/
noncomputable def tagLawS (σ : Measure (OneParticle d)) (s b β : ℝ) (i : Fin N)
    (X : Fin N → OneParticle d) : Measure (OneParticle d) :=
  σ.withDensity fun z => ENNReal.ofReal (Real.exp (-tagPot s b β i X z) / tagZs σ s b β i X)

/-- **Slot data**: `ν i X` does not depend on `x_i`, tagged integrals are measurable, and label `i`
under `P` has conditional law `ν i X` given `X_{-i}`. -/
def GenSlot (P : Measure (Fin N → OneParticle d))
    (ν : Fin N → (Fin N → OneParticle d) → Measure (OneParticle d)) : Prop :=
  (∀ i X y, ν i (Function.update X i y) = ν i X) ∧
  (∀ i (φ : (Fin N → OneParticle d) × OneParticle d → ℝ≥0∞), Measurable φ →
    Measurable fun X => ∫⁻ z, φ (X, z) ∂ν i X) ∧
  (∀ i (R G : (Fin N → OneParticle d) → ℝ≥0∞), Measurable R → Measurable G →
    (∀ X y, R (Function.update X i y) = R X) →
    ∫⁻ X, R X * ∫⁻ x, G (Function.update X i x) ∂ν i X ∂P = ∫⁻ X, R X * G X ∂P)

/-- The lower-integral grid term `p_C^{-1} ∫⁻_C ∫⁻_{C'} |f(X^{i→x}) - f(X^{i→z})|² dν dν`. -/
noncomputable def gridLow (σ : Measure (OneParticle d)) (s b β : ℝ) (F : ParticleConfig d N → ℝ)
    (i : Fin N) (X : Fin N → OneParticle d) (L : ℕ) (κ κ' : Fin d → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((σ.real (dyadicCell d L κ))⁻¹) *
    ∫⁻ x in dyadicCell d L κ, ∫⁻ z in dyadicCell d L κ',
      ENNReal.ofReal ((F (cfgOf (Function.update X i x)) - F (cfgOf (Function.update X i z))) ^ 2)
      ∂tagLawS σ s b β i X ∂tagLawS σ s b β i X

/-- The energy of the labels in the enlarged cube `{|x - c_C|_∞ < A l}`. -/
noncomputable def locEnergy (F : ParticleConfig d N → ℝ) (L A : ℕ) (κ : Fin d → ℤ)
    (X : Fin N → OneParticle d) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ k, (if X k ∈ supCube (cellCenter L κ) (A * side L) then (1 : ℝ) else 0) *
    labelGradSq F k (cfgOf X))

/-! ### Sub-step Props -/

/-- **Slot disintegration** of every Gibbs form `κ • gasW σ^{⊗N}` (L2493–L2494). -/
def WSSlotStmt : Prop :=
  ∀ (d N : ℕ) (σ : Measure (OneParticle d)), IsProbabilityMeasure σ → 1 ≤ N →
  ∀ s b β : ℝ, 0 ≤ b → 0 ≤ β → ∀ κ : ℝ≥0∞,
    GenSlot (κ • (Measure.pi fun _ : Fin N => σ).withDensity (gasW (rieszG s b) (β / N)))
      (tagLawS σ s b β)

/-- **`ν_Y ≤ e^{A₀} σ`** (L2497 with `Z_Y ≥ e^{-CB}`, L2325), uniformly in the exterior. -/
def WSTagUpperStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L C₁ κ α : ℝ, ∃ A₀ : ℝ,
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
    ∀ (i : Fin N) (X : Fin N → OneParticle d) (T : Set (OneParticle d)), MeasurableSet T →
      tagLawS (bpRef b) s bds β i X T ≤ ENNReal.ofReal (Real.exp A₀) * bpRef b T

/-- **Block Poincaré inequality on the unclipped cube** `Q^S`, `Q = {|x - c|_∞ < ρ}` (L2494–L2497):
for a cluster `S` of bounded size, moved jointly, and an exterior event `A` (a function of
`X_{S^c}`) on which the exterior field is bounded on the closed cube, there is a block mean
`m(X_{S^c})` with `E_P[1_{A ∩ blk} |F - m|²] ≤ Kb ρ² E_P[1_{A ∩ blk} ∑_{k∈S} |∇_k F|²]`. -/
def WSBlockPoincareStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds → ∀ B L C₁ κ α : ℝ,
  ∀ (n₀ : ℕ) (Γ : ℝ), ∃ Kb : ℝ, 0 ≤ Kb ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
  ∀ F : ParticleConfig d N → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
  ∀ S : Finset (Fin N), S.card ≤ n₀ →
  ∀ (c : OneParticle d) (ρ : ℝ), 0 < ρ → ρ ≤ 1 → β / N * bds * ρ ^ (-s) ≤ Γ →
    (∀ z ∈ closedBall c (d * ρ), ∀ w ∈ closedBall c (d * ρ),
      Real.exp (b z) ≤ Real.exp 1 * Real.exp (b w)) →
  ∀ A : Set (Fin N → OneParticle d), MeasurableSet A →
    (∀ X Y : Fin N → OneParticle d, (∀ k ∉ S, X k = Y k) → (X ∈ A ↔ Y ∈ A)) →
    (∀ X ∈ A, ∀ y : OneParticle d, (∀ k, |y k - c k| ≤ ρ) →
      β / N * ∑ k ∈ Sᶜ, euG s bds y (X k) ≤ Γ) →
  ∃ mean : (Fin N → OneParticle d) → ℝ, Measurable mean ∧
    (∀ X Y : Fin N → OneParticle d, (∀ k ∉ S, X k = Y k) → mean X = mean Y) ∧
    ∫⁻ X, (A ∩ blkSet S c ρ).indicator
        (fun X => ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2)) X ∂wsPiLaw d N s bds β b ≤
      ENNReal.ofReal (Kb * ρ ^ 2) * ∫⁻ X, (A ∩ blkSet S c ρ).indicator
        (fun X => ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf X))) X ∂wsPiLaw d N s bds β b

/-- **One cell** (L2491–L2499): for a fixed dyadic `D` and enlargement `A`, the lower-integral grid
terms of the cell `κc` and `κc' ∼ κc or κc' = κc`, integrated on the local-bounds event and summed
over tags, are at most `C l²` times the energy of the labels in the enlarged cube. -/
def WSCellBlockStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∀ M₁ : ℕ, ∀ Cr : ℝ, ∃ D A : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ J : ℕ, ((2 : ℝ) ^ s) ^ J ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
    ∀ F : ParticleConfig d N → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
    ∀ κc κc' : Fin d → ℤ, κc' ∈ cellNbhd κc →
      ∑ i : Fin N, ∫⁻ X, {X : Fin N → OneParticle d | WSLocalBounds s J M₁ Cr i (cfgOf X)}.indicator
          (fun X => gridLow (bpRef b) s bds β F i X (J + D) κc κc') X ∂wsPiLaw d N s bds β b ≤
        ENNReal.ofReal (C * side (J + D) ^ 2) *
          ∫⁻ X, locEnergy F (J + D) A κc X ∂wsPiLaw d N s bds β b

end RieszPoincare.Providers.WSMobile
