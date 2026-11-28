import RieszPoincare.Providers.EuclidCondVar.AdmissibleLocal

/-!
# Interfaces for `pr:euclidean-bulk#mobile-block-poincare` (E-22)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.3, L2491–L2499.
Graph node: `pr:euclidean-bulk#mobile-block-poincare` (target `MobileBlockStmt`, E-13 interface).

INTERNAL PROVIDER STATEMENTS (no frozen counterpart; never presented as the source node).

* `supCube c ρ = {x : |x - c|_∞ < ρ}` (the cubes `Q_j^0` of side `2ρ` about the center of `C`);
* `blkSet S c ρ = {X : X_k ∈ supCube c ρ for k ∈ S}` (the mobile restriction `X_S ∈ Q^S`);
* `SlotStmt` (L2493–L2494, "the tagged law is `ν_Y`"): the label-`i` disintegration
  `E_{P^Ω}[R ∫ G(X^{i→x}) dν_Y(x)] = E_{P^Ω}[R G]` for `R` not depending on `x_i`;
* `BlockPoincareStmt` (L2494–L2497): for a label set `S` of bounded size, an exterior event `A`
  depending only on `X_{S^c}` on which the exterior field is bounded on the closed cube, there is
  a block mean `m(X_{S^c})` with
  `E_{P^Ω}[1_{A ∩ blk} |F - m|²] ≤ K ρ² E_{P^Ω}[1_{A ∩ blk} ∑_{k∈S} |∇_k F|²]`
  (the mobile conditional coefficient is at most `C l²`, by `lem:periodic-bulk-cube` and its
  rectangular extension with the bounded multiplier ratio).

`Assembly.lean` proves `MobileBlockStmt` from `SlotStmt` and `BlockPoincareStmt`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore

/-- The open sup-cube `{x : |x - c|_∞ < ρ}`. -/
def supCube {d : ℕ} (c : OneParticle d) (ρ : ℝ) : Set (OneParticle d) :=
  {x | ∀ k, |x k - c k| < ρ}

/-- The mobile restriction `X_S ∈ (supCube c ρ)^S`. -/
def blkSet {d N : ℕ} (S : Finset (Fin N)) (c : OneParticle d) (ρ : ℝ) :
    Set (Fin N → OneParticle d) :=
  {X | ∀ k ∈ S, X k ∈ supCube c ρ}

/-- **Slot disintegration** (label `i` under `P^Ω` has conditional law `ν_Y`, `Y = X_{-i}`). -/
def SlotStmt : Prop :=
  ∀ (d N : ℕ) (s b β : ℝ) (q : OneParticle d → ℝ), 1 ≤ d → 1 ≤ N → 0 < s → 0 < b → 0 ≤ β →
    (∀ x, 0 < q x) → ∫ x, q x = 1 → Measurable q →
    refLaw q (openCube d (bulkRadius N)) ≠ 0 →
  ∀ (i : Fin N) (R G : (Fin N → OneParticle d) → ℝ≥0∞), Measurable R → Measurable G →
    (∀ X y, R (Function.update X i y) = R X) →
    ∫⁻ X, R X * ∫⁻ x, G (Function.update X i x) ∂tagLaw d N s b β q i X
        ∂cubeLaw d N s b β q =
      ∫⁻ X, R X * G X ∂cubeLaw d N s b β q

/-- **Block Poincaré inequality** for the mobile conditional law on `Q^S` (L2494–L2497), in the
integrated (unnormalised) form. -/
def BlockPoincareStmt : Prop :=
  ∀ (d : ℕ) (s b B u : ℝ) (𝒬 : Set (OneParticle d → ℝ)) (qh Cg CP m : ℝ),
    BulkSetting d s b u 𝒬 qh Cg CP m →
  ∀ (n₀ : ℕ) (Γ : ℝ), ∃ Kb : ℝ, 0 ≤ Kb ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ q ∈ 𝒬,
  ∀ F : ParticleConfig d N → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
  ∀ S : Finset (Fin N), S.card ≤ n₀ →
  ∀ (c : OneParticle d) (ρ : ℝ), 0 < ρ → ρ ≤ 1 → (∀ k, |c k| ≤ bulkRadius N) →
    β / N * b * ρ ^ (-s) ≤ Γ →
    (∀ z ∈ closedBall c (d * ρ), ∀ w ∈ closedBall c (d * ρ), q z ≤ Real.exp 1 * q w) →
  ∀ A : Set (Fin N → OneParticle d), MeasurableSet A →
    (∀ X Y : Fin N → OneParticle d, (∀ k ∉ S, X k = Y k) → (X ∈ A ↔ Y ∈ A)) →
    (∀ X ∈ A, ∀ y : OneParticle d, (∀ k, |y k - c k| ≤ ρ) →
      β / N * ∑ k ∈ Sᶜ, euG s b y (X k) ≤ Γ) →
  ∃ mean : (Fin N → OneParticle d) → ℝ, Measurable mean ∧
    (∀ X Y : Fin N → OneParticle d, (∀ k ∉ S, X k = Y k) → mean X = mean Y) ∧
    ∫⁻ X, (A ∩ blkSet S c ρ).indicator
        (fun X => ENNReal.ofReal ((F (cfgOf X) - mean X) ^ 2)) X ∂cubeLaw d N s b β q ≤
      ENNReal.ofReal (Kb * ρ ^ 2) * ∫⁻ X, (A ∩ blkSet S c ρ).indicator
        (fun X => ENNReal.ofReal (∑ k ∈ S, labelGradSq F k (cfgOf X))) X ∂cubeLaw d N s b β q

end RieszPoincare.Providers.EuclidMobile
