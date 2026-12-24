module

public import RieszPoincare.Providers.SmoothCase.Micro.LevelSum
public import RieszPoincare.Providers.PeriodicBulk.Assembly5.Geometry
public import RieszPoincare.Providers.PeriodicBulk.Assembly3.BlockDisint

@[expose] public section

set_option autoImplicit false

/-!
# `eq:microsum`, per-level estimate: node interfaces (source `sec:micro` L1443–L1530)

INTERNAL PROVIDER STATEMENTS (no frozen counterpart). One `Prop` per substantive remaining node of
the per-level estimate `Micro.MicroLevelStmt` (L1521–L1530); `MicroLevel.Assembly` proves
`microLevel_of_parts : WidthsStmt → ApplyDiluteStmt → ViolationProbStmt → MicroLevelStmt`
(the unconditioning `eq:microsum#unconditioning`, L1515–L1530, is the assembly itself).

## Carriers (all on `Configuration d N = Fin N → 𝕋^d`, sup-norm `‖·‖` of `𝕋^d`)

* `r = 2^{-j}` the violation level; `u = (d+s)/2`; `α_mic = z/η`.
* `tileLevel α j = ⌊α j⌋₊`, `ell α j = 2^{-tileLevel α j}`: the dyadic `ℓ ∈ [r^α, 2r^α)` (L1421).
* Tiles `T` (L1443): the level-`i` dyadic cells, `i = tileLevel`, indexed by
  `x : Fin d → Fin (2^i)`, with centre `cen i x` (`PeriodicBulk.Assembly5.cen`); the cell of a
  point is `cellN i` (`PeriodicBulk.Assembly4.cellN`).
* `J_w` (L1443–L1444): the closed sup-ball of radius `w/2` about the tile centre, `w ∈ [3ℓ, 4ℓ]`;
  `U_T`: the closed sup-ball of radius `ρU = C_U ℓ / 2`.
* `mobileSet c ρ X = {k : ‖X_k - c‖ ≤ ρ}`: the mobile labels (those in `J_w`, L1473).
* `tileViol … j i x` (`A_T`, L1496): some level-`j` cell inside the tile `x` holds more than
  `k(r) = torusCap K M N u j` labels.
* `permitted` (L1452–L1478): the permitted conditioning data, in GEOMETRIC form:
  (i) mobile count `n ≤ nmax` (`= C₁ D`);
  (ii) every exterior site in `U_T` is at sup-distance `≥ δ` (`= c₀ ℓ / D`) from `J_w`;
  (iii) the exterior labels obey every allowance `k(2^{-i'})`, `i' < j` (strictly coarser levels).
  ROUTE NOTE: the source calls the data permitted when `n ≤ CD` and the two exterior-field bounds
  (L1465–L1470) hold; the source derives those bounds from exactly (ii), (iii) (L1452–L1472), so we
  condition on (i)–(iii), which depend only on the mobile set and the exterior (as the source
  requires, L1475) and are measurable. The field bounds are `ExteriorFieldStmt`.
* `D = 1 + N ℓ^u` (L1424).

## Nodes

* `TileGeometryStmt` — `eq:microsum#tile-geometry` (L1446–L1450): on `F(r)` every sup-ball of
  radius `v ≥ r` contains at most `C(1 + N v^u)` labels (source: `v ≥ ℓ`; `ℓ ≥ r`).
* `WidthsStmt` — `eq:microsum#tile-geometry` + `eq:microsum#permitted-conditioning` (L1452–L1457,
  L1476–L1477): on `F(r)`, for every tile, the widths `w ∈ [3ℓ,4ℓ]` giving permitted data have
  Lebesgue measure `≥ ℓ/2`.
* `ExteriorFieldStmt` — `eq:microsum#exterior-field` (L1458–L1472): on permitted data the
  exterior field `N⁻¹ ∑_{k ext} g(· - X_k)` oscillates on `J_w` by at most
  `C (D^{s+1} + D)/(N ℓ^s)` (near part `≤ C D^{s+1}/(Nℓ^s)`, far part `≤ C D/(Nℓ^s)`).
* `ApplyDiluteStmt` — `eq:microsum#apply-dilute` (with `#permitted-conditioning`, L1478–L1495):
  on permitted data with `n ≥ 1` mobile labels, the Gibbs conditional of the mobile labels on
  `J_w^S` has Poincaré coefficient `C w²` for symmetric tests and density `≤ C` relative to iid
  uniform positions on `J_w`.
* `ViolationProbStmt` — `eq:microsum#violation-probability` (L1496–L1506): for a conditional
  weight with density `≤ C₂` relative to iid uniform on `J_w^S`, `n ≤ C₁ D`, the conditional
  probability of `A_T` is `≤ C (ℓ/r)^d [C (r/ℓ)^{d-u}]^M`.
-/

open MeasureTheory Finset

namespace RieszPoincare.Providers.SmoothCase.MicroLevel

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.PeriodicBulk
  RieszPoincare.Providers.PeriodicBulk.Assembly3 RieszPoincare.Providers.PeriodicBulk.Assembly4
  RieszPoincare.Providers.PeriodicBulk.Assembly5

variable {d N : ℕ}

/-- The tile level `i = ⌊α j⌋₊`, so `ℓ = 2^{-i} ∈ [r^α, 2 r^α)` for `r = 2^{-j}` (L1421). -/
noncomputable def tileLevel (αm : ℝ) (j : ℕ) : ℕ := ⌊αm * j⌋₊

/-- The tile side `ℓ = 2^{-tileLevel α j}` (L1421). -/
noncomputable def ell (αm : ℝ) (j : ℕ) : ℝ := ((2 : ℝ) ^ tileLevel αm j)⁻¹

/-- `D = 1 + N ℓ^u` (L1424). -/
noncomputable def Dpop (N : ℕ) (u ℓ : ℝ) : ℝ := 1 + N * ℓ ^ u

/-- The mobile labels: those in the closed sup-ball `J` of radius `ρ` about `c` (L1473). -/
noncomputable def mobileSet (c : UnitAddTorus (Fin d)) (ρ : ℝ) (X : Configuration d N) :
    Finset (Fin N) :=
  by classical exact univ.filter fun k => ‖X k - c‖ ≤ ρ

/-- The event `{Y : Y_k ∈ J for k ∈ S}` (`J` the closed sup-ball of radius `ρ` about `c`). -/
def mobileEvent (S : Finset (Fin N)) (c : UnitAddTorus (Fin d)) (ρ : ℝ) :
    Set (Configuration d N) :=
  {Y | ∀ k ∈ S, ‖Y k - c‖ ≤ ρ}

/-- `A_T` (L1496): some level-`j` cell inside the level-`i` tile `x` holds more than
`k(r) = torusCap K M N u j` labels. -/
def tileViol (K : ℝ) (M N : ℕ) (u : ℝ) (j i : ℕ) (x : Fin d → Fin (2 ^ i))
    (X : Configuration d N) : Prop :=
  ∃ κ : Fin d → ℤ, torusCap K M N u j <
    (by classical exact (univ.filter fun k =>
      torusIdx d j (X k) = κ ∧ cellN i (X k) = fun a => (x a : ℕ)).card)

/-- Permitted conditioning data, geometric form (L1452–L1478; see the module docstring):
(i) `|S| ≤ nmax`; (ii) exterior sites in `U_T` (radius `ρU`) are at distance `≥ δ` from `J_w`
(radius `ρ`); (iii) the exterior labels obey the allowances of all levels `i' < j`. -/
def permitted (K : ℝ) (M N : ℕ) (u : ℝ) (j : ℕ) (c : UnitAddTorus (Fin d)) (ρ ρU δ nmax : ℝ)
    (X : Configuration d N) : Prop :=
  ((mobileSet c ρ X).card : ℝ) ≤ nmax ∧
  (∀ k, ρ < ‖X k - c‖ → ‖X k - c‖ ≤ ρU → ρ + δ ≤ ‖X k - c‖) ∧
  ∀ i < j, ∀ κ : Fin d → ℤ,
    (by classical exact (univ.filter fun k => ρ < ‖X k - c‖ ∧ torusIdx d i (X k) = κ).card)
      ≤ torusCap K M N u i

/-- **`eq:microsum#tile-geometry`, populations** (L1446–L1450): on `F(r)`, `r = 2^{-j}`, every
closed sup-ball of radius `v ≥ r` contains at most `C (1 + N v^u)` labels. -/
def TileGeometryStmt : Prop :=
  ∀ (d : ℕ) (u K : ℝ) (M : ℕ), 0 < u → 0 ≤ K →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ) (X : Configuration d N), X ∈ firstViol d K M N u j →
      ∀ (y : UnitAddTorus (Fin d)) (v : ℝ), ((2 : ℝ) ^ j)⁻¹ ≤ v →
        (((univ.filter fun k => ‖X k - y‖ ≤ v).card : ℕ) : ℝ) ≤ C * (1 + N * v ^ u)

/-- **Half the widths give permitted data** (`eq:microsum#tile-geometry` L1452–L1457 and
`eq:microsum#permitted-conditioning` L1476–L1477): for every `U_T` factor `C_U ≥ 5` there are
`c₀ > 0`, `C₁ ≥ 0` such that on `F(r)`, for every tile, the widths `w ∈ [3ℓ, 4ℓ]` whose data are
permitted (with `δ = c₀ ℓ / D`, `nmax = C₁ D`) have Lebesgue measure at least `ℓ/2`. -/
def WidthsStmt : Prop :=
  ∀ (d : ℕ) (u K αm C_U : ℝ) (M : ℕ), 0 < u → 0 ≤ K → 0 < αm → αm < 1 → 5 ≤ C_U →
    ∃ c₀ C₁ : ℝ, 0 < c₀ ∧ 0 ≤ C₁ ∧ ∀ (N j : ℕ) (X : Configuration d N),
      X ∈ firstViol d K M N u j → ∀ x : Fin d → Fin (2 ^ tileLevel αm j),
        ENNReal.ofReal (ell αm j / 2) ≤ volume {w : ℝ | w ∈ Set.Icc (3 * ell αm j) (4 * ell αm j) ∧
          permitted K M N u j (cen (tileLevel αm j) fun a => (x a : ℕ)) (w / 2)
            (C_U * ell αm j / 2) (c₀ * ell αm j / Dpop N u (ell αm j))
            (C₁ * Dpop N u (ell αm j)) X}

/-- **`eq:microsum#exterior-field`** (L1458–L1472): on permitted data the exterior field
`N⁻¹ ∑_{k ∉ J_w} g(y - X_k)` (`g` the periodic Riesz kernel) oscillates on `J_w` by at most
`C (D^{s+1} + D)/(N ℓ^s)` (the near part, sup `≤ C D^{s+1}/(N ℓ^s)` after the shift `G = g + c`,
plus the far part, oscillation `≤ C D/(N ℓ^s)`), for all large `N` and retained microscopic `r`.
(`β ≤ B` multiplies this by `B`.) -/
def ExteriorFieldStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a K : ℝ) (M : ℕ) (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ))
    (_ha : 0 < a) (_hK : 0 ≤ K),
    ∀ z η : ℝ, (2 * s + 3) / ((2 * s + 3 + 1) * ((d + s) / 2) - s) < z → z < η →
      η < 1 / ((d + s) / 2) →
    ∀ c₀ C₁ C_U : ℝ, 0 < c₀ → 0 ≤ C₁ → 5 ≤ C_U →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ j : ℕ, j ≤ hLevel s N → ((2 : ℝ) ^ j)⁻¹ ≤ (N : ℝ) ^ (-η) →
      ∀ (x : Fin d → Fin (2 ^ tileLevel (z / η) j)) (w : ℝ),
        w ∈ Set.Icc (3 * ell (z / η) j) (4 * ell (z / η) j) →
      ∀ X : Configuration d N,
        permitted K M N ((d + s) / 2) j (cen (tileLevel (z / η) j) fun a => (x a : ℕ)) (w / 2)
          (C_U * ell (z / η) j / 2)
          (c₀ * ell (z / η) j / Dpop N ((d + s) / 2) (ell (z / η) j))
          (C₁ * Dpop N ((d + s) / 2) (ell (z / η) j)) X →
      ∀ y y' : UnitAddTorus (Fin d),
        ‖y - cen (tileLevel (z / η) j) (fun a => (x a : ℕ))‖ ≤ w / 2 →
        ‖y' - cen (tileLevel (z / η) j) (fun a => (x a : ℕ))‖ ≤ w / 2 →
        (N : ℝ)⁻¹ * ∑ k ∈ univ.filter (fun k =>
            w / 2 < ‖X k - cen (tileLevel (z / η) j) (fun a => (x a : ℕ))‖),
          (RieszKernel d s a 0 (y - X k) - RieszKernel d s a 0 (y' - X k)) ≤
        C * (Dpop N ((d + s) / 2) (ell (z / η) j) ^ (s + 1) +
            Dpop N ((d + s) / 2) (ell (z / η) j)) / (N * ell (z / η) j ^ s)

/-- **`eq:microsum#apply-dilute`** (L1478–L1495, with `#permitted-conditioning`): for every choice
of the permitted-data constants, for all large `N`, retained microscopic `r = 2^{-j}`, tiles,
widths `w ∈ [3ℓ, 4ℓ]`, and permitted data with mobile set `S ≠ ∅`, the Gibbs conditional of the
mobile labels on `J_w^S` (unnormalised weight `Y ↦ W(X^{S←Y})` on `mobileEvent`) has
(a) Poincaré coefficient `C w²` for symmetric tests, and
(b) density `≤ C` relative to iid uniform positions in `J_w` (`|J_w| = w^d`). -/
def ApplyDiluteStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α K : ℝ) (M : ℕ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L) (_hK : 0 ≤ K),
    ∀ z η : ℝ, (2 * s + 3) / ((2 * s + 3 + 1) * ((d + s) / 2) - s) < z → z < η →
      η < 1 / ((d + s) / 2) →
    ∀ c₀ C₁ C_U : ℝ, 0 < c₀ → 0 ≤ C₁ → 5 ≤ C_U →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀' : ℝ),
        SmoothRef d s L κ α b b₁ b₂ b₃ c₀' →
      ∀ j : ℕ, j ≤ hLevel s N → ((2 : ℝ) ^ j)⁻¹ ≤ (N : ℝ) ^ (-η) →
      ∀ (x : Fin d → Fin (2 ^ tileLevel (z / η) j)) (w : ℝ),
        w ∈ Set.Icc (3 * ell (z / η) j) (4 * ell (z / η) j) →
      ∀ (S : Finset (Fin N)), 1 ≤ S.card → ∀ X : Configuration d N,
        mobileSet (cen (tileLevel (z / η) j) fun a => (x a : ℕ)) (w / 2) X = S →
        permitted K M N ((d + s) / 2) j (cen (tileLevel (z / η) j) fun a => (x a : ℕ)) (w / 2)
          (C_U * ell (z / η) j / 2)
          (c₀ * ell (z / η) j / Dpop N ((d + s) / 2) (ell (z / η) j))
          (C₁ * Dpop N ((d + s) / 2) (ell (z / η) j)) X →
      let W := GibbsWeight (RieszKernel d s a 0) (fun y => Real.exp (b y)) β
      let E := mobileEvent S (cen (tileLevel (z / η) j) fun a => (x a : ℕ)) (w / 2)
      (∀ f ∈ SmoothCore d N, (∀ (σ : Equiv.Perm (Fin N)) (Z : Configuration d N),
          f (Z ∘ σ) = f Z) →
        ∫ Y in E, (f (blockMerge S X Y) -
            (∫ Y' in E, f (blockMerge S X Y') * W (blockMerge S X Y')) /
              ∫ Y' in E, W (blockMerge S X Y')) ^ 2 * W (blockMerge S X Y) ≤
          C * w ^ 2 * ∫ Y in E,
            (∑ k ∈ S, ∑ a' : Fin d, (CoordinateGradient f (blockMerge S X Y) (k, a')) ^ 2) *
              W (blockMerge S X Y)) ∧
      ∀ Y ∈ E, (w ^ d) ^ S.card * W (blockMerge S X Y) ≤
        C * ∫ Y' in E, W (blockMerge S X Y')

/-- **`eq:microsum#violation-probability`** (L1496–L1506): if the exterior lies outside `J_w`,
`n = |S| ≤ C₁ D`, and the conditional weight `ψ` of the mobile labels has density `≤ C₂` relative
to iid uniform positions on `J_w` (`|J_w| = w^d`), then for all large `N` and retained
`r = 2^{-j} ≤ N^{-η}`: `P(A_T | data) ≤ C (ℓ/r)^d [C (r/ℓ)^{d-u}]^M =: p(r)`. -/
def ViolationProbStmt : Prop :=
  ∀ (d : ℕ) (s K : ℝ) (M : ℕ), 0 < s → s < (d : ℝ) → 0 < K → 1 ≤ M →
    ∀ z η : ℝ, 0 < z → z < η → ∀ C₁ C₂ : ℝ, 0 ≤ C₁ → 0 ≤ C₂ →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ j : ℕ, ((2 : ℝ) ^ j)⁻¹ ≤ (N : ℝ) ^ (-η) →
      ∀ (x : Fin d → Fin (2 ^ tileLevel (z / η) j)) (w : ℝ),
        w ∈ Set.Icc (3 * ell (z / η) j) (4 * ell (z / η) j) →
      ∀ (S : Finset (Fin N)), (S.card : ℝ) ≤ C₁ * Dpop N ((d + s) / 2) (ell (z / η) j) →
      ∀ X : Configuration d N,
        (∀ k ∉ S, w / 2 < ‖X k - cen (tileLevel (z / η) j) fun a => (x a : ℕ)‖) →
      ∀ ψ : Configuration d N → ℝ, Measurable ψ → (∀ Y, 0 ≤ ψ Y) →
        (∀ Y ∈ mobileEvent S (cen (tileLevel (z / η) j) fun a => (x a : ℕ)) (w / 2),
          (w ^ d) ^ S.card * ψ Y ≤
            C₂ * ∫ Y' in mobileEvent S (cen (tileLevel (z / η) j) fun a => (x a : ℕ)) (w / 2),
              ψ Y') →
        ∫ Y in mobileEvent S (cen (tileLevel (z / η) j) fun a => (x a : ℕ)) (w / 2) ∩
            {Y | tileViol K M N ((d + s) / 2) j (tileLevel (z / η) j) x (blockMerge S X Y)},
          ψ Y ≤
        C * (ell (z / η) j / ((2 : ℝ) ^ j)⁻¹) ^ d *
          (C * (((2 : ℝ) ^ j)⁻¹ / ell (z / η) j) ^ ((d : ℝ) - (d + s) / 2)) ^ M *
          ∫ Y in mobileEvent S (cen (tileLevel (z / η) j) fun a => (x a : ℕ)) (w / 2), ψ Y

end RieszPoincare.Providers.SmoothCase.MicroLevel
