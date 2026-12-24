module

public import RieszPoincare.Providers.SmoothCase.MiddleCore.Defs

@[expose] public section

set_option autoImplicit false

/-!
# Node interfaces for the core of `eq:middle` (source §2.5, L980–L1292)

One `Prop` per substantive graph node, on the project's carriers (`Configuration d N`,
`smoothLaw`, `CoordinateGradient`, `TorusPair.commonDeriv`) and the concrete objects of
`MiddleCore/Defs.lean` (`ψ_Q`, `n_Q`, `p_Q` of `Middle/`, the smoothed weight `w̃_Q`,
`h_Q = f √w̃_Q`, the profile `h`, `χ`, `R_x`, and the localized family).
Throughout `r = 2^{-j}`, `u = (d+s)/2`, `δ = (d-u)/2`, `J = 1+j`, `K_j = J^m` (`mexp`),
`ξ = 2+s-t`, `m_r = N r^u` (`mr`), `E = E_P(f)` (`energy`).

**Consumed by `middleIntegrated_of_parts` (MiddleCore/Assembly.lean):**
* `EqVStmt` — `eq:V` (L989–L1016; its proof contains `eq:middle#torus-green-bounds`).
* `FrequencyLimitStmt` — `eq:middle#frequency-limit` (L1070–L1078): `eq:general-second` for the
  full localized family (all `|k| ≥ K_j/r`).
* `MiddlepointStmt` — `eq:middlepoint` (L1234–L1247).
* `TestDerivativeCostsStmt` — `eq:middle#test-derivative-costs` (L1258–L1292).
`eq:middle#integrated-occupation-bound` (`IntegratedOccupationBoundStmt`, L1249–L1262) is
PROVED from the first three plus the audited torus `eq:first` (Assembly.lean).

First-order fields are quantified over every family `V_Q` with the `eq:V` properties
(`VProps`, constant `C_V`): the source's proofs of these nodes use only those properties.

**Advisory sub-nodes (stated here, not consumed by the assembly; consumers are the proofs of
the nodes above):** `TorusGreenBoundsStmt`, `CutoffProfileStmt`, `WeightedShellSumStmt`,
`WeightStmt` (smoothed weight), `PlainCovarianceStmt`, `CovStmt`, `CloseStmt`.
-/

open MeasureTheory Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

/-- `m_r (r^δ + K_j^{-ξ} + B K_j^{s+2} r^{u-s})`. -/
noncomputable def errMain (d : ℕ) (s B ξ : ℝ) (mexp N j : ℕ) : ℝ :=
  mr N ((d + s) / 2) j *
    ((((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) - (d + s) / 2) / 2) +
      ((1 + (j : ℝ)) ^ mexp) ^ (-ξ) +
      B * ((1 + (j : ℝ)) ^ mexp) ^ (s + 2) * (((2 : ℝ) ^ j)⁻¹) ^ ((d + s) / 2 - s))

/-! ## Nodes consumed by the assembly -/

/-- **`eq:V`** (L989–L993): for every cube `Q` of side `r = 2^{-j}` there is a smooth field
`V = ∇Δ^{-1}(ψ_Q - ∫ψ_Q)` with `div V = ψ_Q - ∫ψ_Q`, `|V| ≤ C R_x χ`, `|∇V| ≤ C χ`
(`C` depending only on `d`). -/
def EqVStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (j : ℕ) (κ' : Fin d → ℤ), ∃ V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d),
      VProps d j κ' C V

/-- **`eq:middle#frequency-limit`** (L1070–L1078): `eq:general-second` holds for the full
localized family `{v}` (all `k ∈ ℤ^d`, `|k| ≥ R`), with the family sums inside the
expectation: `E_P[F²(∑_v D_v div D_v - ∑_v D_v² U)] ≤ E_P[∑_v |D_v F|²]`, the left integrand
being integrable. -/
def FrequencyLimitStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a : ℝ) (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a)
    (ξ : ℝ) (_hξ : 0 < ξ) (_hξ2 : ξ < 2) (N : ℕ) (β : ℝ) (_hβ : 0 ≤ β)
    (b : UnitAddTorus (Fin d) → ℝ) (_hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)))
    (j : ℕ) (c : UnitAddTorus (Fin d)) (R : ℝ) (_hR : 1 ≤ R)
    (F : Configuration d N → ℝ) (_hF : F ∈ SmoothCore d N),
    Integrable (fun X => F X ^ 2 *
        (famDivDer (N := N) (locField d j c ξ R) X -
          famSecond (locField d j c ξ R) (Upot d s a N β b) X)) (smoothLaw d s a N β b) ∧
    ∫ X, F X ^ 2 * (famDivDer (N := N) (locField d j c ξ R) X -
        famSecond (locField d j c ξ R) (Upot d s a N β b) X) ∂(smoothLaw d s a N β b) ≤
      ∫ X, famSq (locField d j c ξ R) F X ∂(smoothLaw d s a N β b)

/-- **`eq:middlepoint`** (L1234–L1247): there is `a₀ > 0` (`eq:middle#first-order-gain-reservation`)
such that for every family of first-order fields with the `eq:V` bounds,
`∑_Q E_P[h_Q²(-D_V U - a₀ r^{2-ξ} ∑_v D_v² U + a₀ r^{2-ξ} ∑_v D_v div D_v)]
  ≥ -C m_r(r^δ + K_j^{-ξ} + B K_j^{s+2} r^{u-s}) - C(r² √(m_r E) + r J³)`. -/
def MiddlepointStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ η : ℝ, 0 < η → η < 1 / ((d + s) / 2) →
    ∀ t : ℝ, AdmT d s α t → ∀ mexp : ℕ, 2 < mexp * (2 + s - t) →
    ∀ CV : ℝ, 0 ≤ CV →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ) (β : ℝ) (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ)
          (f : Configuration d N → ℝ) (j : ℕ),
          InRange d s a B L κ α η r₀ N β b b₁ b₂ b₃ c₀ f j →
        ∀ V : (Fin d → ℤ) → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d),
          (∀ κ', VProps d j κ' CV (V κ')) →
          -(C * errMain d s B (2 + s - t) mexp N j +
              C * ((((2 : ℝ) ^ j)⁻¹) ^ 2 *
                  √(mr N ((d + s) / 2) j * energy f (smoothLaw d s a N β b)) +
                ((2 : ℝ) ^ j)⁻¹ * (1 + (j : ℝ)) ^ 3)) ≤
          ∑ κ' ∈ cellBox d j, ∫ X, hQ d ((d + s) / 2) j κ' f X ^ 2 *
              (-commonDeriv (V κ') (Upot d s a N β b) X -
                a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) *
                  famSecond (locField d j (cellCenter d j κ') (2 + s - t) (locRad mexp j))
                    (Upot d s a N β b) X +
                a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) *
                  famDivDer (N := N)
                    (locField d j (cellCenter d j κ') (2 + s - t) (locRad mexp j)) X)
            ∂(smoothLaw d s a N β b)

/-- **`eq:middle#test-derivative-costs`** (L1263–L1292): for every family of first-order fields
with the `eq:V` bounds,
`∑_Q (E_P|h_Q D_V h_Q| + r^{2-ξ} E_P ∑_v |D_v h_Q|²) ≤ C(r √(m_r E) + J³) + C(r² m_r E + J⁶)`. -/
def TestDerivativeCostsStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ η : ℝ, 0 < η → η < 1 / ((d + s) / 2) →
    ∀ t : ℝ, AdmT d s α t → ∀ mexp : ℕ, 2 < mexp * (2 + s - t) →
    ∀ CV : ℝ, 0 ≤ CV →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ) (β : ℝ) (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ)
          (f : Configuration d N → ℝ) (j : ℕ),
          InRange d s a B L κ α η r₀ N β b b₁ b₂ b₃ c₀ f j →
        ∀ V : (Fin d → ℤ) → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d),
          (∀ κ', VProps d j κ' CV (V κ')) →
          ∑ κ' ∈ cellBox d j,
              ((∫ X, |hQ d ((d + s) / 2) j κ' f X *
                  commonDeriv (V κ') (hQ d ((d + s) / 2) j κ' f) X| ∂(smoothLaw d s a N β b)) +
                (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) *
                  ∫ X, famSq (locField d j (cellCenter d j κ') (2 + s - t) (locRad mexp j))
                    (hQ d ((d + s) / 2) j κ' f) X ∂(smoothLaw d s a N β b)) ≤
            C * (((2 : ℝ) ^ j)⁻¹ *
                  √(mr N ((d + s) / 2) j * energy f (smoothLaw d s a N β b)) +
                (1 + (j : ℝ)) ^ 3) +
            C * ((((2 : ℝ) ^ j)⁻¹) ^ 2 * mr N ((d + s) / 2) j *
                  energy f (smoothLaw d s a N β b) + (1 + (j : ℝ)) ^ 6)

/-- **`eq:middle#integrated-occupation-bound`** (L1249–L1262), for the smoothed weights:
`∑_Q E_P[f² w̃_Q n_Q] ≤ C[N r^d + m_r(r^δ + K_j^{-ξ} + B K_j^{s+2} r^{u-s})]
  + C(r² √(m_r E) + r J³) + C ∑_Q (E_P|h_Q D_V h_Q| + r^{2-ξ} E_P ∑_v |D_v h_Q|²)`.
Proved in `MiddleCore/Assembly.lean` from `EqVStmt`-type fields, `FrequencyLimitStmt`,
`MiddlepointStmt` and the audited torus `eq:first`. -/
def IntegratedOccupationBoundStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ η : ℝ, 0 < η → η < 1 / ((d + s) / 2) →
    ∀ t : ℝ, AdmT d s α t → ∀ mexp : ℕ, 2 < mexp * (2 + s - t) →
    ∀ CV : ℝ, 0 ≤ CV →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ) (β : ℝ) (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ)
          (f : Configuration d N → ℝ) (j : ℕ),
          InRange d s a B L κ α η r₀ N β b b₁ b₂ b₃ c₀ f j →
        ∀ V : (Fin d → ℤ) → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d),
          (∀ κ', VProps d j κ' CV (V κ')) →
          ∑ κ' ∈ cellBox d j, ∫ X, f X ^ 2 * (wS d ((d + s) / 2) j X κ' * nQ d j κ' X)
              ∂(smoothLaw d s a N β b) ≤
            C * ((N : ℝ) * (((2 : ℝ) ^ j)⁻¹) ^ (d : ℝ) + errMain d s B (2 + s - t) mexp N j) +
            C * ((((2 : ℝ) ^ j)⁻¹) ^ 2 *
                  √(mr N ((d + s) / 2) j * energy f (smoothLaw d s a N β b)) +
                ((2 : ℝ) ^ j)⁻¹ * (1 + (j : ℝ)) ^ 3) +
            C * ∑ κ' ∈ cellBox d j,
              ((∫ X, |hQ d ((d + s) / 2) j κ' f X *
                  commonDeriv (V κ') (hQ d ((d + s) / 2) j κ' f) X| ∂(smoothLaw d s a N β b)) +
                (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t)) *
                  ∫ X, famSq (locField d j (cellCenter d j κ') (2 + s - t) (locRad mexp j))
                    (hQ d ((d + s) / 2) j κ' f) X ∂(smoothLaw d s a N β b))

/-! ## Advisory sub-nodes (not consumed by `middleIntegrated_of_parts`) -/

/-- The mean-zero torus Green function `G_Δ` with `Δ G_Δ = δ_0 - 1`: by the heat-kernel
representation `G_Δ = -∫_0^∞ (p_t - 1) dt` (L998–L1002) it is `-g_{d-2}` for the frozen
`RieszKernel` with `s = d-2`, `a = 1` (`Γ(1) = 1`). -/
noncomputable def greenT (d : ℕ) (x : UnitAddTorus (Fin d)) : ℝ :=
  -RieszKernel d ((d : ℝ) - 2) 1 0 x

/-- **`eq:middle#torus-green-bounds`** (L995–L1011): `|∇G_Δ(z)| ≤ C|z|^{1-d}`,
`|∇²G_Δ(z)| ≤ C|z|^{-d}` for the shortest lift `z ≠ 0` (`|z_a| ≤ 1/2`). Consumer: `EqVStmt`. -/
def TorusGreenBoundsStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 → (∀ a, |z a| ≤ 1 / 2) →
      ‖fderiv ℝ (fun y => greenT d (torusProj d y)) z‖ ≤ C * ‖z‖ ^ (1 - (d : ℝ)) ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => greenT d (torusProj d y))) z‖ ≤ C * ‖z‖ ^ (-(d : ℝ))

/-- **`eq:middle#cutoff-profile`** (L983–L988): `h` is smooth, `χ = h² ≍ (r/R_x)^d`,
`|∇h| ≤ C h/R_x`, `|∇²h| ≤ C h/R_x²`. Consumers: `EqVStmt`, `MiddlepointStmt`, `CovStmt`. -/
def CutoffProfileStmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧
    ∀ (j : ℕ) (c : UnitAddTorus (Fin d)),
      ContDiff ℝ ∞ (fun z => profH d j c (torusProj d z)) ∧
      ∀ z : EuclideanSpace ℝ (Fin d),
        C⁻¹ * (((2 : ℝ) ^ j)⁻¹ / RX j c (torusProj d z)) ^ d ≤ chiP d j c (torusProj d z) ∧
        chiP d j c (torusProj d z) ≤ C * (((2 : ℝ) ^ j)⁻¹ / RX j c (torusProj d z)) ^ d ∧
        ‖fderiv ℝ (fun z => profH d j c (torusProj d z)) z‖ ≤
          C * profH d j c (torusProj d z) / RX j c (torusProj d z) ∧
        ‖fderiv ℝ (fderiv ℝ (fun z => profH d j c (torusProj d z))) z‖ ≤
          C * profH d j c (torusProj d z) / RX j c (torusProj d z) ^ 2

/-- **`eq:middle#weighted-shell-sum`** (L1018–L1028): for `0 ≤ σ < d - u`,
`∑_i χ_i R_i^σ ≤ C_σ L_{X_N} m_r r^σ`. Consumers: `MiddlepointStmt`, `TestDerivativeCostsStmt`. -/
def WeightedShellSumStmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ u σ : ℝ, 0 ≤ u → 0 ≤ σ → σ < (d : ℝ) - u →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ) (c : UnitAddTorus (Fin d)) (X : Configuration d N),
      ∑ i, chiP d j c (X i) * RX j c (X i) ^ σ ≤
        C * Lx d u j X * mr N u j * (((2 : ℝ) ^ j)⁻¹) ^ σ

/-- **`eq:weight`** (L968–L979), for the smoothed weight: `∑_i |∇_i log w̃_Q| ≤ C J³ L̃ / r`.
Consumers: `MiddlepointStmt`, `TestDerivativeCostsStmt`. -/
def WeightStmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ u : ℝ, 0 ≤ u → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N j : ℕ) (κ' : Fin d → ℤ) (X : Configuration d N), 1 ≤ N →
      ∑ i : Fin N, √(∑ a : Fin d,
          CoordinateGradient (fun X => Real.log (wS d u j X κ')) X (i, a) ^ 2) ≤
        C * (1 + (j : ℝ)) ^ 3 * LxS d u j X / ((2 : ℝ) ^ j)⁻¹

/-- `a_j = (1 - 1/d) ∑_{|k| ≥ R} |k|^{-(d+ξ)}`. -/
noncomputable def aJ (d : ℕ) (ξ R : ℝ) : ℝ :=
  (1 - 1 / (d : ℝ)) * ∑' k : HighFreq d R, rieszWeight d ξ k.1

/-- **`eq:plain-covariance`** (L1041–L1058) for the localized family: with `x = π(z)`,
`∑_v ⟨v(x), e⟩² = a_j h² |e|²`, `∑_v (v·∇)v = a_j h ∇h`, `∑_v v·∇div v = a_j h Δh`, and
`0 ≤ a_j ≤ C R^{-ξ}` (`= C (r/K_j)^ξ` for `R = K_j/r`). Consumers: `CovStmt`,
`MiddlepointStmt`. -/
def PlainCovarianceStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ξ : ℝ, 0 < ξ → ξ < 2 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (j : ℕ) (c : UnitAddTorus (Fin d)) (R : ℝ), 1 ≤ R →
      0 ≤ aJ d ξ R ∧ aJ d ξ R ≤ C * R ^ (-ξ) ∧
      ∀ z : EuclideanSpace ℝ (Fin d),
        (∀ e : EuclideanSpace ℝ (Fin d),
          HasSum (fun v => inner ℝ (locField d j c ξ R v (torusProj d z)) e ^ 2)
            (aJ d ξ R * profH d j c (torusProj d z) ^ 2 * ‖e‖ ^ 2)) ∧
        HasSum (fun v => fderiv ℝ (fun y => locField d j c ξ R v (torusProj d y)) z
            (locField d j c ξ R v (torusProj d z)))
          ((aJ d ξ R * profH d j c (torusProj d z)) •
            gradient (fun y => profH d j c (torusProj d y)) z) ∧
        HasSum (fun v => fderiv ℝ (fun y => torusDiv (locField d j c ξ R v) (torusProj d y)) z
            (locField d j c ξ R v (torusProj d z)))
          (aJ d ξ R * profH d j c (torusProj d z) *
            ∑ a, fderiv ℝ (fderiv ℝ (fun y => profH d j c (torusProj d y))) z
              (EuclideanSpace.single a 1) (EuclideanSpace.single a 1))

/-- **`eq:cov`** (L1059–L1068) for the localized family with `R = K_j/r`:
`tr A ≤ C r^ξ K_j^{-ξ} χ`, `|W| ≤ C r^{ξ-1} K_j^{-ξ} χ`,
`|∇W| + |∑_v v·∇div v| ≤ C r^{ξ-2} K_j^{-ξ} χ`. Consumers: `MiddlepointStmt`,
`TestDerivativeCostsStmt`, `FrequencyLimitStmt`. -/
def CovStmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ξ : ℝ, 0 < ξ → ξ < 2 → ∀ mexp : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (j : ℕ) (c : UnitAddTorus (Fin d)) (z : EuclideanSpace ℝ (Fin d)),
      let v := locField d j c ξ (locRad mexp j)
      let W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y =>
        ∑' i, fderiv ℝ (fun y' => v i (torusProj d y')) y (v i (torusProj d y))
      let ρK := (((2 : ℝ) ^ j)⁻¹) ^ ξ * ((1 + (j : ℝ)) ^ mexp) ^ (-ξ)
      ∑' i, ‖v i (torusProj d z)‖ ^ 2 ≤ C * ρK * chiP d j c (torusProj d z) ∧
      ‖W z‖ ≤ C * ρK / ((2 : ℝ) ^ j)⁻¹ * chiP d j c (torusProj d z) ∧
      ‖fderiv ℝ W z‖ +
          |∑' i, fderiv ℝ (fun y => torusDiv (v i) (torusProj d y)) z (v i (torusProj d z))| ≤
        C * ρK / (((2 : ℝ) ^ j)⁻¹) ^ 2 * chiP d j c (torusProj d z)

/-- **`eq:close`** (L1080–L1104): there are `c₁, c > 0` such that for the lifted periodic Riesz
kernel `G`, every centre, every `x ∈ ℝ^d` and `0 < |z| ≤ c₁ r/K_j` (`y = x - z`),
`D²G(z) : ∑_v (v(x) - v(y))^{⊗2} + ∇G(z)·(W(x) - W(y)) ≤ -c χ(x) |z|^{-t}`.
Consumer: `MiddlepointStmt`. -/
def CloseStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a : ℝ) (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a)
    (t : ℝ) (_hst : s < t) (_htd : t < (d : ℝ)) (mexp : ℕ),
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (j : ℕ) (cc : UnitAddTorus (Fin d)) (x z : EuclideanSpace ℝ (Fin d)),
        0 < ‖z‖ → ‖z‖ ≤ c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp →
        let v := locField d j cc (2 + s - t) (locRad mexp j)
        let G : EuclideanSpace ℝ (Fin d) → ℝ := fun y => RieszKernel d s a 0 (torusProj d y)
        let W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y =>
          ∑' i, fderiv ℝ (fun y' => v i (torusProj d y')) y (v i (torusProj d y))
        (∑' i, fderiv ℝ (fderiv ℝ G) z
            (v i (torusProj d x) - v i (torusProj d (x - z)))
            (v i (torusProj d x) - v i (torusProj d (x - z)))) +
          fderiv ℝ G z (W x - W (x - z)) ≤
        -c * chiP d j cc (torusProj d x) * ‖z‖ ^ (-t)

end RieszPoincare.Providers.SmoothCase.MiddleCore
