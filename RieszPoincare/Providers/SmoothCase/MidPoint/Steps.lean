module

public import RieszPoincare.Providers.SmoothCase.MiddleCore.Assembly
public import RieszPoincare.Providers.TorusPair.RegTorusDist

@[expose] public section

set_option autoImplicit false

/-!
# `eq:middlepoint`: one `Prop` per source step, and the assembly

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §2.5,
L1080–L1247 (`eq:close`, `eq:middle#first-order-gain-reservation`, `#band-pair-cost`,
`#far-pair-cost`, `#close-background-source`, `#band-far-background-source`,
`#background-test-derivative-terms`, `eq:plain-covariance`, `eq:middlepoint`).

Throughout `r = 2^{-j}`, `u = (d+s)/2`, `δ = (d-u)/2`, `J = 1+j`, `K = J^m`, `ξ = 2+s-t`,
`λ = a₀ r^{2-ξ}`, `ρ_{ik} = |x_i - x_k|` (torus distance, `‖shortLift (x_i - x_k)‖`).

**Steps (open unless stated):**
* `RewriteStep` — the middlepoint bracket `-D_V U - λ∑_v D_v²U + λ∑_v D_v div D_v` is, at
  every collision-free `X`, a sum of one-body terms (`V·∇b`, the second variation
  `a Δb_ℓ + ½∇a·∇b_ℓ` with `a = λ a_J h²` for `ℓ = 1,2,3`, and `λ a_J h Δh`; closed forms by
  `eq:plain-covariance`) plus `β/N ∑_{i<k}` of the pair term `pairTerm` (L1080–L1110).
* `CloseStep` — `eq:close` together with `eq:middle#first-order-gain-reservation`
  (L1080–L1110): for `0 < ρ ≤ c₁ r/K` the pair term is at least `c_g r^{t-s} χ(x) ρ^{-t}`.
* `BandStep` — `eq:middle#band-pair-cost` (L1112–L1121).
* `FarStep` — `eq:middle#far-pair-cost` (L1123–L1145).
* `OneBodyStep` — the first-order background `V·∇b`, the `b₁` second variation and the
  divergence term `λ∑_v v·∇div v` (L1147–L1156, L1197–L1199, L1227–L1233).
* `BackgroundIBPStep` — the `b₂, b₃` second variation after integration by parts, with the
  close pairs absorbed by the reserved gain (`#close-background-source`), band/far background
  pair sources (`#band-far-background-source`) and the test-derivative terms
  (`#background-test-derivative-terms`) (L1156–L1226).

**Proved here:** `middlepoint_of_steps : RewriteStep → CloseStep → BandStep → FarStep →
OneBodyStep → BackgroundIBPStep → FrequencyLimitStmt → MiddlepointStmt`.
`FrequencyLimitStmt` is used only for the integrability of `h_Q²(∑_v D_v div D_v - ∑_v D_v²U)`
(the full localized family after the frequency limit, L1071–L1078).
-/

open MeasureTheory Finset Real Filter
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Lifted objects -/

/-- The lifted periodic Riesz kernel `G = g ∘ π`. -/
noncomputable def kerL (d : ℕ) (s a : ℝ) (y : E d) : ℝ := RieszKernel d s a 0 (torusProj d y)

/-- The lifted profile `h ∘ π`. -/
noncomputable def profL (d j : ℕ) (c : UnitAddTorus (Fin d)) (y : E d) : ℝ :=
  profH d j c (torusProj d y)

/-- The Laplacian `ΔF(y) = ∑_a D²F(y)(e_a, e_a)`. -/
noncomputable def laplL (F : (E d) → ℝ) (y : E d) : ℝ :=
  ∑ a, fderiv ℝ (fderiv ℝ F) y (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)

/-- `W = ∑_v (v·∇)v` of the localized family, on the lift. -/
noncomputable def accW (d j : ℕ) (c : UnitAddTorus (Fin d)) (ξ R : ℝ) (y : E d) : E d :=
  ∑' i, fderiv ℝ (fun y' => locField d j c ξ R i (torusProj d y')) y
    (locField d j c ξ R i (torusProj d y))

/-- The pair term of the middlepoint bracket for the pair `(x, y = x - z)`:
`-∇G(z)·(V(x) - V(y)) - λ[D²G(z) : ∑_v (v(x) - v(y))^{⊗2} + ∇G(z)·(W(x) - W(y))]`. -/
noncomputable def pairTerm (d j : ℕ) (c : UnitAddTorus (Fin d)) (s a ξ R lam : ℝ)
    (V : UnitAddTorus (Fin d) → E d) (x z : E d) : ℝ :=
  -fderiv ℝ (kerL d s a) z (V (torusProj d x) - V (torusProj d (x - z))) -
    lam * ((∑' i, fderiv ℝ (fderiv ℝ (kerL d s a)) z
        (locField d j c ξ R i (torusProj d x) - locField d j c ξ R i (torusProj d (x - z)))
        (locField d j c ξ R i (torusProj d x) - locField d j c ξ R i (torusProj d (x - z)))) +
      fderiv ℝ (kerL d s a) z (accW d j c ξ R x - accW d j c ξ R (x - z)))

/-- The scaled second variation of a background `F`: `a ΔF + ½∇a·∇F` with `a = λ a_J h²`,
i.e. `λ a_J (h² ΔF + h ∇h·∇F)`. -/
noncomputable def secVar (d j : ℕ) (c : UnitAddTorus (Fin d)) (ξ R lam : ℝ) (F : (E d) → ℝ)
    (y : E d) : ℝ :=
  lam * aJ d ξ R * (profL d j c y ^ 2 * laplL F y +
    profL d j c y * fderiv ℝ F y (gradient (profL d j c) y))

/-- The divergence term `λ ∑_v v·∇div v = λ a_J h Δh`. -/
noncomputable def divTerm (d j : ℕ) (c : UnitAddTorus (Fin d)) (ξ R lam : ℝ) (y : E d) : ℝ :=
  lam * aJ d ξ R * profL d j c y * laplL (profL d j c) y

/-- The first-order background term `V·∇F`. -/
noncomputable def firstTerm (V : UnitAddTorus (Fin d) → E d) (F : (E d) → ℝ) (y : E d) : ℝ :=
  fderiv ℝ F y (V (torusProj d y))

/-! ### Pair regions -/

/-- `ρ_{ik}`: the torus distance of `x_i, x_k`. -/
noncomputable def pairRho {N : ℕ} (X : Configuration d N) (i k : Fin N) : ℝ :=
  ‖shortLift d (X i - X k)‖

/-- The pair term of the cube `κ'` at the pair `(i, k)`. -/
noncomputable def pairAt (d j : ℕ) (κ' : Fin d → ℤ) (s a t : ℝ) (mexp : ℕ) (a₀ : ℝ)
    (V : UnitAddTorus (Fin d) → E d) {N : ℕ} (X : Configuration d N) (i k : Fin N) : ℝ :=
  pairTerm d j (cellCenter d j κ') s a (2 + s - t) (locRad mexp j)
    (a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t))) V (torusRep d (X i)) (shortLift d (X i - X k))

/-- The reserved close-pair gain `N⁻¹ ∑_{i<k, ρ ≤ c₁ r/K} r^{t-s} χ(x_i) ρ^{-t}`. -/
noncomputable def closeGain (d j : ℕ) (c : UnitAddTorus (Fin d)) (s t c₁ : ℝ) (mexp : ℕ)
    {N : ℕ} (X : Configuration d N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, ∑ k, if i < k then
    (if pairRho X i k ≤ c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp then
      (((2 : ℝ) ^ j)⁻¹) ^ (t - s) * chiP d j c (X i) * pairRho X i k ^ (-t) else 0) else 0

/-- `∑_{i<k, c₁ r/K < ρ ≤ c₁ r} |F_{ik}|` (the added band). -/
noncomputable def bandAbs (j mexp : ℕ) (c₁ : ℝ) {N : ℕ} (X : Configuration d N)
    (F : Fin N → Fin N → ℝ) : ℝ :=
  ∑ i, ∑ k, if i < k then
    (if c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp < pairRho X i k then
      (if pairRho X i k ≤ c₁ * ((2 : ℝ) ^ j)⁻¹ then |F i k| else 0) else 0) else 0

/-- `∑_{i<k, ρ > c₁ r} |F_{ik}|` (the far region). -/
noncomputable def farAbs (j : ℕ) (c₁ : ℝ) {N : ℕ} (X : Configuration d N)
    (F : Fin N → Fin N → ℝ) : ℝ :=
  ∑ i, ∑ k, if i < k then
    (if c₁ * ((2 : ℝ) ^ j)⁻¹ < pairRho X i k then |F i k| else 0) else 0

/-- The one-body terms kept pointwise: `V·∇b + (b₁ second variation) + λ a_J h Δh`. -/
noncomputable def oneBodyAt (d j : ℕ) (κ' : Fin d → ℤ) (s t : ℝ) (mexp : ℕ) (a₀ : ℝ)
    (V : UnitAddTorus (Fin d) → E d) (b b₁ : UnitAddTorus (Fin d) → ℝ) (y : E d) : ℝ :=
  firstTerm V (b ∘ torusProj d) y +
    secVar d j (cellCenter d j κ') (2 + s - t) (locRad mexp j)
      (a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t))) (b₁ ∘ torusProj d) y +
    divTerm d j (cellCenter d j κ') (2 + s - t) (locRad mexp j)
      (a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t))) y

/-- The one-body terms handled by integration by parts: the `b₂, b₃` second variations. -/
noncomputable def ibpBodyAt (d j : ℕ) (κ' : Fin d → ℤ) (s t : ℝ) (mexp : ℕ) (a₀ : ℝ)
    (b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (y : E d) : ℝ :=
  secVar d j (cellCenter d j κ') (2 + s - t) (locRad mexp j)
      (a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t))) (b₂ ∘ torusProj d) y +
    secVar d j (cellCenter d j κ') (2 + s - t) (locRad mexp j)
      (a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t))) (b₃ ∘ torusProj d) y

/-! ### The steps -/

/-- **Rewrite** (L1033–L1058, L1080–L1110, with `eq:plain-covariance`): at every collision-free
`X`, the middlepoint bracket of the full localized family equals
`∑_i [V·∇b + ∑_{ℓ=1}^3 (a Δb_ℓ + ½∇a·∇b_ℓ) + λ a_J h Δh](x_i) + β/N ∑_{i<k} pairTerm`. -/
def RewriteStep : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a : ℝ) (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a)
    (ξ : ℝ) (_hξ : 0 < ξ) (_hξ2 : ξ < 2) (j : ℕ) (c : UnitAddTorus (Fin d)) (R : ℝ)
    (_hR : 1 ≤ R) (lam : ℝ) (N : ℕ) (β : ℝ) (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ),
    (∀ x, b x = b₁ x + b₂ x + b₃ x + c₀) →
    ContDiff ℝ ∞ (b₁ ∘ torusProj d) → ContDiff ℝ ∞ (b₂ ∘ torusProj d) →
    ContDiff ℝ ∞ (b₃ ∘ torusProj d) →
    ∀ V : UnitAddTorus (Fin d) → E d, ContDiff ℝ ∞ (fun z => V (torusProj d z)) →
    ∀ X : Configuration d N, X ∉ CollisionSet d N →
      -commonDeriv V (Upot d s a N β b) X - lam * famSecond (locField d j c ξ R)
          (Upot d s a N β b) X + lam * famDivDer (N := N) (locField d j c ξ R) X =
        ∑ i, (firstTerm V (b ∘ torusProj d) (torusRep d (X i)) +
            secVar d j c ξ R lam (b₁ ∘ torusProj d) (torusRep d (X i)) +
            secVar d j c ξ R lam (b₂ ∘ torusProj d) (torusRep d (X i)) +
            secVar d j c ξ R lam (b₃ ∘ torusProj d) (torusRep d (X i)) +
            divTerm d j c ξ R lam (torusRep d (X i))) +
          β * ((N : ℝ)⁻¹ * ∑ i, ∑ k, if i < k then
            pairTerm d j c s a ξ R lam V (torusRep d (X i)) (shortLift d (X i - X k)) else 0)

/-- **`eq:close` + `eq:middle#first-order-gain-reservation`** (L1080–L1110): there are a fixed
`a₀ > 0`, `c₁ > 0` and `c_g > 0` such that for every field with the `eq:V` bounds and every
`0 < |z| ≤ c₁ r/K`, the pair term with `λ = a₀ r^{2-ξ}` is at least `c_g r^{t-s} χ(x)|z|^{-t}`
(the first-order cost `|D_V g| ≤ Cχ|z|^{-s}` uses at most a quarter of the gain). -/
def CloseStep : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a : ℝ) (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a)
    (t : ℝ) (_hst : s < t) (_htd : t < (d : ℝ)) (mexp : ℕ) (CV : ℝ) (_hCV : 0 ≤ CV),
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ cg : ℝ, 0 < cg ∧
      ∀ (j : ℕ) (κ' : Fin d → ℤ) (V : UnitAddTorus (Fin d) → E d), VProps d j κ' CV V →
      ∀ x z : E d, 0 < ‖z‖ → ‖z‖ ≤ c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp →
        cg * (((2 : ℝ) ^ j)⁻¹) ^ (t - s) * chiP d j (cellCenter d j κ') (torusProj d x) *
            ‖z‖ ^ (-t) ≤
          pairTerm d j (cellCenter d j κ') s a (2 + s - t) (locRad mexp j)
            (a₀ * (((2 : ℝ) ^ j)⁻¹) ^ (2 - (2 + s - t))) V x z

/-- **`eq:middle#band-pair-cost`** (L1112–L1121): on the added band `c₁r/K < ρ ≤ c₁r`,
`∑_Q w̃_Q (β/N) ∑_{i<k} |pair term| ≤ C B m_r K^{s+2} r^{u-s}`. -/
def BandStep : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ η : ℝ, 0 < η → η < 1 / ((d + s) / 2) →
    ∀ t : ℝ, AdmT d s α t → ∀ mexp : ℕ, 2 < mexp * (2 + s - t) →
    ∀ CV : ℝ, 0 ≤ CV → ∀ a₀ : ℝ, 0 < a₀ → ∀ c₁ : ℝ, 0 < c₁ →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ) (β : ℝ) (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ)
          (f : Configuration d N → ℝ) (j : ℕ),
          InRange d s a B L κ α η r₀ N β b b₁ b₂ b₃ c₀ f j →
        ∀ V : (Fin d → ℤ) → UnitAddTorus (Fin d) → E d,
          (∀ κ', VProps d j κ' CV (V κ')) →
        ∀ X : Configuration d N, X ∉ CollisionSet d N →
          ∑ κ' ∈ cellBox d j, wS d ((d + s) / 2) j X κ' *
              (β * ((N : ℝ)⁻¹ * bandAbs j mexp c₁ X (pairAt d j κ' s a t mexp a₀ (V κ') X))) ≤
            C * (mr N ((d + s) / 2) j * (B * ((1 + (j : ℝ)) ^ mexp) ^ (s + 2) *
              (((2 : ℝ) ^ j)⁻¹) ^ ((d + s) / 2 - s)))

/-- **`eq:middle#far-pair-cost`** (L1123–L1145): on the far region `ρ > c₁r`,
`∑_Q w̃_Q (β/N) ∑_{i<k} |pair term| ≤ C m_r r^δ` (`C` depending on `B`). -/
def FarStep : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ η : ℝ, 0 < η → η < 1 / ((d + s) / 2) →
    ∀ t : ℝ, AdmT d s α t → ∀ mexp : ℕ, 2 < mexp * (2 + s - t) →
    ∀ CV : ℝ, 0 ≤ CV → ∀ a₀ : ℝ, 0 < a₀ → ∀ c₁ : ℝ, 0 < c₁ →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ) (β : ℝ) (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ)
          (f : Configuration d N → ℝ) (j : ℕ),
          InRange d s a B L κ α η r₀ N β b b₁ b₂ b₃ c₀ f j →
        ∀ V : (Fin d → ℤ) → UnitAddTorus (Fin d) → E d,
          (∀ κ', VProps d j κ' CV (V κ')) →
        ∀ X : Configuration d N, X ∉ CollisionSet d N →
          ∑ κ' ∈ cellBox d j, wS d ((d + s) / 2) j X κ' *
              (β * ((N : ℝ)⁻¹ * farAbs j c₁ X (pairAt d j κ' s a t mexp a₀ (V κ') X))) ≤
            C * (mr N ((d + s) / 2) j *
              (((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) - (d + s) / 2) / 2))

/-- **One-body terms** (L1147–L1156, L1197–L1199, L1227–L1233): the first-order background
`V·∇b` (`|∇b| ≤ 3L`, `∑_i R_iχ_i ≤ C L m_r r^δ`), the `b₁` second variation
(`≥ -CK^{-ξ}χ(κr² + Lr)`) and the divergence term (`≤ CK^{-ξ}χ`):
`∑_Q w̃_Q ∑_i (…)(x_i) ≥ -C m_r(r^δ + K^{-ξ})`. -/
def OneBodyStep : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ η : ℝ, 0 < η → η < 1 / ((d + s) / 2) →
    ∀ t : ℝ, AdmT d s α t → ∀ mexp : ℕ, 2 < mexp * (2 + s - t) →
    ∀ CV : ℝ, 0 ≤ CV → ∀ a₀ : ℝ, 0 < a₀ →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ) (β : ℝ) (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ)
          (f : Configuration d N → ℝ) (j : ℕ),
          InRange d s a B L κ α η r₀ N β b b₁ b₂ b₃ c₀ f j →
        ∀ V : (Fin d → ℤ) → UnitAddTorus (Fin d) → E d,
          (∀ κ', VProps d j κ' CV (V κ')) →
        ∀ X : Configuration d N, X ∉ CollisionSet d N →
          -(C * (mr N ((d + s) / 2) j *
              ((((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) - (d + s) / 2) / 2) +
                ((1 + (j : ℝ)) ^ mexp) ^ (-(2 + s - t))))) ≤
            ∑ κ' ∈ cellBox d j, wS d ((d + s) / 2) j X κ' *
              ∑ i, oneBodyAt d j κ' s t mexp a₀ (V κ') b b₁ (torusRep d (X i))

/-- **Background integration by parts** (`eq:full-background-ibp`, L1156–L1226:
`#close-background-source`, `#band-far-background-source`,
`#background-test-derivative-terms`): for every reserved gain `c_g > 0` and close radius `c₁`,
after decreasing `r₀`, the `b₂, b₃` second variations plus the reserved close-pair gain satisfy
`∑_Q E_P[h_Q²(∑_i(a Δb_{2,3} + ½∇a·∇b_{2,3})(x_i) + c_g β·gain)]
  ≥ -C m_r(r^δ + K^{-ξ} + B K^{s+2} r^{u-s}) - C(r²√(m_r E) + rJ³)`, the integrands being
integrable. -/
def BackgroundIBPStep : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ η : ℝ, 0 < η → η < 1 / ((d + s) / 2) →
    ∀ t : ℝ, AdmT d s α t → ∀ mexp : ℕ, 2 < mexp * (2 + s - t) →
    ∀ a₀ : ℝ, 0 < a₀ → ∀ c₁ : ℝ, 0 < c₁ → ∀ cg : ℝ, 0 < cg →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ) (β : ℝ) (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ)
          (f : Configuration d N → ℝ) (j : ℕ),
          InRange d s a B L κ α η r₀ N β b b₁ b₂ b₃ c₀ f j →
          (∀ κ' : Fin d → ℤ, Integrable (fun X => hQ d ((d + s) / 2) j κ' f X ^ 2 *
            (∑ i, ibpBodyAt d j κ' s t mexp a₀ b₂ b₃ (torusRep d (X i)) +
              cg * (β * closeGain d j (cellCenter d j κ') s t c₁ mexp X)))
            (smoothLaw d s a N β b)) ∧
          -(C * errMain d s B (2 + s - t) mexp N j +
              C * ((((2 : ℝ) ^ j)⁻¹) ^ 2 *
                  √(mr N ((d + s) / 2) j * energy f (smoothLaw d s a N β b)) +
                ((2 : ℝ) ^ j)⁻¹ * (1 + (j : ℝ)) ^ 3)) ≤
            ∑ κ' ∈ cellBox d j, ∫ X, hQ d ((d + s) / 2) j κ' f X ^ 2 *
              (∑ i, ibpBodyAt d j κ' s t mexp a₀ b₂ b₃ (torusRep d (X i)) +
                cg * (β * closeGain d j (cellCenter d j κ') s t c₁ mexp X))
              ∂(smoothLaw d s a N β b)

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
