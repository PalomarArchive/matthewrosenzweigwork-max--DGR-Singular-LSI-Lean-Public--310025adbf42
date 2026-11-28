import RieszPoincare.Providers.BgIbp.Parts

set_option autoImplicit false

/-!
# Split of `BgIbp.PBgLocalStep` (`cor:Rperturb#local-background-terms`, source L3602–L3649)

INTERNAL PROVIDER PROPS (no frozen counterpart).  Target: the integrated, frozen
`BgIbp.PBgLocalStep` (`Providers/BgIbp/Interfaces.lean`).  `Parts.lean` proves
`pBgLocal_of_parts : PBgZoneStep → PBgTestStep → PBgOneBodyStep → PBgLocalStep`
(lane (e), the assembly).

Fix a cell `(j, c)`, `r = side j`, `K = K_j`, `λ = K/r`, `q = b₀r^{2−ξ}` and the covariance
`γ = q a_λ χ` (`bgGamma`; source L3604–L3607, "include the coefficient `b₀r^{2−ξ}` in its
frequency measure and write the resulting covariance as `γI`").  The field is `Z = γ∇b`
(`BgIbp.gField γ b`).  `bgCell = ∑ᵢ ∇b·W + ∑ᵢ gSecond γ b` (pointwise), and
`BgIbp.gbg_identity_split` (`eq:eu-background-ibp`, L3410–L3418) turns `−E[F² bgCell]` into
`−E[F²∑∇b·W] − E[F²∑Z·∇V₀] + E[F²∑Z·u] + 2E[F⟨∇F,Y⟩] − E[F²⟨∇(βH),Y⟩] + ½E[F²∑∇γ·∇b]`.


* `PBgZoneStep` — **(a+b), C3 zone sums** (L3608–L3627), per cell, for a generic `C¹`
  compactly supported test `F`, any `C¹` well `V₀` and a smooth background `b`:
  `−E[F²⟨∇(βH), Y⟩] ≤ c₁ E[F² (bβ/N) q pairGain] + C B m_r (K^{s+2} r^{u−s} + K^{−ξ} r^{1+u−s})
   E[F² L♯²]` for `r ≤ r₁(c₁, …)`: close pairs `ρ ≤ c₀r/K` (ratio to the reserved gain
  `≤ C L (r^{1+α} + r)`), band `c₀r/K < ρ ≤ c₀r` and far shells `ρ > c₀r`.  No `Z·∇V₀` term
  enters, and the per-cell form with a generic `F` is the one reused by BP I-C (B3).
* `PBgTestStep` — **(c), C4 test and weight terms** (L3628–L3634), summed over the window
  cells with `F = h_Q = f√w_Q`, for any finite law:
  `∑_Q 2|E[h_Q⟨∇h_Q, Y_Q⟩]| ≤ C (r√(m_r E f² ℰ(f)) + J³ E f²)`.
  It concerns only `|Z| ≤ C r²K^{−ξ}χ`; no bound on `DZ` (which needs `D²b`) is available

* `PBgOneBodyStep` — **(d), one-body terms** (L3635–L3646), summed over the window cells:
  the first-order `b`-force `∇b·W`, the well product `Z·∇V₀` (kept as its own term, controlled
  with the window `|c| ≤ C_T J`), the product `Z·u` and the acceleration correction
  `½∇γ·∇b`: their sum is `≤ C m_r (J r^δ + K^{−ξ}) E f²`.

Each Prop has the constants in the source order (uniform in the centre, level, `N`, `β`)
and its right side is no smaller than the corresponding source bound.
-/

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BgZone

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.WholeRmesoDrift RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.BgIbp

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- The background covariance `γ = q a_λ χ` of the cell `(j, c)` (source L3604–L3607;
`q = b₀r^{2−ξ}`, `a_λ = aLoc n ξ λ`, `χ = chiP j c`). -/
noncomputable def bgGamma (n : ℕ) (ξ lam q : ℝ) (j : ℕ) (c : E n) (x : E n) : ℝ :=
  q * aLoc n ξ lam * chiP j c x

/-- **(a+b) C3 zone sums** (L3608–L3627), one cell, generic test `F`, generic `C¹` well `V₀`:
for every gain constant `c₁ > 0`, at levels `r ≤ r₁`,
`−E[F²⟨∇(βH), Y⟩] ≤ c₁ E[F² (bβ/N) b₀r^{2−ξ} pairGain]
   + C B m_r (K^{s+2} r^{u−s} + K^{−ξ} r^{1+u−s}) E[F² L♯²]`,
`Y = (Z(xᵢ))ᵢ`, `Z = γ∇b`, under the Gibbs law of `V₀ − b`. -/
def PBgZoneStep : Prop :=
  ∀ (n : ℕ) (s b B L α : ℝ), 1 ≤ n → ((n + 1 : ℕ) : ℝ) - 2 < s → s < ((n + 1 : ℕ) : ℝ) →
  0 < b → 0 ≤ L → 0 ≤ α → α ≤ 1 →
  ∀ (ξ : ℝ) (mexp : ℕ) (c₀ c₁ : ℝ), s + 2 - ((n + 1 : ℕ) : ℝ) < ξ → ξ < 2 → ξ < 1 + α →
    0 < c₀ → c₀ ≤ 1 → 0 < c₁ →
  ∀ b₀ : ℝ, 0 < b₀ →
  ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V₀ w : OneParticle (n + 1) → ℝ, ContDiff ℝ 1 V₀ → SmoothBackground (n + 1) L α w →
  ∀ F : ParticleConfig (n + 1) N → ℝ, ContDiff ℝ 1 F → HasCompactSupport F →
  ∀ (j : ℕ) (c : OneParticle (n + 1)), side j ≤ r₁ →
    -∫ X, F X ^ 2 * ⟪gradient (PairInteraction (N := N) s (s * b * β) 0) X,
        commonField (N := N) (gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) w)
          X⟫ ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) ≤
      c₁ * ∫ X, F X ^ 2 * ((b * β / N) * (b₀ * side j ^ (2 - ξ)) * pairGain n s ξ c₀ mexp j c X)
          ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) +
        C * (B * mr N (wholeU (n + 1) s) j *
            (Kj mexp j ^ (s + 2) * side j ^ (wholeU (n + 1) s - s) +
              Kj mexp j ^ (-ξ) * side j ^ (1 + wholeU (n + 1) s - s))) *
          ∫ X, F X ^ 2 * Locc (wholeU (n + 1) s) j X ^ 2
            ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)

/-- **(c) C4 test and weight terms** (L3628–L3634), summed over the window cells with
`F = h_Q = f√w_Q`, for any finite law `P`:
`∑_Q 2|E[h_Q ⟨∇h_Q, Y_Q⟩]| ≤ C (r √(m_r E f² ℰ(f)) + J³ E f²)`. -/
def PBgTestStep : Prop :=
  ∀ (n : ℕ) (s L α : ℝ), 1 ≤ n → ((n + 1 : ℕ) : ℝ) - 2 < s → s < ((n + 1 : ℕ) : ℝ) → 0 ≤ L →
  ∀ (a T : ℝ), 0 < a →
  ∀ (ξ : ℝ) (mexp : ℕ), s + 2 - ((n + 1 : ℕ) : ℝ) < ξ → ξ < 2 → ∀ b₀ : ℝ, 0 < b₀ →
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ P : Measure (ParticleConfig (n + 1) N), IsFiniteMeasure P →
  ∀ w : OneParticle (n + 1) → ℝ, SmoothBackground (n + 1) L α w →
  ∀ f : ParticleConfig (n + 1) N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∀ j : ℕ,
    ∑ κ ∈ cands (n + 1) (wholeU (n + 1) s) a T j,
        2 * |∫ X, hQ (wholeU (n + 1) s) a T j κ f X *
          ⟪gradient (hQ (wholeU (n + 1) s) a T j κ f) X,
            commonField (N := N) (gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j
              (cellCenter j κ)) w) X⟫ ∂P| ≤
      C * (side j * √(mr N (wholeU (n + 1) s) j * (∫ X, f X ^ 2 ∂P) * PhysicalEnergy P f) +
        JJ j ^ 3 * ∫ X, f X ^ 2 ∂P)

/-- **(d) one-body terms** (L3635–L3646), summed over the window cells with `F = h_Q`, for any
finite law `P`: the first-order `b`-force, the well product `Z·∇V₀`, the product `Z·u` and the
acceleration correction satisfy
`∑_Q (−E[h_Q²∑∇b·W_Q] − E[h_Q²∑Z·∇V₀] + E[h_Q²∑Z·∇b] + ½E[h_Q²∑∇γ·∇b])
   ≤ C m_r (J r^δ + K^{−ξ}) E f²`. -/
def PBgOneBodyStep : Prop :=
  ∀ (n : ℕ) (s Lam L α : ℝ), 1 ≤ n → ((n + 1 : ℕ) : ℝ) - 2 < s → s < ((n + 1 : ℕ) : ℝ) →
  0 < Lam → 0 ≤ L →
  ∀ (a T : ℝ), 0 < a →
  ∀ (ξ : ℝ) (mexp : ℕ), s + 2 - ((n + 1 : ℕ) : ℝ) < ξ → ξ < 2 →
  ∀ CW : ℝ, 0 ≤ CW → ∀ b₀ : ℝ, 0 < b₀ →
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ P : Measure (ParticleConfig (n + 1) N), IsFiniteMeasure P →
  ∀ V₀ w : OneParticle (n + 1) → ℝ, RlocalWell (n + 1) Lam V₀ → SmoothBackground (n + 1) L α w →
  ∀ f : ParticleConfig (n + 1) N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∀ j : ℕ,
  ∀ W : (Fin (n + 1) → ℤ) → OneParticle (n + 1) → OneParticle (n + 1),
    (∀ κ, FieldProps CW j (cellCenter j κ) (W κ)) →
    ∑ κ ∈ cands (n + 1) (wholeU (n + 1) s) a T j,
        (-∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
            ∑ i, fderiv ℝ w (ParticlePosition X i) (W κ (ParticlePosition X i)) ∂P -
          ∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
            ∑ i, ⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j (cellCenter j κ)) w
              (ParticlePosition X i), gradient V₀ (ParticlePosition X i)⟫ ∂P +
          ∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
            ∑ i, ⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j (cellCenter j κ)) w
              (ParticlePosition X i), gradient w (ParticlePosition X i)⟫ ∂P +
          1 / 2 * ∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
            ∑ i, gAccel (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j (cellCenter j κ)) w
              (ParticlePosition X i) ∂P) ≤
      C * (mr N (wholeU (n + 1) s) j * (JJ j * side j ^ δ + Kj mexp j ^ (-ξ)) *
        ∫ X, f X ^ 2 ∂P)

end RieszPoincare.Providers.BgZone
