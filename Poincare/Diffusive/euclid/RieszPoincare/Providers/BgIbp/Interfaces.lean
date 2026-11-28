import RieszPoincare.Providers.BgIbp.Bounds
import RieszPoincare.Providers.WholeRmesoDrift.Assembly
import RieszPoincare.Providers.WholeRmeso.Main
import RieszPoincare.Providers.WholeRmesoTest.Main
import RieszPoincare.Providers.Rperturb.Interfaces

set_option autoImplicit false

/-!
# Split of `Rperturb.PRmesoStmt` (`eq:Rmeso` for `V = V₀ − b`, source L2936–L2945, L3602–L3649)

INTERNAL PROVIDER PROPS (no frozen counterpart).  Target: the integrated, frozen
`Rperturb.PRmesoStmt` (`Providers/Rperturb/Interfaces.lean`).  `Assembly.lean` proves
`pRmeso_of_parts : PDriftGainStep → PBgLocalStep → PRmesoStmt`.

The `eq:Rmeso` chain of `WholeRmeso` uses the well only in the drift step (`DriftStep`:
`D²V ≤ Λ`).  For `V = V₀ − b` the cell drift integrand splits **exactly** (off collisions,
`drift_sub` in `Assembly.lean`) as
`Drift(V₀ − b) = Drift(V₀) − bgCell`,
`bgCell = ∑ᵢ (∇b·W + q a_λ (χΔb + h∇h·∇b))(xᵢ)`, `q = b₀r^{2−ξ}`,
which is the `b`-part of `D_W U + q(∫_v D_v²U − ∫_v D_v div D_v)` (`a_λχ` is the covariance
of the local family, `a_λh∇h = ½∇(a_λχ)` its acceleration: `bgCell` is the first-order
`b`-force plus `∑ᵢ gSecond (q a_λ χ) b (xᵢ)` of `BgIbp.Identity`).

* `PDriftGainStep` — **V₀-part**: `eq:Rdrift` (`DriftStep`) for `V₀ ∈ RlocalWell` with
  **half the close-pair gain reserved** (source L3622–L3623, "Reserve half the gain in the
  proof of `eq:Rdrift`"): the pointwise bound with
  `+ c₁ (bβ/N) b₀r^{2−ξ} ∑_{i<l, ρ ≤ c₀r/K_j} χ(xᵢ)ρ^{-t}` (`t = 2+s−ξ`) added on the left,
  and with `t > s+1−α` (`ξ < 1+α`, "the present choice of `t`", L3401, L3606).
  NOTE: the integrated `WholeRmesoDrift.drift_of_steps` fixes `t = u = (d+s)/2`, which can be
  `≤ s+1−α` (e.g. `d = 2, s = 1/2, α = 0`), and it spends the whole gain; so this Prop is a
  copy-adaptation lane of `drift_of_steps`, not a direct reuse.
* `PBgLocalStep` — **b-part**: **`cor:Rperturb#local-background-terms`** (L3602–L3649), the
  cell-summed `b`-terms in expectation (through `eq:eu-background-ibp`, `BgIbp.gbg_identity`
  with `γ = q a_λ χ`, `F = f√w_Q`): for every gain constant `c₁ > 0`, at small `r`,
  `−∑_Q E[h_Q² bgCell_Q] ≤ c₁ ∑_Q E[h_Q² (bβ/N) b₀r^{2−ξ} pairGain_Q] + C·(errors of
  eq:eu-summed-selection)`.
* `PSummedSelectionStep` — `eq:eu-summed-selection` for perturbed local wells (the analogue of
  `WholeRmeso.SummedSelectionStep`).
-/

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BgIbp

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.WholeRmesoDrift RieszPoincare.Providers.Rperturb

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-! ### Concrete objects -/

/-- The reserved close-pair gain `∑_{i<l, |xᵢ−xₗ| ≤ c₀r/K_j} χ(xᵢ)|xᵢ − xₗ|^{-t}`,
`t = 2 + s − ξ` (source L3036–L3060, L3615–L3623). -/
noncomputable def pairGain (n : ℕ) (s ξ c₀ : ℝ) (mexp j : ℕ) (c : E n)
    (X : ParticleConfig (n + 1) N) : ℝ :=
  ∑ i, ∑ l, if i < l ∧ ‖ParticlePosition X i - ParticlePosition X l‖ ≤ c₀ / lamJ mexp j then
    chiP j c (ParticlePosition X i) *
      ‖ParticlePosition X i - ParticlePosition X l‖ ^ (-(2 + s - ξ)) else 0

/-- The `b`-part of the cell drift integrand:
`∑ᵢ (∇b·W + q a_λ (h²Δb + h∇h·∇b))(xᵢ)`. -/
noncomputable def bgCell (n : ℕ) (ξ lam q : ℝ) (j : ℕ) (c : E n) (w : (E n) → ℝ)
    (W : (E n) → E n) (X : ParticleConfig (n + 1) N) : ℝ :=
  ∑ i, (fderiv ℝ w (ParticlePosition X i) (W (ParticlePosition X i)) +
    q * (aLoc n ξ lam * (profH j c (ParticlePosition X i) ^ 2 * lap w (ParticlePosition X i) +
      profH j c (ParticlePosition X i) * fderiv ℝ (profH j c) (ParticlePosition X i)
        (gradient w (ParticlePosition X i)))))

/-! ### The parts -/

/-- **V₀-part**: `eq:Rdrift` + `eq:Rplain-divergence` for `V₀ ∈ RlocalWell` with the close-pair
gain reserved (coefficient `c₁`), for a family exponent `t = 2 + s − ξ > s + 1 − α`. -/
def PDriftGainStep : Prop :=
  ∀ (n : ℕ) (s b B Lam α : ℝ), 1 ≤ n → ((n + 1 : ℕ) : ℝ) - 2 < s → s < ((n + 1 : ℕ) : ℝ) →
  0 < b → 0 < Lam → 0 ≤ α → α ≤ 1 → s + 1 - α < ((n + 1 : ℕ) : ℝ) →
  ∀ η : ℝ, 0 < η → η < 1 / wholeU (n + 1) s →
  ∃ ξ : ℝ, ∃ mexp : ℕ, ∃ δ c₀ c₁ : ℝ, s + 2 - ((n + 1 : ℕ) : ℝ) < ξ ∧ ξ < 2 ∧ ξ < 1 + α ∧
    2 < (mexp : ℝ) * ξ ∧ 0 < δ ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < c₁ ∧
  ∀ CW : ℝ, 0 ≤ CW → ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle (n + 1) → ℝ, RlocalWell (n + 1) Lam V →
  ∀ j : ℕ, (N : ℝ) ^ (-η) ≤ side j → side j ≤ r₀ →
  ∀ (c : OneParticle (n + 1)) (W : OneParticle (n + 1) → OneParticle (n + 1)), FieldProps CW j c W →
  ∀ X : ParticleConfig (n + 1) N, (β = 0 ∨ X ∉ CollisionSet (n + 1) N) →
    dD (gibbsEnergy (n + 1) N V s (s * b * β)) (commonField W) X +
        b₀ * side j ^ (2 - ξ) *
          (famSum (lamJ mexp j) (fun k m b' =>
              dD (dD (gibbsEnergy (n + 1) N V s (s * b * β)) (commonField (locField ξ j c k m b')))
                (commonField (locField ξ j c k m b')) X) -
            famSum (lamJ mexp j) (fun k m b' =>
              dD (cdiv (commonField (N := N) (locField ξ j c k m b')))
                (commonField (locField ξ j c k m b')) X)) +
        c₁ * (b * β / N) * (b₀ * side j ^ (2 - ξ)) * pairGain n s ξ c₀ mexp j c X ≤
      C * ((1 + ‖c‖) * Locc (wholeU (n + 1) s) j X ^ 2 * mr N (wholeU (n + 1) s) j * side j ^ δ +
        B * Locc (wholeU (n + 1) s) j X ^ 2 * mr N (wholeU (n + 1) s) j * Kj mexp j ^ (s + 2) *
          side j ^ (wholeU (n + 1) s - s) +
        Kj mexp j ^ (-ξ) * mr N (wholeU (n + 1) s) j * Locc (wholeU (n + 1) s) j X)

/-- **b-part**: **`cor:Rperturb#local-background-terms`** (L3602–L3649).  For every admissible
family (`ξ`, `m`, `c₀`), every gain constant `c₁ > 0`, field constant `C_W` and `b₀ > 0`:
at levels `N^{-η} ≤ r ≤ r₁`, for `V₀ ∈ RlocalWell`, `b` a smooth background and first-order
fields with the bounds of `FieldProps C_W` at every cell,
`−∑_Q E[h_Q² bgCell_Q] ≤ c₁ ∑_Q E[h_Q² (bβ/N) b₀r^{2−ξ} pairGain_Q]
   + C[m_r(J r^δ + K_j^{-ξ} + B K_j^{s+2} r^{u−s}) E f² + J⁶ E f² + r√(m_r E f² ℰ) + m_r r² ℰ]`
under the Gibbs law of `V₀ − b`. -/
def PBgLocalStep : Prop :=
  ∀ (n : ℕ) (s b B Lam L α : ℝ), 1 ≤ n → ((n + 1 : ℕ) : ℝ) - 2 < s → s < ((n + 1 : ℕ) : ℝ) →
  0 < b → 0 < Lam → 0 ≤ L → 0 ≤ α → α ≤ 1 → s + 1 - α < ((n + 1 : ℕ) : ℝ) →
  ∀ (a T η : ℝ), 0 < a → 0 < η → η < 1 / wholeU (n + 1) s →
  ∀ (ξ : ℝ) (mexp : ℕ) (c₀ c₁ : ℝ), s + 2 - ((n + 1 : ℕ) : ℝ) < ξ → ξ < 2 → ξ < 1 + α →
    2 < (mexp : ℝ) * ξ → 0 < c₀ → c₀ ≤ 1 → 0 < c₁ →
  ∀ CW : ℝ, 0 ≤ CW → ∀ b₀ : ℝ, 0 < b₀ →
  ∃ δ : ℝ, 0 < δ ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V₀ w : OneParticle (n + 1) → ℝ, RlocalWell (n + 1) Lam V₀ → SmoothBackground (n + 1) L α w →
  ∀ f : ParticleConfig (n + 1) N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∀ j : ℕ, (N : ℝ) ^ (-η) ≤ side j → side j ≤ r₁ →
  ∀ W : (Fin (n + 1) → ℤ) → OneParticle (n + 1) → OneParticle (n + 1),
    (∀ κ, FieldProps CW j (cellCenter j κ) (W κ)) →
    -∑ κ ∈ cands (n + 1) (wholeU (n + 1) s) a T j,
        ∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
          bgCell n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j (cellCenter j κ) w (W κ) X
          ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) ≤
      c₁ * ∑ κ ∈ cands (n + 1) (wholeU (n + 1) s) a T j,
          ∫ X, hQ (wholeU (n + 1) s) a T j κ f X ^ 2 *
            ((b * β / N) * (b₀ * side j ^ (2 - ξ)) *
              pairGain n s ξ c₀ mexp j (cellCenter j κ) X)
            ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) +
        C * (mr N (wholeU (n + 1) s) j *
              (JJ j * side j ^ δ + (JJ j ^ mexp) ^ (-ξ) +
                B * (JJ j ^ mexp) ^ (s + 2) * side j ^ (wholeU (n + 1) s - s)) *
              ∫ X, f X ^ 2 ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) +
            JJ j ^ 6 * ∫ X, f X ^ 2 ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x) +
            side j * √(mr N (wholeU (n + 1) s) j *
              (∫ X, f X ^ 2 ∂wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) *
              PhysicalEnergy (wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) f) +
            mr N (wholeU (n + 1) s) j * side j ^ 2 *
              PhysicalEnergy (wholeLaw (n + 1) N s b β (fun x => V₀ x - w x)) f)

/-- **`eq:eu-summed-selection`** (L3184–L3193) for perturbed local wells `V = V₀ − b`
(`PerturbedLocalWell`), the analogue of `WholeRmeso.SummedSelectionStep`. -/
def PSummedSelectionStep : Prop :=
  ∀ (d : ℕ) (s b B Lam L α : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d → 0 < b → 0 < Lam →
  0 ≤ L → 0 ≤ α → α ≤ 1 → s + 1 - α < d →
  ∀ (a T η : ℝ), 0 < a → 0 < η → η < 1 / wholeU d s →
  ∃ δ ξ : ℝ, ∃ mexp : ℕ, 0 < δ ∧ 0 < ξ ∧ 2 < (mexp : ℝ) * ξ ∧
  ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, PerturbedLocalWell d Lam L α V →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∀ j : ℕ, (N : ℝ) ^ (-η) ≤ side j → side j ≤ r₁ →
    ∑ κ ∈ cands d (wholeU d s) a T j,
        ∫ X, f X ^ 2 * (wQ (wholeU d s) a T j κ X * nQ j κ X) ∂wholeLaw d N s b β V ≤
      C * (mr N (wholeU d s) j *
            (JJ j * side j ^ δ + (JJ j ^ mexp) ^ (-ξ) +
              B * (JJ j ^ mexp) ^ (s + 2) * side j ^ (wholeU d s - s)) *
            ∫ X, f X ^ 2 ∂wholeLaw d N s b β V +
          JJ j ^ 6 * ∫ X, f X ^ 2 ∂wholeLaw d N s b β V +
          side j * √(mr N (wholeU d s) j * (∫ X, f X ^ 2 ∂wholeLaw d N s b β V) *
            PhysicalEnergy (wholeLaw d N s b β V) f) +
          mr N (wholeU d s) j * side j ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f)

end RieszPoincare.Providers.BgIbp
