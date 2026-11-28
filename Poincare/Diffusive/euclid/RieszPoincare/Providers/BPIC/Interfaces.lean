import RieszPoincare.Providers.BPInter.Interfaces
import RieszPoincare.Providers.BgZone.Basic

set_option autoImplicit false

/-!
# Split of lane I-C `BPInter.BPBackgroundModulusStep` (`thm:boundedprofile#background-modulus-case`)

INTERNAL PROVIDER PROPS (no frozen counterpart).  Source:
`Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, L4108–L4119 (with
`eq:Rdrift` L3061–L3122, the reserved gain L3622, `eq:eu-background-ibp` L3410–L3418 and the


Fix `d = n + 1`, a level `j` (`r = side j`, `K = K_j = J^m`, `λ = K/r`), a box cell `κ`
(centre `c`), `q = b₀ r^{2−ξ}`, `γ = q a_λ χ` (`BgZone.bgGamma`), `Z = γ∇b`
(`BgIbp.gField γ b`), `Y = (Z(xᵢ))ᵢ`, and the test `F = h_Q = f√w_Q` (`BPInter.hBP`).
The pieces are:

* `BPICDriftInst` — **C1 instance**: the gain-retaining drift `BPDrift.gainDriftStep` at
  `V = −b`, `cc = 1`, `Λ = L`, pointwise off collisions, with its one-body output rewritten as
  `b₀r^{2−ξ}·oneBodySecond(−b) = −∑ᵢ gSecond γ b (xᵢ)`.
* `BPICZoneInst` — **C3 instance**: `BgZone.pBgZoneStep` with `V₀ = 0` on the law `bpLaw`

* `BPICOneBodyInst` — **C4, one-body terms** (`BgOne.bgOne_cell_pointwise` at `V₀ = 0`, `cc = 1`,
  `Λ = 0`, `W = 0`): pointwise
  `|∑ᵢ Z·∇b| + ½|∑ᵢ ∇γ·∇b| ≤ C L♯ m_r (r^δ + K^{−ξ})`.
* `BPICWeightTestInst` — **C4, weight and test terms**:
  `∑_Q 2|E[h_Q⟨∇h_Q, Y_Q⟩]| ≤ C(r√(m_r E f² ℰ) + J³ E f²)` for the BP weights.
`smoothBackground_of_bp` (`BPIC/Assembly.lean`) is the bridge
`BPClass ∧ ModulusAlt ∧ C^∞ b ⇒ SmoothBackground`.  The instances are proved in
`BPIC/Instances.lean` and `BPIC/WeightTest.lean`; `BPIC/Main.lean` closes the lane.
-/

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BPIC

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.WholeRmesoDrift RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.BgIbp RieszPoincare.Providers.BgZone
open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPInter

/-- **C1 instance.** The gain-retaining drift at `V = −b`, `cc = 1`: off collisions,
`bracket + c₁(bβ/N) q pairGain ≤ C(L♯² m_r r^δ + B L♯² m_r K^{s+2} r^{u−s} + K^{−ξ} m_r L♯)
   − ∑ᵢ (γΔb + ½∇γ·∇b)(xᵢ)`, `γ = q a_λ χ`, `q = b₀r^{2−ξ}`. -/
def BPICDriftInst : Prop :=
  ∀ (n : ℕ) (s bds B L : ℝ), 1 ≤ n → BPParams (n + 1) s bds → 0 ≤ L →
  ∀ ξ : ℝ, s + 2 - ((n + 1 : ℕ) : ℝ) < ξ → ξ < 2 → ∀ mexp : ℕ,
  ∃ δ c₀ c₁ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < c₁ ∧
  ∀ CW : ℝ, 0 ≤ CW → ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ b : OneParticle (n + 1) → ℝ, ContDiff ℝ ∞ b → (∀ x, ‖fderiv ℝ b x‖ ≤ L) →
  ∀ (j : ℕ) (c : OneParticle (n + 1)) (W : OneParticle (n + 1) → OneParticle (n + 1)),
    FieldProps CW j c W →
  ∀ X : ParticleConfig (n + 1) N, (β = 0 ∨ X ∉ CollisionSet (n + 1) N) →
    bpDriftBracket (n + 1) N s bds β b ξ b₀ mexp j c W X +
        c₁ * (bds * β / N) * (b₀ * side j ^ (2 - ξ)) * pairGain n s ξ c₀ mexp j c X ≤
      C * (Locc (wholeU (n + 1) s) j X ^ 2 * mr N (wholeU (n + 1) s) j * side j ^ δ +
          B * Locc (wholeU (n + 1) s) j X ^ 2 * mr N (wholeU (n + 1) s) j *
            Kj mexp j ^ (s + 2) * side j ^ (wholeU (n + 1) s - s) +
          Kj mexp j ^ (-ξ) * mr N (wholeU (n + 1) s) j * Locc (wholeU (n + 1) s) j X) -
        ∑ i, gSecond (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) b
          (ParticlePosition X i)

/-- **C3 instance.** The zone sums of one cell under `bpLaw` (`V₀ = 0`), generic `C¹` compactly
supported test `F`: for every gain constant `c₁ > 0`, at levels `r ≤ r₁`,
`−E[F²⟨∇(βH), Y⟩] ≤ c₁ E[F² (bβ/N) q pairGain] + C B m_r (K^{s+2}r^{u−s} + K^{−ξ}r^{1+u−s})
E[F² L♯²]`. -/
def BPICZoneInst : Prop :=
  ∀ (n : ℕ) (s bds B L α : ℝ), 1 ≤ n → BPParams (n + 1) s bds → 0 ≤ L → 0 ≤ α → α ≤ 1 →
  ∀ (ξ : ℝ) (mexp : ℕ) (c₀ c₁ : ℝ), s + 2 - ((n + 1 : ℕ) : ℝ) < ξ → ξ < 2 → ξ < 1 + α →
    0 < c₀ → c₀ ≤ 1 → 0 < c₁ →
  ∀ b₀ : ℝ, 0 < b₀ →
  ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ b : OneParticle (n + 1) → ℝ, SmoothBackground (n + 1) L α b →
  ∀ F : ParticleConfig (n + 1) N → ℝ, ContDiff ℝ 1 F → HasCompactSupport F →
  ∀ (j : ℕ) (c : OneParticle (n + 1)), side j ≤ r₁ →
    -∫ X, F X ^ 2 * ⟪gradient (PairInteraction (N := N) s (s * bds * β) 0) X,
        commonField (N := N) (gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) b)
          X⟫ ∂bpLaw (n + 1) N s bds β b ≤
      c₁ * ∫ X, F X ^ 2 * ((bds * β / N) * (b₀ * side j ^ (2 - ξ)) *
          pairGain n s ξ c₀ mexp j c X) ∂bpLaw (n + 1) N s bds β b +
        C * (B * mr N (wholeU (n + 1) s) j *
            (Kj mexp j ^ (s + 2) * side j ^ (wholeU (n + 1) s - s) +
              Kj mexp j ^ (-ξ) * side j ^ (1 + wholeU (n + 1) s - s))) *
          ∫ X, F X ^ 2 * Locc (wholeU (n + 1) s) j X ^ 2 ∂bpLaw (n + 1) N s bds β b

/-- **C4, one-body terms** (L3635–L3647 at `V₀ = 0`), pointwise, for every `δ ∈ (0,1)` with
`δ ≤ d − u`: `|∑ᵢ Z·∇b| + ½|∑ᵢ ∇γ·∇b| ≤ C L♯ m_r (r^δ + K^{−ξ})`. -/
def BPICOneBodyInst : Prop :=
  ∀ (n : ℕ) (s bds : ℝ), 1 ≤ n → BPParams (n + 1) s bds →
  ∀ (L ξ δ : ℝ), 0 ≤ L → 0 < ξ → ξ < 2 → 0 < δ → δ < 1 →
    δ ≤ ((n + 1 : ℕ) : ℝ) - wholeU (n + 1) s →
  ∀ b₀ : ℝ, 0 < b₀ →
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ (mexp N j : ℕ) (c : OneParticle (n + 1)) (X : ParticleConfig (n + 1) N)
    (b : OneParticle (n + 1) → ℝ), (∀ x, ‖fderiv ℝ b x‖ ≤ L) →
    |∑ i, ⟪gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) b
        (ParticlePosition X i), gradient b (ParticlePosition X i)⟫| +
      1 / 2 * |∑ i, gAccel (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j c) b
        (ParticlePosition X i)| ≤
    C * Locc (wholeU (n + 1) s) j X * mr N (wholeU (n + 1) s) j *
      (side j ^ δ + Kj mexp j ^ (-ξ))

/-- **C4, weight and test terms** (L4113–L4115, with the BP weights): for any finite law,
`∑_{Q ∈ box} 2|E[h_Q⟨∇h_Q, Y_Q⟩]| ≤ C(r√(m_r E f² ℰ(f)) + J³ E f²)`. -/
def BPICWeightTestInst : Prop :=
  ∀ (n : ℕ) (s bds : ℝ), 1 ≤ n → BPParams (n + 1) s bds →
  ∀ (L α ξ : ℝ), 0 ≤ L → 0 < ξ → ξ < 2 → ∀ b₀ : ℝ, 0 < b₀ →
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ P : Measure (ParticleConfig (n + 1) N), IsFiniteMeasure P →
  ∀ b : OneParticle (n + 1) → ℝ, SmoothBackground (n + 1) L α b →
  ∀ f : ParticleConfig (n + 1) N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∀ (R : ℝ) (mexp j : ℕ),
    ∑ κ ∈ boxCells (n + 1) R j,
        2 * |∫ X, hBP (wholeU (n + 1) s) R j κ f X *
          ⟪gradient (hBP (wholeU (n + 1) s) R j κ f) X,
            commonField (N := N) (gField (bgGamma n ξ (lamJ mexp j) (b₀ * side j ^ (2 - ξ)) j
              (cellCenter j κ)) b) X⟫ ∂P| ≤
      C * (side j * √(mr N (wholeU (n + 1) s) j * (∫ X, f X ^ 2 ∂P) * PhysicalEnergy P f) +
        JJ j ^ 3 * ∫ X, f X ^ 2 ∂P)

end RieszPoincare.Providers.BPIC
