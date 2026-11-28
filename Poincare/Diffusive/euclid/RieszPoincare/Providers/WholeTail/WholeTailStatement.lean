import RieszPoincare.Providers.WholeTail.SoftmaxField
import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.PhysicalEnergy
import Tablet.ClosedPhysicalEnergy

/-!
# Source readings of `prop:whole-tail` and `eq:weighted-force` (as `Prop`s, not theorems)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.2,
standing assumptions L2023–L2029, statement L2030–L2042, closure L2248–L2252.

Reading recorded for audit:
* `g(z) = b|z|^{-s}`, `βH_N = (β/N)∑_{i<j} g(xᵢ−xⱼ)`; in the frozen Tablet encoding
  `PairInteraction s coupling 0 = (coupling/N)∑_{i<j}|z|^{-s}/s`, so `coupling = β b s`;
  `P = GibbsLaw (ReferenceLaw V 1) s (β b s) 0` has density `∝ exp(−βH_N − ∑ V(xᵢ))`.
* section range `d ≥ 2`, `d−2 < s < d` (graph SOURCE_HYPOTHESES), `b > 0`, `0 ≤ β ≤ B`.
* `V` smooth, `∇V·∇R ≥ λR − C₀`, `|∇V| ≤ ΛR`, `D²V ≤ ΛI`, `λ > 0`, `R(x) = ⟨x⟩`.
* `a > 0`, `C` depend only on `d,s,b,B,λ,C₀,Λ` (∃ placed before `N, β, V, f`).
* the three conclusions are stated with lower Lebesgue integrals (all three integrands are
  nonnegative: `A_N ≥ 1`, `W ≥ N e^{a}`), so none is vacuous for lack of integrability.
* `WholeTailCore`: tests `f ∈ C_c^∞` (the proof body's class, L2044).  `WholeTail`: the
  statement for the closed form domain (L2248–L2252), `f = q.1`, `q ∈ ClosedGradientGraph P`.
-/

open MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.WholeTail

/-- Standing hypotheses on the smooth well (source L2026–L2028). -/
def SmoothWell (d : ℕ) (lam C₀ Λ : ℝ) (V : OneParticle d → ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧
  (∀ x, lam * bracket x - C₀ ≤ ⟪gradient V x, gradient (bracket (d := d)) x⟫) ∧
  (∀ x, ‖gradient V x‖ ≤ Λ * bracket x) ∧
  (∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Λ * ‖u‖ ^ 2)

/-- The common parameter range of §4.2. -/
def TailParams (d : ℕ) (s b B lam : ℝ) : Prop :=
  2 ≤ d ∧ (d : ℝ) - 2 < s ∧ s < d ∧ 0 < b ∧ 0 ≤ B ∧ 0 < lam

/-- **Source reading of `prop:whole-tail` on `C_c^∞` tests.** -/
def WholeTailCore : Prop :=
  ∀ (d : ℕ) (s b B lam C₀ Λ : ℝ), TailParams d s b B lam →
  ∃ a C : ℝ, 0 < a ∧
  ∀ (N : ℕ), 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, SmoothWell d lam C₀ Λ V →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0
    let rhs := ∫ X, f X ^ 2 ∂P + PhysicalEnergy P f
    (∫⁻ X, ENNReal.ofReal (f X ^ 2 * softmaxMean a (radii X)) ∂P
        ≤ ENNReal.ofReal (C * rhs)) ∧
    (∫⁻ X, ENNReal.ofReal (f X ^ 2 * Real.log (softmaxNorm a (radii X) / N)) ∂P
        ≤ ENNReal.ofReal (a * (C * rhs))) ∧
    (∫⁻ X, ENNReal.ofReal (f X ^ 2 * ⨆ i, radii X i) ∂P
        ≤ ENNReal.ofReal (C * rhs + a⁻¹ * Real.log N * ∫ X, f X ^ 2 ∂P))

/-- **Source reading of `prop:whole-tail`** on the closed form domain. -/
def WholeTail : Prop :=
  ∀ (d : ℕ) (s b B lam C₀ Λ : ℝ), TailParams d s b B lam →
  ∃ a C : ℝ, 0 < a ∧
  ∀ (N : ℕ), 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, SmoothWell d lam C₀ Λ V →
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0
    ∀ q ∈ ClosedGradientGraph P,
    let rhs := ∫ X, (q.1 X) ^ 2 ∂P + ClosedPhysicalEnergy q
    (∫⁻ X, ENNReal.ofReal ((q.1 X) ^ 2 * softmaxMean a (radii X)) ∂P
        ≤ ENNReal.ofReal (C * rhs)) ∧
    (∫⁻ X, ENNReal.ofReal ((q.1 X) ^ 2 * Real.log (softmaxNorm a (radii X) / N)) ∂P
        ≤ ENNReal.ofReal (a * (C * rhs))) ∧
    (∫⁻ X, ENNReal.ofReal ((q.1 X) ^ 2 * ⨆ i, radii X i) ∂P
        ≤ ENNReal.ofReal (C * rhs + a⁻¹ * Real.log N * ∫ X, (q.1 X) ^ 2 ∂P))

/-- The close-pair softmax-weighted singular sum `∑_{i<j, |xᵢ−xⱼ| ≤ c₁}(pᵢ+pⱼ)|xᵢ−xⱼ|^{-t}`. -/
noncomputable def closePairSum {d N : ℕ} (a t c₁ : ℝ) (X : ParticleConfig d N) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N,
    if i < j ∧ ‖ParticlePosition X i - ParticlePosition X j‖ ≤ c₁ then
      (softmaxWeight a (radii X) i + softmaxWeight a (radii X) j) *
        ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t)
    else 0

/-- **Source reading of `eq:weighted-force`** (L2160–L2171; `t, c₁` from
`eq:whole-softmax-pair`). Used only as an explicit premise of `wholeTailCore_of_weightedForce`. -/
def WeightedForce : Prop :=
  ∀ (d : ℕ) (s b B lam C₀ Λ : ℝ), TailParams d s b B lam →
  ∃ t c₁ C : ℝ, s < t ∧ t < d ∧ 0 < c₁ ∧
  ∀ a : ℝ, 0 < a → a ≤ 1 →
  ∀ (N : ℕ), 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, SmoothWell d lam C₀ Λ V →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0
    ∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum a t c₁ X)) ∂P
      ≤ ENNReal.ofReal (C * (PhysicalEnergy P f + (1 + Λ + B) * ∫ X, f X ^ 2 ∂P
          + a * Λ * ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P))

end RieszPoincare.WholeTail
