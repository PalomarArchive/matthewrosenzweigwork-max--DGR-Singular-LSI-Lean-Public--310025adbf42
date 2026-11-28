import RieszPoincare.Providers.BPInter.Defs

set_option autoImplicit false

/-!
# Lane interfaces for `BPIntermediateExclusionStmt` (`thm:boundedprofile#intermediate-exclusion`)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, L4032–L4128.

`BPInter/Defs.lean`; `Assembly.lean` proves the frozen `BPIntermediateExclusionStmt` from them
(`bpIntermediate_of_lanes`), together with the integrated `fieldStep` (`sec:Rlocal#newtonian-field`),
`frequencyLimitStep` (`sec:Rlocal#frequency-collision-limit`) and `eq:first`.

* **I-A** `BPSelectionStep` — `#selection-without-cutoff`, selection clause (L4032–L4057):
  on `F(r)`, with all particles in `[−R, R]^d`,
  `1 ≤ C(J^{-2} + m_r^{-1} ∑_{Q ∈ box} w_Q n_Q)` with `C` independent of `R` and `N`
  (the dummy state gives `log D ≤ λ ∑ p_Q t_Q + log(1 + C r^{-u})`; `log D ≥ λ(K − 3)` on a first
  violation needs `K > 5`; `L̃` is bounded on `F(r)`).
* **I-B** `BPLaneB = BPTestCostStep ∧ BPDriftHessStep`:
  - `BPTestCostStep` — test costs of `h_Q = f√w_Q` for the no-cutoff weights (L4059–L4100: the
    bound on `∑_Q(∑_i|∇_i√w_Q|)²`, first-order and squared-shear costs, derivatives on `f`);
  - `BPDriftHessStep` — under alternative (1) (lower Hessian), the drift-plus-second-order source
    of `sec:Rlocal` (`eq:Rdrift`, `eq:Rplain-divergence`, first-order log-density term by
    `|∇b| ≤ L`, background source by `γΔb + ½∇γ·∇b ≥ −CK_j^{-ξ}(κr² + Lr)χ`, L4101–L4107),
    weighted by `f² w_Q` and summed over the box, uniformly over all centres.
* **I-C** `BPBackgroundModulusStep` — the same weighted, summed source under alternative (2)
  (gradient modulus, `#background-modulus-case`, L4108–L4119): `eq:eu-background-ibp` with
  `V₀ = 0`, `Z = γ∇b`, `F = f√w_Q`; close pairs `ρ ≤ c₀r/K_j` absorbed in the reserved half of
  the pair gain of `eq:Rlocalpair`/`eq:Rdrift` (L3621–L3626), the added band
  `CBK_j^{s+2}r^{u−s}`, far shells `CBK_j^{−ξ}r^{1+u−s}`, the derivative on `f`
  (`≤ C r√(m_r E f² ℰ)`), on `√w_Q` (`≤ C r K_j^{-ξ}(1+λ)E f²`), `Z·∇b` and `−½∇γ·∇b`.
  **Why the pair drift is bundled here:** the close-pair part of the background source is not
  bounded on its own; the source absorbs it into half of the pair gain reserved in the proof
  of `eq:Rdrift` (L3625–L3626, used "without change" at L4110). A statement of the background term
  alone would have to expose that gain, which is not a quantity of any integrated declaration.
  The `Prop` is therefore stated, like `BPDriftHessStep`, for the whole weighted source
  `∑_Q E[f² w_Q (D_W U + b₀ r^{2−ξ}(∫_v D_v²U − ∫_v D_v div D_v))]` (`bpDriftBracket`), in
  expectation (the IBP is an expectation identity). Its content beyond the pair part of
  `DriftStep` is exactly the local estimate of L4108–L4119 (= `cor:Rperturb#local-background-terms`,
  L3602–L3649, with `V₀ = 0`).

Right-hand sides: both drift `Prop`s use the right side of `eq:eu-summed-selection`
(`SummedSelectionStep`), `C[m_r(J r^δ + K_j^{-ξ} + B K_j^{s+2} r^{u−s})E f² + J⁶E f²
+ r√(m_r E f² ℰ) + m_r r² ℰ]`, `K_j = J^m`; normalized, this is the event estimate of L4120–L4127
(`J r^δ` is weaker than the source's `r^{δ₀}`).
-/

open MeasureTheory Real
open scoped ContDiff

namespace RieszPoincare.Providers.BPInter

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.Providers.WholeRmeso RieszPoincare.EuclidIBP
open RieszPoincare.Providers.BoundedProfile

/-- **I-A. `thm:boundedprofile#selection-without-cutoff`, selection clause** (L4032–L4057),
pointwise: for `K > 5`, `0 < η`, `ηu < 1` there is `C` (depending on `d, u, K, M`) such that at
every level `N^{-η} ≤ r = 2^{-j}`, every box radius `R` and every first violation `X` with all
coordinates in `[−R, R]`,
`1 ≤ C(J^{-2} + m_r^{-1} ∑_{Q ∈ boxCells R} w_Q n_Q)`. -/
def BPSelectionStep : Prop :=
  ∀ (d : ℕ) (u K η : ℝ) (M : ℕ), 0 < u → 5 < K → 0 < η → η * u < 1 →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (N j : ℕ), 1 ≤ N → (N : ℝ) ^ (-η) ≤ side j →
  ∀ (R : ℝ) (X : ParticleConfig d N), (∀ a k, |ParticlePosition X a k| ≤ R) →
    FirstViolation K u M j X →
    1 ≤ C * ((JJ j ^ 2)⁻¹ +
      (mr N u j)⁻¹ * ∑ κ ∈ boxCells d R j, wBP u R j κ X * nQ j κ X)

/-- **I-B (a). Test costs for the no-cutoff weights** (L4059–L4100): for fields with the bounds of
`FieldProps C_W` at every cell and `b₀ > 0`,
`∑_{Q ∈ box} (2|E[h_Q D_W h_Q]| + b₀ r^{2−ξ} E ∫_v (D_v h_Q)²)
   ≤ C(r √(m_r E[f²] ℰ(f)) + J³ E[f²]) + C(m_r r² ℰ(f) + J⁶ E[f²])`,
uniformly over the smooth class, `β ∈ [0,B]`, the box radius `R` and `N^{-η} ≤ r ≤ 1`. -/
def BPTestCostStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ kap α : ℝ, ∀ η : ℝ, 0 < η → η < 1 / wholeU d s →
  ∀ (ξ : ℝ) (mexp : ℕ), 0 < ξ → ξ < 2 → ∀ CW : ℝ, 0 ≤ CW → ∀ b₀ : ℝ, 0 < b₀ →
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ b : OneParticle d → ℝ, SmoothBPClass s L kap α C₁ b →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∀ (R : ℝ) (j : ℕ), (N : ℝ) ^ (-η) ≤ side j → side j ≤ 1 →
  ∀ W : (Fin d → ℤ) → OneParticle d → OneParticle d,
    (∀ κ, FieldProps CW j (cellCenter j κ) (W κ)) →
    ∑ κ ∈ boxCells d R j,
        (2 * |∫ X, hBP (wholeU d s) R j κ f X *
            dD (hBP (wholeU d s) R j κ f) (commonField (W κ)) X ∂bpLaw d N s bds β b| +
          b₀ * side j ^ (2 - ξ) * ∫ X, famSum (lamJ mexp j) (fun k m b' =>
            dD (hBP (wholeU d s) R j κ f)
              (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2)
            ∂bpLaw d N s bds β b) ≤
      C * (side j * √(mr N (wholeU d s) j * (∫ X, f X ^ 2 ∂bpLaw d N s bds β b) *
            PhysicalEnergy (bpLaw d N s bds β b) f) +
          JJ j ^ 3 * ∫ X, f X ^ 2 ∂bpLaw d N s bds β b) +
        C * (mr N (wholeU d s) j * side j ^ 2 * PhysicalEnergy (bpLaw d N s bds β b) f +
          JJ j ^ 6 * ∫ X, f X ^ 2 ∂bpLaw d N s bds β b)

/-- **I-B (b). Drift and background source under alternative (1)** (lower Hessian, L4101–L4107;
`eq:Rdrift` + `eq:Rplain-divergence` of `sec:Rlocal` with `V = −b`, uniform over centres):
there are `ξ` (`t = 2+s−ξ ∈ (s,d)`), `m` with `mξ > 2`, `δ > 0`, and for every field constant
`C_W` some `b₀ > 0`, `r₀ > 0`, `C` such that
`∑_{Q ∈ box} E[f² w_Q (D_W U + b₀ r^{2−ξ}(∫_v D_v²U − ∫_v D_v div D_v))]
   ≤ C[m_r(J r^δ + K_j^{-ξ} + B K_j^{s+2} r^{u−s})E f² + J⁶E f² + r√(m_r E f² ℰ) + m_r r² ℰ]`. -/
def BPDriftHessStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ kap α : ℝ, ∀ η : ℝ, 0 < η → η < 1 / wholeU d s →
  ∃ ξ : ℝ, ∃ mexp : ℕ, ∃ δ : ℝ, s + 2 - d < ξ ∧ ξ < 2 ∧ 2 < (mexp : ℝ) * ξ ∧ 0 < δ ∧
  ∀ CW : ℝ, 0 ≤ CW → ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ b : OneParticle d → ℝ, SmoothBPClass s L kap α C₁ b → HessLowerAlt kap b →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∀ (R : ℝ) (j : ℕ), (N : ℝ) ^ (-η) ≤ side j → side j ≤ r₀ →
  ∀ W : (Fin d → ℤ) → OneParticle d → OneParticle d,
    (∀ κ, FieldProps CW j (cellCenter j κ) (W κ)) →
    ∑ κ ∈ boxCells d R j, ∫ X, f X ^ 2 * wBP (wholeU d s) R j κ X *
        bpDriftBracket d N s bds β b ξ b₀ mexp j (cellCenter j κ) (W κ) X
        ∂bpLaw d N s bds β b ≤
      C * (mr N (wholeU d s) j *
            (JJ j * side j ^ δ + (JJ j ^ mexp) ^ (-ξ) +
              B * (JJ j ^ mexp) ^ (s + 2) * side j ^ (wholeU d s - s)) *
            ∫ X, f X ^ 2 ∂bpLaw d N s bds β b +
          JJ j ^ 6 * ∫ X, f X ^ 2 ∂bpLaw d N s bds β b +
          side j * √(mr N (wholeU d s) j * (∫ X, f X ^ 2 ∂bpLaw d N s bds β b) *
            PhysicalEnergy (bpLaw d N s bds β b) f) +
          mr N (wholeU d s) j * side j ^ 2 * PhysicalEnergy (bpLaw d N s bds β b) f)

/-- **I-B**: test costs and the drift under alternative (1). -/
def BPLaneB : Prop := BPTestCostStep ∧ BPDriftHessStep

/-- **I-C. `thm:boundedprofile#background-modulus-case`** (L4108–L4119; the local estimate of
`eq:eu-background-ibp` with `V₀ = 0`, `Z = γ∇b`, `F = f√w_Q`, together with the pair drift into
whose reserved gain the close pairs are absorbed): under alternative (2), the same weighted,
summed drift-plus-second-order source as in `BPDriftHessStep` satisfies the same bound. -/
def BPBackgroundModulusStep : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ kap α : ℝ, ∀ η : ℝ, 0 < η → η < 1 / wholeU d s →
  ∃ ξ : ℝ, ∃ mexp : ℕ, ∃ δ : ℝ, s + 2 - d < ξ ∧ ξ < 2 ∧ 2 < (mexp : ℝ) * ξ ∧ 0 < δ ∧
  ∀ CW : ℝ, 0 ≤ CW → ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ b : OneParticle d → ℝ, SmoothBPClass s L kap α C₁ b → ModulusAlt s L α b →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∀ (R : ℝ) (j : ℕ), (N : ℝ) ^ (-η) ≤ side j → side j ≤ r₀ →
  ∀ W : (Fin d → ℤ) → OneParticle d → OneParticle d,
    (∀ κ, FieldProps CW j (cellCenter j κ) (W κ)) →
    ∑ κ ∈ boxCells d R j, ∫ X, f X ^ 2 * wBP (wholeU d s) R j κ X *
        bpDriftBracket d N s bds β b ξ b₀ mexp j (cellCenter j κ) (W κ) X
        ∂bpLaw d N s bds β b ≤
      C * (mr N (wholeU d s) j *
            (JJ j * side j ^ δ + (JJ j ^ mexp) ^ (-ξ) +
              B * (JJ j ^ mexp) ^ (s + 2) * side j ^ (wholeU d s - s)) *
            ∫ X, f X ^ 2 ∂bpLaw d N s bds β b +
          JJ j ^ 6 * ∫ X, f X ^ 2 ∂bpLaw d N s bds β b +
          side j * √(mr N (wholeU d s) j * (∫ X, f X ^ 2 ∂bpLaw d N s bds β b) *
            PhysicalEnergy (bpLaw d N s bds β b) f) +
          mr N (wholeU d s) j * side j ^ 2 * PhysicalEnergy (bpLaw d N s bds β b) f)

end RieszPoincare.Providers.BPInter
