import RieszPoincare.Providers.BoundedProfile.Interfaces
import RieszPoincare.Providers.EuclidBulkCore.Interfaces

/-!
# Internal interfaces of lane E-35: `#fixed-n-gap` and `#whole-space-bulk` on `ℝ^d`

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.7, L3683–L3753
(proof of `thm:boundedprofile`: bulk reduction on all of space, finite-`N` uniformity).

INTERNAL PROVIDER STATEMENTS.  Every `…Stmt` below is a `Prop` with a distinct name; none is
presented as a source node of the frozen interface (`BoundedProfile.Interfaces`).  They record the
remaining open steps of this lane:
* `FixedNTensorizationStmt` (`#heat-bath-minorization` + the variance identities, L3714–L3747):
  `c_n Var_P f ≤ ∑_i E_P[Var(f | X_{-i})]` at fixed `n`;
* `FixedNCondVarStmt` (L3748–L3753): `∑_i E_P[Var(f | X_{-i})] ≤ C_n ℰ_P(f)` at fixed `n`;
* `WSCenteredLargeNStmt` (L3700–L3710): the centered bulk inequality on `𝒜_N` for all large `N`
  (the `ℝ^d` rerun of replacement gap → J-comparison → conditional-variance sum → mobile blocks).

Carriers on all of space: `σ = q dx = bpRef b` (no box, no conditioning); the one-label conditional
law of label `i` given `X_{-i}` is `ν_{X,i} = Z⁻¹ e^{-U} σ`, `U(z) = (β/N) ∑_{j≠i} b_{d,s}|z-x_j|^{-s}`
(the frozen pair energy `(s b_{d,s} β / N) ∑_{i<j} |x_i-x_j|^{-s}/s`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WholeSpaceBulk

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.BoundedProfile
open RieszPoincare.Providers.EuclidBulkCore (cfgOf ofCfg euG)
open RieszPoincare.Providers.WholeMain (wholeU)

variable {d : ℕ}

/-- `X^{i → z}`: label `i` moved to `z`. -/
noncomputable def cfgUpdate {N : ℕ} (X : ParticleConfig d N) (i : Fin N) (z : OneParticle d) :
    ParticleConfig d N :=
  cfgOf (Function.update (ofCfg X) i z)

/-- `U_{X,i}(z) = (β/N) ∑_{j ≠ i} b_{d,s} |z - x_j|^{-s}`. -/
noncomputable def wsTagPot {N : ℕ} (s bds β : ℝ) (i : Fin N) (X : ParticleConfig d N)
    (z : OneParticle d) : ℝ :=
  β / N * ∑ j ∈ Finset.univ.erase i, euG s bds z (ParticlePosition X j)

/-- `Z_{X,i} = ∫ e^{-U_{X,i}} dσ`, `σ = q dx`. -/
noncomputable def wsTagZ {N : ℕ} (s bds β : ℝ) (b : OneParticle d → ℝ) (i : Fin N)
    (X : ParticleConfig d N) : ℝ :=
  ∫ z, Real.exp (-wsTagPot s bds β i X z) ∂bpRef b

/-- The conditional law of label `i` given `X_{-i}`: `ν_{X,i} = Z⁻¹ e^{-U_{X,i}} σ`. -/
noncomputable def wsTagLaw {N : ℕ} (s bds β : ℝ) (b : OneParticle d → ℝ) (i : Fin N)
    (X : ParticleConfig d N) : Measure (OneParticle d) :=
  (bpRef b).withDensity fun z =>
    ENNReal.ofReal (Real.exp (-wsTagPot s bds β i X z) / wsTagZ s bds β b i X)

/-- `Var(f | X_{-i}) = Var_{ν_{X,i}} f(X^{i → ·})`. -/
noncomputable def wsTagVar {N : ℕ} (s bds β : ℝ) (b : OneParticle d → ℝ)
    (f : ParticleConfig d N → ℝ) (i : Fin N) (X : ParticleConfig d N) : ℝ :=
  Var[fun z => f (cfgUpdate X i z); wsTagLaw s bds β b i X]

/-- `∑_i E_P[Var(f | X_{-i})]` (as an extended nonnegative number: no integrability junk). -/
noncomputable def wsCondVarSum (d N : ℕ) (s bds β : ℝ) (b : OneParticle d → ℝ)
    (f : ParticleConfig d N → ℝ) : ℝ≥0∞ :=
  ∑ i : Fin N, ∫⁻ X, ENNReal.ofReal (wsTagVar s bds β b f i X) ∂bpLaw d N s bds β b

/-! ### Fixed `n` (L3712–L3753) -/

/-- **Heat-bath tensorization at fixed `n`** (`thm:boundedprofile#heat-bath-minorization` with the
variance identities, L3714–L3747): `c_n Var_P f ≤ ∑_i E_P[Var(f | X_{-i})]`, `c_n > 0` uniform in
`β ∈ [0,B]` and the smooth class (source constant `c_n 2^{-n} / (8n)`). -/
def FixedNTensorizationStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∀ n : ℕ, 2 ≤ n → ∃ c : ℝ, 0 < c ∧
    ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
    ∀ f : ParticleConfig d n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ENNReal.ofReal (c * LawVariance (bpLaw d n s bds β b) f) ≤ wsCondVarSum d n s bds β b f

/-- **Conditional variances at fixed `n`** (L3748–L3753: "the unrestricted weighted grid and
bounded-mobile-cube comparison of `pr:euclidean-bulk` bounds this last sum by `C_n ℰ_P(f)`"). -/
def FixedNCondVarStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 ≤ C ∧
    ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
    ∀ f : ParticleConfig d n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      wsCondVarSum d n s bds β b f ≤ ENNReal.ofReal (C * PhysicalEnergy (bpLaw d n s bds β b) f)

/-! ### Large `N` (L3700–L3710) -/

/-- **Centered bulk inequality on `𝒜_N` for large `N`** (L3700–L3710): for `K, M` above
thresholds there are `C, N₀` with the centered inequality for all `N ≥ N₀`, uniformly in
`β ∈ [0,B]` and the smooth class. -/
def WSCenteredLargeNStmt : Prop :=
  ∀ (d : ℕ) (s bds : ℝ), BPParams d s bds →
  ∀ B L C₁ κ α : ℝ, ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
    ∃ C : ℝ, ∃ N₀ : ℕ, 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ b : OneParticle d → ℝ, SmoothBPClass s L κ α C₁ b →
      ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∫ X in admissible d s K (wholeU d s) M N,
            (f X - (∫ Y in admissible d s K (wholeU d s) M N, f Y ∂bpLaw d N s bds β b) /
              (bpLaw d N s bds β b).real (admissible d s K (wholeU d s) M N)) ^ 2
            ∂bpLaw d N s bds β b ≤
          C * PhysicalEnergy (bpLaw d N s bds β b) f

end RieszPoincare.Providers.WholeSpaceBulk
