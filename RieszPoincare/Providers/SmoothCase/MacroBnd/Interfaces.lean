module

public import RieszPoincare.Providers.SmoothCase.Macro.Main
public import RieszPoincare.Providers.TorusPair.RegCommon
public import Tablet.BackgroundPotential
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

set_option autoImplicit false

/-!
# `eq:macrobnd`: node interfaces of the macroscopic density bound

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, Section `sec:macro`,
statement L654–L664, proof L666–L855; `lem:ann` L578–L645.

One `def … : Prop` per graph node of the chain (`depgraph/DEPGRAPH.md`, nodes `eq:macrobnd#*`,
`eq:weak#*`, `eq:weak`, and the consumed part of `lem:ann`).  NONE of them is assumed: they are
premises of conditional assemblies (`Assembly.lean`) or proved in separate files.

## Carriers (internal provider definitions, no frozen counterpart)
* `𝕋^d = UnitAddTorus (Fin d)` with its Haar probability `volume` (`dm`, L50); `torusDist` the
  torus distance (`TorusPair.torusDist`), `torusDiam d = √d / 2` its diameter (`diam(𝕋^d)`).
* `SmoothField v`: `v : 𝕋^d → ℝ^d` with `C^∞` periodic lift (a smooth vector field);
  `TorusPair.torusDiv v` its divergence (computed on the lift).
* `gradG d s a x = ∇g(x)` (gradient of the lift of `g = RieszKernel d s a 0` at the representative
  of `x`); `pairK v x y = (v(x) - v(y))·∇g(x - y)` the symmetrized pair kernel of `eq:weak`.
* `uEnergy u μ = ∬ |x - y|^{-u} dμ dμ` in `[0, ∞]` (`ℝ≥0∞`-power, so atoms give `∞`).
* `measFourier μ ℓ = μ̂(ℓ) = ∫ e^{-2πiℓ·x} dμ(x)`; `freqVec ℓ` the frequency in `ℝ^d`
  (`|ℓ| = ‖freqVec ℓ‖`); `hSob d s μ = ∑_{ℓ≠0} |ℓ|^{2-p} |μ̂(ℓ)|²`, `truncSob d s R μ =
  ∑_{ℓ≠0} min(|ℓ|², R²) |ℓ|^{-p} |μ̂(ℓ)|²`, `p = d - s` (in `[0, ∞]`).
* `annT d s a R = T_R = S_w : D²g` (`lem:ann`, L579–L580) with `w` uniform of total mass one on
  `R ≤ |k| ≤ 2R` (`TorusPair.annWeight`, `TorusPair.annulus`, `TorusPair.covSK`,
  `TorusPair.hessPair`), evaluated at the representative of `z`.
* `IsDensity μ ρ`: `μ = ρ dm`; `HasWeakGrad u G`: `∇u = G` in distributions on `𝕋^d`
  (`∫ u div v = -∫ G·v` for all smooth fields `v`); `g * ρ = BackgroundPotential g ρ`.
* `IsCylinder Φ`: `Φ(μ) = φ(μ[ψ₁], …, μ[ψ_m])` with `φ`, `ψ_a` smooth (L740–L746).
* `IsMollifier η ε`: smooth nonnegative approximate identity supported within distance `ε`.
* `MacroLimit …`: the situation of `sec:macro` (L654–L659) — a hypothetical sequence of `eq:bad`
  (`BadSeq`), a subsequence `φ` along which the law of `μ_N` under `f_N² P` converges to `Π = Q`
  and `β_N → βlim`.
* The gradient bound `L_b` of the source (`|∇b_N| ≤ L_b`) is `3L` for the smooth class
  `SmoothRef` (`b = b₁ + b₂ + b₃ + c₀`, each summand `L`-Lipschitz).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MacroBnd

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.TorusPair

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Carriers -/

/-- The diameter `√d / 2` of `𝕋^d = ℝ^d/ℤ^d` for the torus distance. -/
noncomputable def torusDiam (d : ℕ) : ℝ := Real.sqrt d / 2

/-- A smooth vector field on `𝕋^d`: its periodic lift is `C^∞`. -/
def SmoothField {d : ℕ} (v : UnitAddTorus (Fin d) → E d) : Prop :=
  ContDiff ℝ ∞ (fun z => v (torusProj d z))

/-- `∇g(x)` for the periodic Riesz kernel `g = RieszKernel d s a 0`, computed on the periodic
lift at the representative of `x` (the gradient of a non-differentiable point is `0`; only
`x ≠ 0` matters). -/
noncomputable def gradG (d : ℕ) (s a : ℝ) (x : UnitAddTorus (Fin d)) : E d :=
  gradient (fun z => RieszKernel d s a 0 (torusProj d z)) (torusRep d x)

/-- The symmetrized pair kernel `(v(x) - v(y))·∇g(x - y)` of `eq:weak` (L770–L771). -/
noncomputable def pairK {d : ℕ} (s a : ℝ) (v : UnitAddTorus (Fin d) → E d)
    (x y : UnitAddTorus (Fin d)) : ℝ :=
  ⟪v x - v y, gradG d s a (x - y)⟫

/-- The pair integral `∬ (v(x) - v(y))·∇g(x - y) dμ(x) dμ(y)` (iterated). -/
noncomputable def pairInt {d : ℕ} (s a : ℝ) (v : UnitAddTorus (Fin d) → E d) (μ : EmpSpace d) :
    ℝ :=
  ∫ x, ∫ y, pairK s a v x y ∂μ.toMeasure ∂μ.toMeasure

/-- The left side of `eq:weak` before the absolute value:
`∫ div v dμ - (β/2) ∬ (v(x) - v(y))·∇g(x - y) dμ dμ` (the pair term is `0` at `β = 0`). -/
noncomputable def weakDefect {d : ℕ} (s a β : ℝ) (v : UnitAddTorus (Fin d) → E d)
    (μ : EmpSpace d) : ℝ :=
  ∫ x, torusDiv v x ∂μ.toMeasure - β / 2 * pairInt s a v μ

/-- The `u`-energy `∬ |x - y|^{-u} dμ dμ ∈ [0, ∞]` (torus distance; `0^{-u} = ∞`). -/
noncomputable def uEnergy {d : ℕ} (u : ℝ) (μ : EmpSpace d) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (torusDist x y)) ^ (-u) ∂μ.toMeasure ∂μ.toMeasure

/-- The Fourier coefficient `μ̂(ℓ) = ∫ e^{-2πiℓ·x} dμ(x)` of a measure on `𝕋^d`. -/
noncomputable def measFourier {d : ℕ} (μ : Measure (UnitAddTorus (Fin d))) (ℓ : Fin d → ℤ) : ℂ :=
  ∫ x, UnitAddTorus.mFourier (-ℓ) x ∂μ

/-- `∑_{ℓ≠0} |ℓ|^{2-p} |μ̂(ℓ)|²`, `p = d - s` (the `H^{1-p/2}` seminorm squared, L719). -/
noncomputable def hSob (d : ℕ) (s : ℝ) (μ : EmpSpace d) : ℝ≥0∞ :=
  ∑' ℓ : Fin d → ℤ, if ℓ = 0 then 0 else
    ENNReal.ofReal (‖freqVec ℓ‖ ^ (2 - ((d : ℝ) - s)) * ‖measFourier μ.toMeasure ℓ‖ ^ 2)

/-- `∑_{ℓ≠0} min(|ℓ|², R²) |ℓ|^{-p} |μ̂(ℓ)|²`, `p = d - s` (L712–L714). -/
noncomputable def truncSob (d : ℕ) (s : ℝ) (R : ℕ) (μ : EmpSpace d) : ℝ≥0∞ :=
  ∑' ℓ : Fin d → ℤ, if ℓ = 0 then 0 else
    ENNReal.ofReal (min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) * ‖freqVec ℓ‖ ^ (-((d : ℝ) - s)) *
      ‖measFourier μ.toMeasure ℓ‖ ^ 2)

/-- `T_R = S_w : D²g` (`lem:ann`, L579–L580; `S_w` from `sec:pair#pair-hessian-sum`, L425–L428)
with `w_k` uniform of total mass one on `R ≤ |k| ≤ 2R`, at the representative of `z`. -/
noncomputable def annT (d : ℕ) (s a : ℝ) (R : ℕ) (z : UnitAddTorus (Fin d)) : ℝ :=
  hessPair (covSK (annWeight d R) (annulus d R) (torusRep d z))
    (fderiv ℝ (fderiv ℝ (fun y => RieszKernel d s a 0 (torusProj d y))) (torusRep d z))

/-- `μ` has the density `ρ` with respect to Haar probability `dm`. -/
def IsDensity {d : ℕ} (μ : EmpSpace d) (ρ : UnitAddTorus (Fin d) → ℝ) : Prop :=
  Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
    μ.toMeasure = (volume : Measure (UnitAddTorus (Fin d))).withDensity
      (fun x => ENNReal.ofReal (ρ x))

/-- `∇u = G` in distributions on `𝕋^d`: `u, G ∈ L¹` and `∫ u div v dm = -∫ G·v dm` for every
smooth vector field `v`. -/
def HasWeakGrad {d : ℕ} (u : UnitAddTorus (Fin d) → ℝ) (G : UnitAddTorus (Fin d) → E d) :
    Prop :=
  Integrable u ∧ Integrable G ∧
    ∀ v : UnitAddTorus (Fin d) → E d, SmoothField v →
      ∫ x, u x * torusDiv v x = -∫ x, ⟪G x, v x⟫

/-- A smooth cylinder function `Φ(μ) = φ(μ[ψ₁], …, μ[ψ_m])` on `𝒫(𝕋^d)` (L740–L746). -/
def IsCylinder {d : ℕ} (Φ : EmpSpace d → ℝ) : Prop :=
  ∃ (m : ℕ) (φ : (Fin m → ℝ) → ℝ) (ψ : Fin m → UnitAddTorus (Fin d) → ℝ),
    ContDiff ℝ ∞ φ ∧ (∀ i, ContDiff ℝ ∞ (fun z => ψ i (torusProj d z))) ∧
      ∀ μ : EmpSpace d, Φ μ = φ (fun i => ∫ x, ψ i x ∂μ.toMeasure)

/-- A smooth nonnegative approximate identity on `𝕋^d` supported within distance `ε` (L705). -/
def IsMollifier {d : ℕ} (η : UnitAddTorus (Fin d) → ℝ) (ε : ℝ) : Prop :=
  ContDiff ℝ ∞ (fun z => η (torusProj d z)) ∧ (∀ z, 0 ≤ η z) ∧ ∫ z, η z = 1 ∧
    ∀ z, ε ≤ torusDist z 0 → η z = 0

/-- The mollified density `(η * μ)(x) = ∫ η(x - y) dμ(y)`. -/
noncomputable def mollify {d : ℕ} (η : UnitAddTorus (Fin d) → ℝ) (μ : EmpSpace d)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∫ y, η (x - y) ∂μ.toMeasure

/-- The situation of `sec:macro` (L654–L659): a hypothetical sequence of `eq:bad`, a subsequence
`φ` along which the law of the empirical measure `μ_N` under `f_N² P` converges to `Q` (`Π`),
and `β_N → βlim` along `φ`. -/
def MacroLimit (d : ℕ) (s a B L κ α : ℝ) (N : ℕ → ℕ) (β : ℕ → ℝ)
    (b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ) (c₀ : ℕ → ℝ)
    (f : ∀ k, Configuration d (N k) → ℝ) (φ : ℕ → ℕ) (Q : ProbabilityMeasure (EmpSpace d))
    (βlim : ℝ) : Prop :=
  BadSeq d s a B L κ α N β b b₁ b₂ b₃ c₀ f ∧ StrictMono φ ∧
    (∀ F : EmpSpace d →ᵇ ℝ,
      Tendsto (fun k => ∫ X, f (φ k) X ^ 2 * F (emp X)
          ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))))
        atTop (𝓝 (∫ μ, F μ ∂(Q : Measure (EmpSpace d))))) ∧
    Tendsto (fun k => β (φ k)) atTop (𝓝 βlim)

/-! ### Node statements -/

/-- **`eq:macrobnd#empirical-limit-extraction`** (L654–L659), in the form consumed here: the
law limit `Π = Q` along `φ` is given (its compactness extraction is in
`Macro.macroLevels_of_macroBnd`); a further subsequence has `β_N → β ∈ [0, B]`. -/
def EmpiricalLimitExtractionStmt : Prop :=
  ∀ (d : ℕ) (s a B L κ α : ℝ) (N : ℕ → ℕ) (β : ℕ → ℝ)
    (b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ) (c₀ : ℕ → ℝ)
    (f : ∀ k, Configuration d (N k) → ℝ),
    BadSeq d s a B L κ α N β b b₁ b₂ b₃ c₀ f →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ Q : ProbabilityMeasure (EmpSpace d),
      (∀ F : EmpSpace d →ᵇ ℝ,
        Tendsto (fun k => ∫ X, f (φ k) X ^ 2 * F (emp X)
            ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))))
          atTop (𝓝 (∫ μ, F μ ∂(Q : Measure (EmpSpace d))))) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ βlim : ℝ, 0 ≤ βlim ∧ βlim ≤ B ∧
        MacroLimit d s a B L κ α N β b b₁ b₂ b₃ c₀ f (φ ∘ ψ) Q βlim

/-- **`eq:macrobnd#limit-u-energy`** (L666–L682), `β > 0`, `u = (d + s)/2`: for large `N`,
`N^{-2} E_P[f_N² ∑_{i≠j} |x_i - x_j|^{-u}] ≤ C`; `∫ ∬ |x - y|^{-u} dμ dμ dΠ(μ) ≤ C`, so
`Π`-a.e. `μ` has finite `u`-energy (used at L704); and `Π`-a.e. `μ` has no atoms. -/
def LimitUEnergyStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ βlim : ℝ, 0 < βlim → ∃ C : ℝ,
      ∀ (N : ℕ → ℕ) (β : ℕ → ℝ) (b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ) (c₀ : ℕ → ℝ)
        (f : ∀ k, Configuration d (N k) → ℝ) (φ : ℕ → ℕ) (Q : ProbabilityMeasure (EmpSpace d)),
        MacroLimit d s a B L κ α N β b b₁ b₂ b₃ c₀ f φ Q βlim →
        (∀ᶠ k in atTop, ((N (φ k) : ℝ) ^ 2)⁻¹ * ∫ X, f (φ k) X ^ 2 *
            ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-(((d : ℝ) + s) / 2)) else 0)
            ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) ≤ C) ∧
        ∫⁻ μ, uEnergy (((d : ℝ) + s) / 2) μ ∂(Q : Measure (EmpSpace d)) ≤ ENNReal.ofReal C ∧
        (∀ᵐ μ ∂(Q : Measure (EmpSpace d)), uEnergy (((d : ℝ) + s) / 2) μ ≠ ⊤) ∧
        ∀ᵐ μ ∂(Q : Measure (EmpSpace d)), ∀ x, μ.toMeasure {x} = 0

/-- **`eq:macrobnd#diagonal-cutoff`** (L684–L697, generalized per graph Rev1 to kernels
`|K(z)| ≤ C_K(1 + |z|^{-s})` continuous off zero; instances `T_R` and the `eq:weak` pair kernel),
`β > 0`, `0 < a ≤ 1`: the near-diagonal pair mass is `≤ C C_K a^{u-s}` for large `N` and for the
limit, hence pair integrals of `K` (against bounded continuous weights `F(μ)`) pass to the
empirical limit. -/
def DiagonalCutoffStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ (N : ℕ → ℕ) (β : ℕ → ℝ) (b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ) (c₀ : ℕ → ℝ)
      (f : ∀ k, Configuration d (N k) → ℝ) (φ : ℕ → ℕ) (Q : ProbabilityMeasure (EmpSpace d))
      (βlim : ℝ),
      MacroLimit d s a B L κ α N β b b₁ b₂ b₃ c₀ f φ Q βlim → 0 < βlim →
      ∃ C : ℝ, ∀ (K : UnitAddTorus (Fin d) → ℝ) (CK : ℝ), ContinuousOn K {0}ᶜ →
        (∀ z, |K z| ≤ CK * (1 + torusDist z 0 ^ (-s))) →
        (∀ r : ℝ, 0 < r → r ≤ 1 →
          (∀ᶠ k in atTop, ((N (φ k) : ℝ) ^ 2)⁻¹ * ∫ X, f (φ k) X ^ 2 *
              ∑ i, ∑ j, (if i ≠ j ∧ torusDist (X i) (X j) < r then |K (X i - X j)| else 0)
              ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))) ≤
            C * CK * r ^ (((d : ℝ) + s) / 2 - s)) ∧
          ∫⁻ μ, ∫⁻ x, ∫⁻ y, ENNReal.ofReal
              (if torusDist x y < r then |K (x - y)| else 0) ∂μ.toMeasure ∂μ.toMeasure
              ∂(Q : Measure (EmpSpace d)) ≤
            ENNReal.ofReal (C * CK * r ^ (((d : ℝ) + s) / 2 - s))) ∧
        ∀ F : EmpSpace d →ᵇ ℝ,
          Tendsto (fun k => ∫ X, f (φ k) X ^ 2 * F (emp X) *
              (((N (φ k) : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, (if i ≠ j then K (X i - X j) else 0))
              ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k))))
            atTop (𝓝 (∫ μ, F μ * ∫ x, ∫ y, K (x - y) ∂μ.toMeasure ∂μ.toMeasure
              ∂(Q : Measure (EmpSpace d))))

/-- **`lem:ann`, the parts consumed by `eq:macrobnd`** (L578–L587): for all sufficiently large
integers `R`, `T̂_R(0) = 0`, `|T_R(z)| ≤ C_R(1 + |z|^{-s})`, and `eq:fourier`:
`-T̂_R(ℓ) ≥ c min(|ℓ|², R²) ĝ(ℓ)` for `ℓ ≠ 0`, with `c > 0` independent of `R`.  (Being proved
by T-S5; NOT proved or assumed here.) -/
def AnnStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a : ℝ) (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a),
    ∃ R₀ : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, R₀ ≤ R →
      UnitAddTorus.mFourierCoeff (fun z => (annT d s a R z : ℂ)) 0 = 0 ∧
      (∃ CR : ℝ, ∀ z, |annT d s a R z| ≤ CR * (1 + torusDist z 0 ^ (-s))) ∧
      ∀ ℓ : Fin d → ℤ, ℓ ≠ 0 →
        c * min (‖freqVec ℓ‖ ^ 2) ((R : ℝ) ^ 2) *
            (UnitAddTorus.mFourierCoeff (fun z => (RieszKernel d s a 0 z : ℂ)) ℓ).re ≤
          -(UnitAddTorus.mFourierCoeff (fun z => (annT d s a R z : ℂ)) ℓ).re

/-- **`eq:macrobnd#limit-TR-energy`** (L698–L703), `β > 0`: for every large integer `R`,
`-(β/2) ∫ ∬ T_R(x - y) dμ dμ dΠ(μ) ≤ C` (`C` independent of `R` and of the sequence; the
`Π`-integrand is integrable). -/
def LimitTREnergyStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∃ C : ℝ, ∃ R₀ : ℕ,
      ∀ (N : ℕ → ℕ) (β : ℕ → ℝ) (b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ) (c₀ : ℕ → ℝ)
        (f : ∀ k, Configuration d (N k) → ℝ) (φ : ℕ → ℕ) (Q : ProbabilityMeasure (EmpSpace d))
        (βlim : ℝ),
        MacroLimit d s a B L κ α N β b b₁ b₂ b₃ c₀ f φ Q βlim → 0 < βlim →
        ∀ R : ℕ, R₀ ≤ R →
          Integrable (fun μ : EmpSpace d => ∫ x, ∫ y, annT d s a R (x - y) ∂μ.toMeasure
            ∂μ.toMeasure) (Q : Measure (EmpSpace d)) ∧
          -(βlim / 2) * ∫ μ, ∫ x, ∫ y, annT d s a R (x - y) ∂μ.toMeasure ∂μ.toMeasure
            ∂(Q : Measure (EmpSpace d)) ≤ C

/-- **`eq:macrobnd#mollified-energy-convergence`** (L704–L710): for `μ` of finite `u`-energy and
large `R`, the `T_R`-energies of the mollified measures `η_ε * μ` converge to that of `μ` as
`ε → 0`. -/
def MollifiedEnergyConvergenceStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a : ℝ) (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a),
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ μ : EmpSpace d, uEnergy (((d : ℝ) + s) / 2) μ ≠ ⊤ →
      ∀ (η : ℕ → UnitAddTorus (Fin d) → ℝ) (ε : ℕ → ℝ),
        Tendsto ε atTop (𝓝[>] 0) → (∀ n, IsMollifier (η n) (ε n)) →
        Tendsto (fun n => ∫ x, ∫ y, annT d s a R (x - y) * mollify (η n) μ x * mollify (η n) μ y)
          atTop (𝓝 (∫ x, ∫ y, annT d s a R (x - y) ∂μ.toMeasure ∂μ.toMeasure))

/-- **`eq:macrobnd#fourier-sobolev-bound`** (L710–L721), `β > 0`, `p = d - s`:
`∫ ∑_{ℓ≠0} min(|ℓ|², R²) |ℓ|^{-p} |μ̂(ℓ)|² dΠ ≤ C/β` for large `R`, and
`∫ ∑_{ℓ≠0} |ℓ|^{2-p} |μ̂(ℓ)|² dΠ < ∞`, so the sum is finite for `Π`-a.e. `μ` (L722). -/
def FourierSobolevStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∃ C : ℝ, ∃ R₀ : ℕ,
      ∀ (N : ℕ → ℕ) (β : ℕ → ℝ) (b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ) (c₀ : ℕ → ℝ)
        (f : ∀ k, Configuration d (N k) → ℝ) (φ : ℕ → ℕ) (Q : ProbabilityMeasure (EmpSpace d))
        (βlim : ℝ),
        MacroLimit d s a B L κ α N β b b₁ b₂ b₃ c₀ f φ Q βlim → 0 < βlim →
        (∀ R : ℕ, R₀ ≤ R →
          ∫⁻ μ, truncSob d s R μ ∂(Q : Measure (EmpSpace d)) ≤ ENNReal.ofReal (C / βlim)) ∧
        ∫⁻ μ, hSob d s μ ∂(Q : Measure (EmpSpace d)) < ⊤ ∧
        ∀ᵐ μ ∂(Q : Measure (EmpSpace d)), hSob d s μ ≠ ⊤

/-- **`eq:macrobnd#density-regularity`** (L722–L733): a probability `μ` on `𝕋^d` with
`∑_{ℓ≠0} |ℓ|^{2-p} |μ̂(ℓ)|² < ∞` (`p = d - s ∈ (0, 2)`) has a density `ρ ∈ H^{1-p/2} ⊂ L²`;
`∇(g * ρ) ∈ L²` with `‖∇ g * ρ‖₂² ≤ C ∑_{ℓ≠0} |ℓ|^{2-p} |ρ̂(ℓ)|²`; and `ρ (∇g * ρ) ∈ L¹`. -/
def DensityRegularityStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a : ℝ) (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a),
    ∃ C : ℝ, ∀ μ : EmpSpace d, hSob d s μ ≠ ⊤ →
      ∃ ρ : UnitAddTorus (Fin d) → ℝ, IsDensity μ ρ ∧ MemLp ρ 2 ∧
        ∃ G : UnitAddTorus (Fin d) → E d, MemLp G 2 ∧
          HasWeakGrad (BackgroundPotential (RieszKernel d s a 0) ρ) G ∧
          ∫ x, ‖G x‖ ^ 2 ≤ C * (hSob d s μ).toReal ∧
          Integrable (fun x => ρ x * ‖G x‖)

/-- **`eq:weak#cylinder-ibp`** (L735–L758): `eq:first` for `f_N² Φ(μ_N)` and the field
`(v(x_i))_i`, divided by `N`: the `f_N`-derivative term is `≤ 2‖Φ‖_∞‖v‖_∞ N^{-1/2} E_P(f)^{1/2}`,
the `Φ`-derivative terms are `O(1/N)`, the one-body term is bounded by `L_b ∫|v| dμ_N` inside the
nonnegative test (`L_b = 3L`); the symmetrized pair kernel is `O_v(1 + |x - y|^{-s})`. -/
def CylinderIbpStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ v : UnitAddTorus (Fin d) → E d, SmoothField v →
      (∃ Cv : ℝ, ∀ x y, |pairK s a v x y| ≤ Cv * (1 + torusDist x y ^ (-s))) ∧
      ∀ Φ : EmpSpace d → ℝ, IsCylinder Φ → (∀ μ, 0 ≤ Φ μ) →
      ∀ MΦ Mv : ℝ, (∀ μ, Φ μ ≤ MΦ) → (∀ x, ‖v x‖ ≤ Mv) →
      ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
        ∀ (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ),
          SmoothRef d s L κ α b b₁ b₂ b₃ c₀ →
        ∀ f ∈ SmoothCore d N, ∫ X, f X ^ 2 ∂(smoothLaw d s a N β b) = 1 →
          |∫ X, f X ^ 2 * Φ (emp X) * ((N : ℝ)⁻¹ * ∑ i, torusDiv v (X i) -
              β / (2 * (N : ℝ) ^ 2) * ∑ i, ∑ j, (if i ≠ j then pairK s a v (X i) (X j) else 0))
              ∂(smoothLaw d s a N β b)| ≤
            3 * L * ∫ X, f X ^ 2 * Φ (emp X) * ((N : ℝ)⁻¹ * ∑ i, ‖v (X i)‖)
              ∂(smoothLaw d s a N β b) +
            2 * MΦ * Mv / Real.sqrt N * Real.sqrt (energy f (smoothLaw d s a N β b)) + C / N

/-- **`eq:weak#small-beta-singular`** (L759–L767): if `β_N → 0`, the singular part of the pair
term with its coefficient vanishes in the limit:
`β_N N^{-2} E_P[f_N² ∑_{i≠j} |x_i - x_j|^{-s}] → 0` (Hölder and `eq:regularity-moment`). -/
def SmallBetaSingularStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ (N : ℕ → ℕ) (β : ℕ → ℝ) (b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ) (c₀ : ℕ → ℝ)
      (f : ∀ k, Configuration d (N k) → ℝ),
      BadSeq d s a B L κ α N β b b₁ b₂ b₃ c₀ f →
      ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun k => β (φ k)) atTop (𝓝 0) →
        Tendsto (fun k => β (φ k) / (N (φ k) : ℝ) ^ 2 * ∫ X, f (φ k) X ^ 2 *
            ∑ i, ∑ j, (if i ≠ j then torusDist (X i) (X j) ^ (-s) else 0)
            ∂(smoothLaw d s a (N (φ k)) (β (φ k)) (b (φ k)))) atTop (𝓝 0)

/-- **`eq:weak#localization`** (L774–L779): if the cylinder-averaged form of `eq:weak` holds for
every smooth `v` and every nonnegative smooth cylinder weight `Φ`, and (for `β > 0`) the
`u`-energy is `Π`-integrable, then `eq:weak` holds on a single `Π`-full set for every smooth `v`
(Stone–Weierstrass on square roots; a countable `C¹`-dense family of fields and the pair bound). -/
def LocalizationStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a : ℝ) (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a),
    ∀ (Q : ProbabilityMeasure (EmpSpace d)) (βlim Lb : ℝ), 0 ≤ βlim → 0 ≤ Lb →
      (0 < βlim → ∫⁻ μ, uEnergy (((d : ℝ) + s) / 2) μ ∂(Q : Measure (EmpSpace d)) < ⊤) →
      (∀ v : UnitAddTorus (Fin d) → E d, SmoothField v →
        ∀ Φ : EmpSpace d → ℝ, IsCylinder Φ → (∀ μ, 0 ≤ Φ μ) →
          |∫ μ, Φ μ * weakDefect s a βlim v μ ∂(Q : Measure (EmpSpace d))| ≤
            Lb * ∫ μ, Φ μ * ∫ x, ‖v x‖ ∂μ.toMeasure ∂(Q : Measure (EmpSpace d))) →
      ∀ᵐ μ ∂(Q : Measure (EmpSpace d)), ∀ v : UnitAddTorus (Fin d) → E d, SmoothField v →
        |weakDefect s a βlim v μ| ≤ Lb * ∫ x, ‖v x‖ ∂μ.toMeasure

/-- **`eq:weak`** (L769–L773): for `Π`-a.e. `μ` and every smooth vector field `v`,
`|∫ div v dμ - (β/2) ∬ (v(x) - v(y))·∇g(x - y) dμ dμ| ≤ L_b ∫ |v| dμ` (`L_b = 3L`; the pair
term is zero when `β = 0`). -/
def WeakStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ (N : ℕ → ℕ) (β : ℕ → ℝ) (b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ) (c₀ : ℕ → ℝ)
      (f : ∀ k, Configuration d (N k) → ℝ) (φ : ℕ → ℕ) (Q : ProbabilityMeasure (EmpSpace d))
      (βlim : ℝ),
      MacroLimit d s a B L κ α N β b b₁ b₂ b₃ c₀ f φ Q βlim →
      ∀ᵐ μ ∂(Q : Measure (EmpSpace d)), ∀ v : UnitAddTorus (Fin d) → E d, SmoothField v →
        |weakDefect s a βlim v μ| ≤ 3 * L * ∫ x, ‖v x‖ ∂μ.toMeasure

/-- **`eq:macrobnd#zero-beta-case`** (L781–L787), deterministic content: if a probability `μ`
on `𝕋^d` satisfies `eq:weak` at `β = 0`, i.e. `|∫ div v dμ| ≤ L_b ∫ |v| dμ` for all smooth `v`
(`|∇μ| ≤ L_b μ`), then `μ` has a density `≤ exp(L_b diam 𝕋^d)`.  (With `WeakStmt` at
`βlim = 0` this is the graph node.) -/
def ZeroBetaCaseStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (Lb : ℝ), 0 ≤ Lb → ∀ μ : EmpSpace d,
    (∀ v : UnitAddTorus (Fin d) → E d, SmoothField v →
      |∫ x, torusDiv v x ∂μ.toMeasure| ≤ Lb * ∫ x, ‖v x‖ ∂μ.toMeasure) →
    ∀ A : Set (UnitAddTorus (Fin d)), MeasurableSet A →
      μ.toMeasure A ≤ ENNReal.ofReal (Real.exp (Lb * torusDiam d)) * volume A

/-- **`eq:macrobnd#pair-term-identification`** (L789–L799): for `μ = ρ dm` with `ρ ∈ L²`, finite
`u`-energy and `G = ∇(g * ρ) ∈ L²`, the pair term of `eq:weak` is
`(β/2) ∬ (v(x) - v(y))·∇g(x - y) dμ dμ = β ∫ v·(∇g * ρ) ρ dm` (stated with `β` divided out). -/
def PairTermIdStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a : ℝ) (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a),
    ∀ (μ : EmpSpace d) (ρ : UnitAddTorus (Fin d) → ℝ) (G : UnitAddTorus (Fin d) → E d),
      IsDensity μ ρ → MemLp ρ 2 → uEnergy (((d : ℝ) + s) / 2) μ ≠ ⊤ → MemLp G 2 →
      HasWeakGrad (BackgroundPotential (RieszKernel d s a 0) ρ) G →
      ∀ v : UnitAddTorus (Fin d) → E d, SmoothField v →
        pairInt s a v μ / 2 = ∫ x, ⟪v x, G x⟫ * ρ x

/-- **`eq:macrobnd#distributional-equation`** (L799–L806): the dual form of `eq:weak` for
`μ = ρ dm`, `G = ∇g * ρ`, `β > 0`: there is `F` with `|F| ≤ L_b` and
`∇ρ = ρ(F - β∇g * ρ)` in distributions (so `ρ ∈ W^{1,1}`; `F` extended by zero). -/
def DistributionalEqStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (μ : EmpSpace d) (ρ : UnitAddTorus (Fin d) → ℝ)
    (G : UnitAddTorus (Fin d) → E d) (β Lb : ℝ), 0 < β → 0 ≤ Lb →
    IsDensity μ ρ → MemLp ρ 2 → MemLp G 2 → Integrable (fun x => ρ x * ‖G x‖) →
    (∀ v : UnitAddTorus (Fin d) → E d, SmoothField v →
      |∫ x, torusDiv v x ∂μ.toMeasure - β * ∫ x, ⟪v x, G x⟫ * ρ x| ≤
        Lb * ∫ x, ‖v x‖ ∂μ.toMeasure) →
    ∃ F : UnitAddTorus (Fin d) → E d, Measurable F ∧ (∀ x, ‖F x‖ ≤ Lb) ∧
      HasWeakGrad ρ (fun x => ρ x • (F x - β • G x))

/-- **`eq:macrobnd#log-density-H1`** (L807–L837): if `∇ρ = ρ(F - β∇g * ρ)` with `|F| ≤ L_b`,
`ρ` a probability density in `L²` and `∇g * ρ ∈ L²`, then `ρ > 0` a.e., `log ρ ∈ H¹`
(`∈ L²` with `∇ log ρ = F - β ∇g * ρ`), and `∇(log ρ + β g * ρ) = F`. -/
def LogDensityH1Stmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a : ℝ) (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a),
    ∀ (μ : EmpSpace d) (ρ : UnitAddTorus (Fin d) → ℝ) (G F : UnitAddTorus (Fin d) → E d)
      (β Lb : ℝ), 0 ≤ β → 0 ≤ Lb →
      IsDensity μ ρ → MemLp ρ 2 → MemLp G 2 →
      HasWeakGrad (BackgroundPotential (RieszKernel d s a 0) ρ) G →
      Measurable F → (∀ x, ‖F x‖ ≤ Lb) →
      HasWeakGrad ρ (fun x => ρ x • (F x - β • G x)) →
      (∀ᵐ x, 0 < ρ x) ∧ MemLp (fun x => Real.log (ρ x)) 2 ∧
        HasWeakGrad (fun x => Real.log (ρ x)) (fun x => F x - β • G x) ∧
        HasWeakGrad (fun x => Real.log (ρ x) +
          β * BackgroundPotential (RieszKernel d s a 0) ρ x) F

/-- **`eq:macrobnd#jensen-sup-bound`** (L838–L853): if `h = log ρ + β g * ρ` has
`∇h = F`, `|F| ≤ L_b`, then `h` has a Lipschitz representative with `osc h ≤ L_b diam 𝕋^d`;
Jensen and `∫ g = 0` give `min h ≤ 0`; with `g ≥ -G₀` (`G₀ = ‖g₋‖_∞`) this yields
`ρ ≤ exp(L_b diam 𝕋^d + β G₀)` a.e. -/
def JensenSupBoundStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a : ℝ) (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a),
    ∀ (μ : EmpSpace d) (ρ : UnitAddTorus (Fin d) → ℝ) (F : UnitAddTorus (Fin d) → E d)
      (β Lb G₀ : ℝ), 0 ≤ β → 0 ≤ Lb →
      IsDensity μ ρ → MemLp ρ 2 → (∀ᵐ x, 0 < ρ x) → MemLp (fun x => Real.log (ρ x)) 2 →
      (∀ z, -G₀ ≤ RieszKernel d s a 0 z) →
      Measurable F → (∀ x, ‖F x‖ ≤ Lb) →
      HasWeakGrad (fun x => Real.log (ρ x) +
          β * BackgroundPotential (RieszKernel d s a 0) ρ x) F →
      (∃ h : UnitAddTorus (Fin d) → ℝ, (∀ x y, |h x - h y| ≤ Lb * torusDist x y) ∧
        h =ᵐ[volume] fun x => Real.log (ρ x) +
          β * BackgroundPotential (RieszKernel d s a 0) ρ x) ∧
      ∀ᵐ x, ρ x ≤ Real.exp (Lb * torusDiam d + β * G₀)

end RieszPoincare.Providers.SmoothCase.MacroBnd
