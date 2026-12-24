module

public import RieszPoincare.Providers.SmoothCase.Middle.Assembly
public import RieszPoincare.Providers.SmoothCase.Middle.Smooth
public import RieszPoincare.Providers.TorusPair.CommonIBP
public import RieszPoincare.Providers.TorusPair.CovarianceNorm

@[expose] public section

set_option autoImplicit false

/-!
# Concrete objects of the core of `eq:middle` (source §2.5, L926–L1292)

INTERNAL PROVIDER DEFINITIONS (no frozen counterpart), citing
`Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §2.5 (`sec:middle`).
Throughout `r = 2^{-j}`, `u = (d+s)/2`, `J = 1+j`, `K_j = J^m`, `ξ = 2+s-t`.

* `LxS`, `wS`, `hQ` — **route deviation (smoothing of `L_{X_N}`, L978–L979).**  The source uses
  the Lipschitz level `L_{X_N} = max{1, max n_Q/(N R^u)}` and "smooth approximation" to use
  `h_Q = f √w_Q` in the differential identities.  We use instead the log-sum-exp smoothing
  `L̃ = T log(e^{1/T} + ∑_{Q} e^{(n_Q/(N R^u))/T})`, `T = 1/log(#cubes + 1)`, which satisfies
  `L_{X_N} ≤ L̃ ≤ L_{X_N} + 1` (`Lx_le_LxS`, `LxS_le_Lx_add_one`) and is `C^∞`; the weight
  `w̃_Q = e^{-L̃} p_Q` then satisfies `w_Q ≤ e w̃_Q` (`wQ_le_wS`), so it suffices to prove the
  integrated bound for `w̃_Q`, with `h_Q = f √w̃_Q` smooth.
* `tnorm`, `RX`, `profH`, `chiP` — the torus distance `|x-c|`, `R_x = r + |x-c|`, the profile
  `h(x) = (1 + r^{-2} ∑_a sin²(π(x_a-c_a)))^{-d/4}` and `χ = h²` (`eq:middle#cutoff-profile`,
  L983–L988).
* `locField` — the localized shears of `eq:localized` (L1033–L1040) for all `k ∈ ℤ^d` with
  `|k| ≥ R = K_j/r`.  **Route deviation (frame):** instead of an orthonormal basis `e` of `k^⊥`
  we use the Parseval frame `e = P_k e_a`, `a = 1..d`, of `k^⊥` (`∑_a P_k e_a ⊗ P_k e_a = P_k`);
  all family sums used by the source (`∑_v v⊗v`, `∑_v (v·∇)v`, `∑_v v·∇div v`, `∑_v |D_v h|²`,
  `∑_v D_v² U`, `∑_v D_v div D_v`) are quadratic in `v` and depend on the basis only through
  `∑_e e⊗e = P_k`, so they coincide with the source's.
* `famSq`, `famSecond`, `famDivDer` — `∑_v |D_v F|²`, `∑_v D_v² F`, `∑_v D_v div_{X_N} D_v`
  over a family (as `tsum`s; `D_v` = `TorusPair.commonDeriv`).
* `Upot` — `U = -∑_i b(x_i) + β H_N`.
* `AdmT`, `VProps`, `InRange` — the exponent `t` of `sec:pair#exponent-t`, the properties of
  the first-order field of `eq:V`, and the range of `eq:middle`.
-/

open MeasureTheory Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d : ℕ}

/-! ### Smoothed occupation level and selection weights -/

/-- Temperature `T = 1/log(#cubes + 1)` of the smoothed maximum. -/
noncomputable def lseTemp (d j : ℕ) : ℝ := (Real.log (((levelCells d j).card : ℝ) + 1))⁻¹

/-- Smoothed occupation level `L̃ = T log(e^{1/T} + ∑_{R ≥ r} e^{(n_Q/(N R^u))/T})`. -/
noncomputable def LxS (d : ℕ) (u : ℝ) {N : ℕ} (j : ℕ) (X : Configuration d N) : ℝ :=
  lseTemp d j * Real.log (Real.exp (1 / lseTemp d j) +
    ∑ p ∈ levelCells d j, Real.exp (nQ d p.1 p.2 X / mr N u p.1 / lseTemp d j))

/-- Smoothed selection weight `w̃_Q = e^{-L̃} p_Q`. -/
noncomputable def wS (d : ℕ) (u : ℝ) {N : ℕ} (j : ℕ) (X : Configuration d N)
    (κ : Fin d → ℤ) : ℝ :=
  Real.exp (-LxS d u j X) * pQ d u j X κ

/-- The test `h_Q = f √w̃_Q`. -/
noncomputable def hQ (d : ℕ) (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ)
    (f : Configuration d N → ℝ) (X : Configuration d N) : ℝ :=
  f X * √(wS d u j X κ)

/-! ### Profile -/

/-- Euclidean torus norm `|z|` of a displacement `z ∈ 𝕋^d`. -/
noncomputable def tnorm (z : UnitAddTorus (Fin d)) : ℝ := √(∑ a, ‖z a‖ ^ 2)

/-- `R_x = r + |x - c|`, `r = 2^{-j}`. -/
noncomputable def RX (j : ℕ) (c x : UnitAddTorus (Fin d)) : ℝ := ((2 : ℝ) ^ j)⁻¹ + tnorm (x - c)

/-- The profile `h(x) = (1 + r^{-2} ∑_a sin²(π(x_a - c_a)))^{-d/4}` (L983–L986). -/
noncomputable def profH (d j : ℕ) (c x : UnitAddTorus (Fin d)) : ℝ :=
  (1 + ((2 : ℝ) ^ j) ^ 2 * ∑ a, Real.sin (π * ‖x a - c a‖) ^ 2) ^ (-((d : ℝ) / 4))

/-- `χ = h²`. -/
noncomputable def chiP (d j : ℕ) (c x : UnitAddTorus (Fin d)) : ℝ := profH d j c x ^ 2

/-! ### The localized family -/

/-- Frequencies `k ∈ ℤ^d` with `|k| ≥ R`. -/
abbrev HighFreq (d : ℕ) (R : ℝ) : Type := {k : Fin d → ℤ // R ≤ ‖freqVec k‖}

/-- Index of the localized family: frequency, frame vector `P_k e_a`, cosine (`true`)/sine. -/
abbrev LocIdx (d : ℕ) (R : ℝ) : Type := HighFreq d R × Fin d × Bool

/-- The radius `K_j / r = (1+j)^m 2^j` of the retained frequencies. -/
noncomputable def locRad (mexp j : ℕ) : ℝ := (1 + (j : ℝ)) ^ mexp * (2 : ℝ) ^ j

/-- **`eq:localized`** (L1033–L1040), Parseval-frame form:
`v(x) = |k|^{-(d+ξ)/2} h(x) cos/sin(2π k·x) P_k e_a`. -/
noncomputable def locField (d j : ℕ) (c : UnitAddTorus (Fin d)) (ξ R : ℝ) (v : LocIdx d R)
    (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (profH d j c x * ‖freqVec v.1.1‖ ^ (-((d : ℝ) + ξ) / 2) *
    (if v.2.2 then Real.cos else Real.sin)
      (2 * π * inner ℝ (freqVec v.1.1) (torusRep d x))) •
    projPerp (freqVec v.1.1) (EuclideanSpace.single v.2.1 1)

/-! ### Family sums -/

/-- `∑_v |D_v F|²`. -/
noncomputable def famSq {N : ℕ} {ι : Type*}
    (v : ι → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : Configuration d N → ℝ) (X : Configuration d N) : ℝ :=
  ∑' i, commonDeriv (v i) F X ^ 2

/-- `∑_v D_v² F`. -/
noncomputable def famSecond {N : ℕ} {ι : Type*}
    (v : ι → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : Configuration d N → ℝ) (X : Configuration d N) : ℝ :=
  ∑' i, commonDeriv (v i) (commonDeriv (v i) F) X

/-- `∑_v D_v div_{X_N} D_v`. -/
noncomputable def famDivDer {N : ℕ} {ι : Type*}
    (v : ι → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Configuration d N) : ℝ :=
  ∑' i, commonDeriv (v i) (commonDiv (N := N) (v i)) X

/-- `U = -∑_i b(x_i) + β H_N` (the potential of `smoothLaw`). -/
noncomputable def Upot (d : ℕ) (s a : ℝ) (N : ℕ) (β : ℝ) (b : UnitAddTorus (Fin d) → ℝ)
    (X : Configuration d N) : ℝ :=
  -∑ i, b (X i) + β * PairEnergy (RieszKernel d s a 0) X

/-! ### Parameters, first-order field, range -/

/-- Admissible exponent `t` (`sec:pair#exponent-t`, L493–L498): `u < t < d`, and
`s + 1 - α < t` whenever `s + 1 - α < d` (the case in which `b₃ ≠ 0` is allowed). -/
def AdmT (d : ℕ) (s α t : ℝ) : Prop :=
  ((d : ℝ) + s) / 2 < t ∧ t < (d : ℝ) ∧ (s + 1 - α < (d : ℝ) → s + 1 - α < t)

/-- The properties of the first-order field of **`eq:V`** (L989–L993) for the cube `(j, κ)`
(centre `c`): smooth, `div V = ψ_Q - ∫ψ_Q`, `|V| ≤ C R_x χ`, `|∇V| ≤ C χ`. -/
def VProps (d j : ℕ) (κ : Fin d → ℤ) (C : ℝ)
    (V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContDiff ℝ ∞ (fun z => V (torusProj d z)) ∧
  (∀ x, torusDiv V x = psiQ d j κ x - ∫ y, psiQ d j κ y) ∧
  (∀ x, ‖V x‖ ≤ C * RX j (cellCenter d j κ) x * chiP d j (cellCenter d j κ) x) ∧
  (∀ z, ‖fderiv ℝ (fun z => V (torusProj d z)) z‖ ≤
    C * chiP d j (cellCenter d j κ) (torusProj d z))

/-- The range of `eq:middle` (L918–L924) with threshold `r₀`. -/
def InRange (d : ℕ) (s a B L κ α η r₀ : ℝ) (N : ℕ) (β : ℝ)
    (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ) (f : Configuration d N → ℝ) (j : ℕ) :
    Prop :=
  2 ≤ N ∧ 0 ≤ β ∧ β ≤ B ∧ SmoothRef d s L κ α b b₁ b₂ b₃ c₀ ∧ f ∈ SmoothCore d N ∧
    ∫ X, f X ^ 2 ∂(smoothLaw d s a N β b) = 1 ∧ j ≤ hLevel s N ∧
    (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹ ∧ ((2 : ℝ) ^ j)⁻¹ ≤ r₀

end RieszPoincare.Providers.SmoothCase.MiddleCore
