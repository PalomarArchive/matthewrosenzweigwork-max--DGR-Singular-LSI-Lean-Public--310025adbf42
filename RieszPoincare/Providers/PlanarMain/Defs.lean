module

public import Tablet.CanonicalLaw
public import Tablet.SmoothCore
public import Tablet.CoordinateGradient
public import RieszPoincare.Defs.torusProj
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# `th:planar` (App. B): projected bins and the counting estimate `eq:rough-count`

INTERNAL PROVIDER DEFINITIONS (no frozen counterpart), citing App. B, L4917–L4942:

* `binIdx J θ = ⌊J t⌋`, `t ∈ [0,1)` the representative of `θ ∈ 𝕋` (`AddCircle.equivIco 1 0`):
  the bin `I_ℓ = [(ℓ-1) r, ℓ r)`, `r = 1/J`, carries the (0-based) index `ℓ - 1` (L4925–L4929);
* `binCount J k₀ X ℓ = n_{ℓ+1} = #{i : t_i ∈ I_{ℓ+1}}`, `t_i` the `k₀`-th coordinate of `x_i`;
* `binMax J k₀ X = n_* = max_{1 ≤ ℓ ≤ J} n_ℓ` (L4929);
* `CountingEstimate P k₀ η C`: the conclusion `eq:rough-count` of `lm:count` (L4935–L4939) for
  the law `P`, with ordering coordinate `k₀`, every `r = 1/J` (`J ≥ 2` an integer) and every
  smooth `f` (`SmoothCore`) with `E_P[f²] = 1`:
  `E_P[f² (n_* - η⁻¹)_+] ≤ C r^{1-η} (N + √(N 𝓔_P(f)))`, `𝓔_P(f) = E_P ∑_i |∇_i f|²`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincare.Providers.PlanarMain

/-- 0-based bin index `⌊J t⌋` of `θ ∈ 𝕋`, `t ∈ [0,1)` its representative. -/
noncomputable def binIdx (J : ℕ) (θ : UnitAddCircle) : ℤ :=
  ⌊(J : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)⌋

/-- Occupation `n_{ℓ+1}` of the bin with 0-based index `ℓ`, in the ordering coordinate `k₀`. -/
noncomputable def binCount {d N : ℕ} (J : ℕ) (k₀ : Fin d) (X : Configuration d N) (ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin N => binIdx J (X i k₀) = (ℓ : ℤ)).card

/-- Maximal bin occupation `n_* = max_{1 ≤ ℓ ≤ J} n_ℓ`. -/
noncomputable def binMax {d N : ℕ} (J : ℕ) (k₀ : Fin d) (X : Configuration d N) : ℕ :=
  (Finset.range J).sup fun ℓ => binCount J k₀ X ℓ

/-- The counting estimate `eq:rough-count` (conclusion of `lm:count`, L4935–L4939) for a law
`P` on `N`-particle configurations, ordering coordinate `k₀`, exponent `η` and constant `C`. -/
def CountingEstimate {d N : ℕ} (P : Measure (Configuration d N)) (k₀ : Fin d) (η C : ℝ) :
    Prop :=
  ∀ J : ℕ, 2 ≤ J → ∀ f ∈ SmoothCore d N, ∫ X, f X ^ 2 ∂P = 1 →
    ∫ X, f X ^ 2 * max ((binMax J k₀ X : ℝ) - 1 / η) 0 ∂P ≤
      C * ((J : ℝ)⁻¹) ^ (1 - η) *
        ((N : ℝ) + Real.sqrt ((N : ℝ) * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P))

end RieszPoincare.Providers.PlanarMain
