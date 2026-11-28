import RieszPoincare.Providers.WholeMain.Interfaces
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval

set_option autoImplicit false

/-!
# Concrete objects of `eq:Rmeso` (§4.4 `sec:Rlocal`, intermediate scales, L2946–L2999)

INTERNAL PROVIDER DEFINITIONS (no frozen counterpart), citing
`Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, §4.4 `sec:Rlocal`.
Throughout `r = 2^{-j}` (`side j`), `u = (d+s)/2`, `J = 1+j` (`JJ j`), `m_r = N r^u` (`mr`).

* `cubeBump`, `psiQ`, `nQ` — "`ψ_Q` the translate and dilate of one fixed smooth nonnegative
  compactly supported function majorizing the unit-cube indicator", `n_Q = ∑ᵢ ψ_Q(xᵢ)`
  (L2948–L2950).  The fixed function is radial about `(1/2,…,1/2)` (`Φ(|y − (1/2,…)|²)`, `Φ` a smooth transition),
  equal to `1` on the closed ball of radius `d+1` (which contains `[0,1]^d`), supported in the
  ball of radius `d+2`; `ψ_Q(x) = ψ(2^j x − κ)` for the dyadic cell `Q = (j, κ)` of `EuclidBulk`.
  Radiality makes the field `W` with `div W = ψ_Q` explicit (`sec:Rlocal#newtonian-field`).
* `cellCenter` — the centre `2^{-j}(κ + 1/2)` of the cell `(j, κ)`.
* `occ`, `Locc`, `Lsm` — **route deviation (occupation envelope, L2950–L2957).**  The source's
  `L = max(1, sup_{r ≤ ℓ(Q) ≤ 1} n_Q/(N ℓ(Q)^u))` runs over cubes of all of space.  We use the
  particle-centred version `L♯ = max(1, max_{i ≤ j, l} occ_{i,l})`, `occ_{i,l} = ∑_m φ(2^i(x_m −
  x_l)) / (N 2^{-iu})` (`φ` a fixed bump, `= 1` on `B̄(0,1/2)`, supported in `B(0,1)`): every
  ball population is controlled by finitely many of these (any nonempty ball of radius `v`
  lies in a ball of radius `2v` about one of its particles), and the family is finite, so its
  log-sum-exp smoothing `L̃ = τ log(e^{1/τ} + ∑_{i,l} e^{occ_{i,l}/τ})`, `τ = 1/log(1+(j+1)N)`,
  is `C^∞` with `L♯ ≤ L̃ ≤ L♯ + 1`.  The selection weight uses `L̃` (so `h_Q = f √w_Q` is smooth,
  replacing the source's "Lipschitz occupation maxima require only their first weak
  derivatives", L3139).
* `winRad`, `cands` — the deterministic candidate collection `𝒬_{r,T}` (L2930–L2932, L2962–
  L2963): cells whose centres lie in the ball of radius `T + √d + (u/a) log(1/r)` enlarged by one
  unit.
* `selTemp`, `pQ`, `wQ` — `p_Q = exp(J³ n_Q/m_r)/∑_{Q'} exp(J³ n_{Q'}/m_r)`, `w_Q = e^{-L̃} p_Q`
  (L2963–L2967).
-/

open MeasureTheory Real

namespace RieszPoincare.Providers.WholeRmeso

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail

variable {d : ℕ}

/-! ### Scales -/

/-- The side `r = 2^{-j}` of level `j`. -/
noncomputable def side (j : ℕ) : ℝ := ((2 : ℝ) ^ j)⁻¹

/-- `m_r = N r^u`. -/
noncomputable def mr (N : ℕ) (u : ℝ) (j : ℕ) : ℝ := (N : ℝ) * side j ^ u

/-- `J = 1 + j`. -/
noncomputable def JJ (j : ℕ) : ℝ := 1 + (j : ℝ)

/-! ### Cube bumps and occupation numbers -/

/-- The centre `(1/2, …, 1/2)` of the unit cube. -/
noncomputable def halfPt (d : ℕ) : OneParticle d := WithLp.toLp 2 fun _ => (1 / 2 : ℝ)

/-- The radial profile `Φ(t) = S(((d+2)² − t)/((d+2)² − (d+1)²))`, `S` the smooth transition:
`Φ = 1` for `t ≤ (d+1)²`, `Φ = 0` for `t ≥ (d+2)²`, values in `[0,1]`. -/
noncomputable def bumpProfile (d : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((((d : ℝ) + 2) ^ 2 - t) / (((d : ℝ) + 2) ^ 2 - ((d : ℝ) + 1) ^ 2))

/-- The fixed smooth radial bump `ψ(y) = Φ(|y − (1/2,…,1/2)|²)` majorizing the unit-cube
indicator (`= 1` on `B̄((1/2,…,1/2), d+1) ⊇ [0,1]^d`, support in the ball of radius `d+2`). -/
noncomputable def cubeBump (d : ℕ) (y : OneParticle d) : ℝ := bumpProfile d (‖y - halfPt d‖ ^ 2)

/-- The rescaled point `2^j x − κ`. -/
noncomputable def cellCoord (j : ℕ) (κ : Fin d → ℤ) (x : OneParticle d) : OneParticle d :=
  WithLp.toLp 2 fun k => (2 : ℝ) ^ j * x k - κ k

/-- `ψ_Q(x) = ψ(2^j x − κ)` for the dyadic cell `Q = (j, κ)`. -/
noncomputable def psiQ (j : ℕ) (κ : Fin d → ℤ) (x : OneParticle d) : ℝ :=
  cubeBump d (cellCoord j κ x)

/-- `n_Q = ∑ᵢ ψ_Q(xᵢ)`. -/
noncomputable def nQ {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) : ℝ :=
  ∑ i, psiQ j κ (ParticlePosition X i)

/-- The centre `2^{-j}(κ + 1/2)` of the dyadic cell `(j, κ)`. -/
noncomputable def cellCenter (j : ℕ) (κ : Fin d → ℤ) : OneParticle d :=
  WithLp.toLp 2 fun k => side j * ((κ k : ℝ) + 1 / 2)

/-! ### Occupation envelope -/

/-- The fixed ball bump `φ`: `= 1` on `B̄(0, 1/2)`, support `B(0, 1)`. -/
noncomputable def ballBumpData (d : ℕ) : ContDiffBump (0 : OneParticle d) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- `φ`. -/
noncomputable def ballBump (d : ℕ) (y : OneParticle d) : ℝ := ballBumpData d y

/-- `occ_{i,l} = ∑_m φ(2^i (x_m − x_l)) / (N 2^{-iu})`: normalized weighted population of the
ball of radius `2^{-i}` about the particle `l`. -/
noncomputable def occ (u : ℝ) {N : ℕ} (i : ℕ) (l : Fin N) (X : ParticleConfig d N) : ℝ :=
  (∑ m, ballBump d ((2 : ℝ) ^ i • (ParticlePosition X m - ParticlePosition X l))) / mr N u i

/-- `L♯ = max(1, max_{i ≤ j, l} occ_{i,l})`. -/
noncomputable def Locc (u : ℝ) {N : ℕ} (j : ℕ) (X : ParticleConfig d N) : ℝ :=
  max 1 (⨆ p : Fin (j + 1) × Fin N, occ u p.1 p.2 X)

/-- Temperature `τ = 1/log(1 + (j+1)N)` of the smoothed maximum. -/
noncomputable def lseTemp (N j : ℕ) : ℝ := (Real.log (1 + ((j : ℝ) + 1) * N))⁻¹

/-- `L̃ = τ log(e^{1/τ} + ∑_{i ≤ j, l} e^{occ_{i,l}/τ})`. -/
noncomputable def Lsm (u : ℝ) {N : ℕ} (j : ℕ) (X : ParticleConfig d N) : ℝ :=
  lseTemp N j * Real.log (Real.exp (1 / lseTemp N j) +
    ∑ p : Fin (j + 1) × Fin N, Real.exp (occ u p.1 p.2 X / lseTemp N j))

/-! ### Candidate cells and selection weights -/

/-- Radius of the deterministic centre window, enlarged by one unit:
`T + √d + (u/a) log(1/r) + 1`. -/
noncomputable def winRad (d : ℕ) (u a T : ℝ) (j : ℕ) : ℝ :=
  T + Real.sqrt d + u / a * (j * Real.log 2) + 1

/-- Integer bound for the indices of the window cells. -/
noncomputable def winIdx (d : ℕ) (u a T : ℝ) (j : ℕ) : ℤ :=
  ⌈|winRad d u a T j| * (2 : ℝ) ^ j⌉ + 1

/-- `𝒬_{r,T}`: the level-`j` cells with centre in the window. -/
noncomputable def cands (d : ℕ) (u a T : ℝ) (j : ℕ) : Finset (Fin d → ℤ) := by
  classical
  exact (Finset.Icc (fun _ => -winIdx d u a T j) (fun _ => winIdx d u a T j)).filter
    fun κ => ‖cellCenter (d := d) j κ‖ ≤ winRad d u a T j

/-- The selection temperature `J³/m_r`. -/
noncomputable def selTemp (N : ℕ) (u : ℝ) (j : ℕ) : ℝ := JJ j ^ 3 / mr N u j

/-- `p_Q = exp(J³ n_Q/m_r) / ∑_{Q' ∈ 𝒬_{r,T}} exp(J³ n_{Q'}/m_r)`. -/
noncomputable def pQ (u a T : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) : ℝ :=
  Real.exp (selTemp N u j * nQ j κ X) /
    ∑ κ' ∈ cands d u a T j, Real.exp (selTemp N u j * nQ j κ' X)

/-- `w_Q = e^{-L̃} p_Q`. -/
noncomputable def wQ (u a T : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) : ℝ :=
  Real.exp (-Lsm u j X) * pQ u a T j κ X

end RieszPoincare.Providers.WholeRmeso
