import RieszPoincare.Providers.WholeRmeso.CoreSteps
import RieszPoincare.Providers.BoundedProfile.Interfaces

set_option autoImplicit false

/-!
# Objects of the no-cutoff selection (`thm:boundedprofile#selection-without-cutoff`)

INTERNAL PROVIDER DEFINITIONS (no frozen counterpart), citing
`Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, L4032–L4085.
Level `j`, side `r = 2^{-j}` (`side j`), `m_r = N r^u` (`mr`), `J = 1 + j` (`JJ j`), the smooth
bump counts `n_Q` (`nQ`) and the smoothed occupation envelope `L̃` (`Lsm`) are those of
`WholeRmeso.Defs` (`sec:Rlocal`, L2948–L2957).

* `selTheta` — the fixed smooth `0 ≤ θ ≤ 1`, `θ = 0` on `(−∞, 1]`, `θ = 1` on `[2, ∞)` (L4035–L4036):
  `θ(t) = S(t − 1)`, `S` Mathlib's smooth transition.
* `tQ = n_Q / m_r`, `lamSel = λ = J³` (L4033–L4034).
* `boxCells j R` — **finite family (route deviation, recorded):** the source sums over all actual
  `r`-cells (L4036, "all nonzero terms are locally finite"). We use the level-`j` cells with index
  in `[−⌈|R|2^j⌉ − 1, ⌈|R|2^j⌉ + 1]^d`; every particle with coordinates in `[−R, R]` lies in one of
  them. Every integral carries `f`, and `f(X) ≠ 0` forces all coordinates into `[−R, R]` for a
  suitable `R` (compact support), so no `tsum` is needed. Because of the dummy state, no constant
  depends on `R`.
* `aBP = θ(t_Q)² e^{λ(t_Q − 3)}`, `DBP = 1 + ∑_Q a_Q`, `pBP = a_Q / D`, `wBP = e^{−L̃} p_Q`
  (L4037–L4040; the dummy state carries weight `1/D`).
* `hBP f = f √w_Q` — the weighted test (L4091–L4092, `F = f √w_Q` at L4109).
* `bpDriftBracket` — the drift-plus-second-order source of one cell, for `V = −b`:
  `D_W U + b₀ r^{2−ξ}(∫_v D_v² U − ∫_v D_v div D_v)` (`U` the Gibbs energy of `bpLaw`), the
  quantity bounded by `eq:Rdrift` + `eq:Rplain-divergence` in `sec:Rlocal` and, for the
  bounded-profile class, at L4101–L4119.
-/

open MeasureTheory Real
open scoped ContDiff

namespace RieszPoincare.Providers.BPInter

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.Providers.WholeRmeso RieszPoincare.EuclidIBP

variable {d : ℕ}

/-- The fixed smooth cut `θ(t) = S(t − 1)`: `0` on `(−∞, 1]`, `1` on `[2, ∞)`, values in `[0, 1]`. -/
noncomputable def selTheta (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

/-- `t_Q = n_Q / m_r`. -/
noncomputable def tQ (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) : ℝ :=
  nQ j κ X / mr N u j

/-- `λ = J³`. -/
noncomputable def lamSel (j : ℕ) : ℝ := JJ j ^ 3

/-- Index bound of the box family: `⌈|R| 2^j⌉ + 1`. -/
noncomputable def boxIdx (R : ℝ) (j : ℕ) : ℤ := ⌈|R| * (2 : ℝ) ^ j⌉ + 1

/-- The finite family of level-`j` cells meeting `[−R, R]^d` (indices in `[−boxIdx, boxIdx]^d`). -/
noncomputable def boxCells (d : ℕ) (R : ℝ) (j : ℕ) : Finset (Fin d → ℤ) :=
  Finset.Icc (fun _ => -boxIdx R j) (fun _ => boxIdx R j)

/-- `a_Q = θ(t_Q)² e^{λ(t_Q − 3)}`. -/
noncomputable def aBP (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) : ℝ :=
  selTheta (tQ u j κ X) ^ 2 * Real.exp (lamSel j * (tQ u j κ X - 3))

/-- `D = 1 + ∑_Q a_Q` (the `1` is the dummy state). -/
noncomputable def DBP (u R : ℝ) {N : ℕ} (j : ℕ) (X : ParticleConfig d N) : ℝ :=
  1 + ∑ κ ∈ boxCells d R j, aBP u j κ X

/-- `p_Q = a_Q / D`. -/
noncomputable def pBP (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) : ℝ :=
  aBP u j κ X / DBP u R j X

/-- `w_Q = e^{−L̃} p_Q`. -/
noncomputable def wBP (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) : ℝ :=
  Real.exp (-Lsm u j X) * pBP u R j κ X

/-- The weighted test `h_Q = f √w_Q`. -/
noncomputable def hBP (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (f : ParticleConfig d N → ℝ)
    (X : ParticleConfig d N) : ℝ :=
  f X * √(wBP u R j κ X)

/-- The drift-plus-second-order source of the cell with centre `c` and first-order field `W`,
for the bounded-profile law (`V = −b`, coupling `s · b_{d,s} · β`):
`D_W U + b₀ r^{2−ξ}(∫_v D_v² U − ∫_v D_v div D_v)`. -/
noncomputable def bpDriftBracket (d N : ℕ) (s bds β : ℝ) (b : OneParticle d → ℝ) (ξ b₀ : ℝ)
    (mexp j : ℕ) (c : OneParticle d) (W : OneParticle d → OneParticle d)
    (X : ParticleConfig d N) : ℝ :=
  dD (gibbsEnergy d N (fun x => -b x) s (s * bds * β)) (commonField W) X +
    b₀ * side j ^ (2 - ξ) *
      (famSum (lamJ mexp j) (fun k m b' =>
          dD (dD (gibbsEnergy d N (fun x => -b x) s (s * bds * β))
            (commonField (locField ξ j c k m b'))) (commonField (locField ξ j c k m b')) X) -
        famSum (lamJ mexp j) (fun k m b' =>
          dD (cdiv (commonField (N := N) (locField ξ j c k m b')))
            (commonField (locField ξ j c k m b')) X))

end RieszPoincare.Providers.BPInter
