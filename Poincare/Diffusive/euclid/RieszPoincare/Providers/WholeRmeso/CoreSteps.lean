import RieszPoincare.Providers.WholeRmeso.Steps
import RieszPoincare.Providers.WholeTail.Kraichnan.ParamGibbs
import RieszPoincare.Providers.WholeTail.Kraichnan.EnvelopeFields
import RieszPoincare.Providers.EuclidIBP.Corollaries

set_option autoImplicit false

/-!
# Step decomposition of `eq:eu-summed-selection` (source §4.4, L3001–L3193)

Concrete objects (source L3001–L3022), for a cell of side `r = 2^{-j}` with centre `c`:
* `RX = r + |x − c|`, `profH = (1 + |x−c|²/r²)^{-d/4}` (`h`), `chiP = h²` (`χ`);
* `Kj = J^m`, `lamJ = K_j/r`;
* `locField ξ j c k m b` — the plain transverse local family
  `v(x) = |k|^{-(d+ξ)/2} h(x) trig_b(k·x) P_k e_m`, `|k| ≥ K_j/r`.  **Route deviations:** phase
  `k·x` instead of `2πk·x` (the threshold `K_j/r` then corresponds to the source's
  `K_j/(2πr)`; all bounds change by constants), and the Parseval frame `P_k e_m`, `m < d`, of
  `k^⊥` instead of an orthonormal basis (every family sum is quadratic in `v` and depends on the
  basis only through `∑_m P_k e_m ⊗ P_k e_m = P_k`).  For `d = n+1` this is definitionally the
  `WholeTail.Kraichnan.envField n ξ h` of `prop:whole-tail`.
* `famSum λ F = ∫_{|k| ≥ λ} ∑_m ∑_b F(k,m,b) dk` — the source's `∫_v` for the full frequency
  integral (L3015–L3016);
* `hQ = f √w_Q` (L3129);
* `FieldProps C j c W` — the bounds `|W| ≤ C R_x χ`, `|∇W| ≤ C χ` of the first-order field
  (L3005–L3007), `W` smooth.

Steps (one `Prop` per remaining substantive source step):
* `FieldStep` — **`sec:Rlocal#newtonian-field`** (field part, L3001–L3010): a smooth field `W` with
  `div W = ψ_Q` and the decay bounds.
* `FrequencyLimitStep` — **`sec:Rlocal#frequency-collision-limit`** (L3135–L3139): the
  second-order inequality `eq:general-second` for the full local family with family sums inside
  the expectation, all integrands `P`-integrable.
* `DriftStep` — **`eq:Rdrift`** with **`eq:Rplain-divergence`** (L3061–L3122, L3031–L3035, L3140–
  L3144), pointwise off collisions: `D_W U + b₀ r^{2−ξ}(∫_v D_v² U − ∫_v D_v div D_v) ≤
  C(1+|c|)L² m_r r^δ + C B L² m_r K_j^{s+2} r^{u−s} + C K_j^{−ξ} m_r L`.  (Sub-nodes:
  `eq:Rshear`, `eq:Rlocalpair`, `sec:Rlocal#shell-sums`, `sec:Rlocal#pair-drift`.)
* `TestCostStep` — the derivative costs of `h_Q = f√w_Q` (L3153–L3183, part of
  `sec:Rlocal#cell-weighted-ibp`):
  `∑_Q (2|E[h_Q D_W h_Q]| + b₀ r^{2−ξ} E ∫_v |D_v h_Q|²) ≤ C(r√(m_r E[f²]ℰ) + J³E[f²]) +
  C(m_r r² ℰ + J⁶ E[f²])`.

`CoreAssembly.lean` proves `SummedSelectionStep` from these four and `eq:first`
(`EuclidIBP.gibbs_eq_first_general_field`), which is `sec:Rlocal#cell-weighted-ibp` summed with the
selection weights.
-/

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.WholeRmeso

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP

variable {d : ℕ}

/-! ### Profile and local family -/

/-- `R_x = r + |x − c|`. -/
noncomputable def RX (j : ℕ) (c x : OneParticle d) : ℝ := side j + ‖x - c‖

/-- `h(x) = (1 + |x − c|²/r²)^{-d/4}`. -/
noncomputable def profH (j : ℕ) (c x : OneParticle d) : ℝ :=
  (1 + ‖x - c‖ ^ 2 / side j ^ 2) ^ (-(d : ℝ) / 4)

/-- `χ = h²`. -/
noncomputable def chiP (j : ℕ) (c x : OneParticle d) : ℝ := profH j c x ^ 2

/-- `K_j = J^m`. -/
noncomputable def Kj (mexp j : ℕ) : ℝ := JJ j ^ mexp

/-- The lower frequency radius `K_j / r`. -/
noncomputable def lamJ (mexp j : ℕ) : ℝ := Kj mexp j / side j

/-- Transverse vector `P_k e_m = e_m − (k·e_m/|k|²) k`. -/
noncomputable def transvD (k : OneParticle d) (m : Fin d) : OneParticle d :=
  EuclideanSpace.single m 1 - (⟪k, EuclideanSpace.single m 1⟫ / ‖k‖ ^ 2) • k

/-- The local plain transverse field `v(x) = |k|^{-(d+ξ)/2} h(x) trig_b(k·x) P_k e_m`. -/
noncomputable def locField (ξ : ℝ) (j : ℕ) (c k : OneParticle d) (m : Fin d) (b : Bool)
    (x : OneParticle d) : OneParticle d :=
  (‖k‖ ^ (-((d : ℝ) + ξ) / 2) * profH j c x * Kraichnan.trig b ⟪k, x⟫) • transvD k m

/-- The full family sum `∫_v F = ∫_{|k| ≥ λ} ∑_m ∑_b F(k, m, b) dk`. -/
noncomputable def famSum (lam : ℝ) (F : OneParticle d → Fin d → Bool → ℝ) : ℝ :=
  ∫ k, (Set.Ici lam).indicator (fun _ => (1 : ℝ)) ‖k‖ * ∑ m, ∑ b, F k m b

/-- The weighted test `h_Q = f √w_Q`. -/
noncomputable def hQ (u a T : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (f : ParticleConfig d N → ℝ)
    (X : ParticleConfig d N) : ℝ :=
  f X * √(wQ u a T j κ X)

/-- Properties of the first-order field of a cell with centre `c` (L3005–L3007). -/
def FieldProps (C : ℝ) (j : ℕ) (c : OneParticle d) (W : OneParticle d → OneParticle d) : Prop :=
  ContDiff ℝ ∞ W ∧ (∀ x, ‖W x‖ ≤ C * RX j c x * chiP j c x) ∧
    (∀ x, ‖fderiv ℝ W x‖ ≤ C * chiP j c x)

/-! ### Steps -/

/-- **`sec:Rlocal#newtonian-field`** (field part, L3001–L3010): for every cell `Q = (j, κ)` there
is a smooth field `W` with `div W = ψ_Q`, `|W| ≤ C R_x χ`, `|∇W| ≤ C χ`, `C` depending only on
`d` (and the bump). -/
def FieldStep : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (κ : Fin d → ℤ),
    ∃ W : OneParticle d → OneParticle d, FieldProps C j (cellCenter j κ) W ∧
      ∀ x, ∑ k, (fderiv ℝ W x (EuclideanSpace.single k 1)) k = psiQ j κ x

/-- **`sec:Rlocal#frequency-collision-limit`** (L3135–L3139): `eq:general-second` for the full
local family `{v}` (all `|k| ≥ λ`), family sums inside the expectation:
`E_P[H²(∫_v D_v div D_v − ∫_v D_v² U)] ≤ E_P[∫_v (D_v H)²]`, both integrands `P`-integrable
(for `s + 2 − d < ξ < 2`, i.e. `t = 2 + s − ξ < d`). -/
def FrequencyLimitStep : Prop :=
  ∀ (d N : ℕ) (s b β : ℝ), 2 ≤ d → 1 ≤ N → (d : ℝ) - 2 < s → s < d → 0 < b → 0 ≤ β →
  ∀ V : OneParticle d → ℝ, ContDiff ℝ ∞ V →
  ∀ ξ : ℝ, s + 2 - d < ξ → ξ < 2 → ∀ lam : ℝ, 0 < lam → ∀ (j : ℕ) (c : OneParticle d),
  ∀ H : ParticleConfig d N → ℝ, ContDiff ℝ 1 H → HasCompactSupport H →
    Integrable (fun X => H X ^ 2 *
      (famSum lam (fun k m b' => dD (cdiv (commonField (N := N) (locField ξ j c k m b')))
          (commonField (locField ξ j c k m b')) X) -
        famSum lam (fun k m b' => dD (dD (gibbsEnergy d N V s (s * b * β))
          (commonField (locField ξ j c k m b'))) (commonField (locField ξ j c k m b')) X)))
      (wholeLaw d N s b β V) ∧
    Integrable (fun X => famSum lam (fun k m b' =>
      dD H (commonField (locField ξ j c k m b')) X ^ 2)) (wholeLaw d N s b β V) ∧
    ∫ X, H X ^ 2 *
      (famSum lam (fun k m b' => dD (cdiv (commonField (N := N) (locField ξ j c k m b')))
          (commonField (locField ξ j c k m b')) X) -
        famSum lam (fun k m b' => dD (dD (gibbsEnergy d N V s (s * b * β))
          (commonField (locField ξ j c k m b'))) (commonField (locField ξ j c k m b')) X))
      ∂wholeLaw d N s b β V ≤
    ∫ X, famSum lam (fun k m b' => dD H (commonField (locField ξ j c k m b')) X ^ 2)
      ∂wholeLaw d N s b β V

/-- **`eq:Rdrift`** together with **`eq:Rplain-divergence`** (L3061–L3122, L3031–L3035,
L3140–L3144): there are `ξ` (`t = 2+s−ξ ∈ (s,d)`), `m` with `mξ > 2`, `δ > 0`, and for every
field constant `C_W` some `b₀ > 0`, `r₀ > 0`, `C` such that for every first-order field `W` with
the bounds of `FieldProps C_W` and every configuration off collisions (or `β = 0`),
`D_W U + b₀ r^{2−ξ}(∫_v D_v² U − ∫_v D_v div D_v)
   ≤ C(1+|c|) L² m_r r^δ + C B L² m_r K_j^{s+2} r^{u−s} + C K_j^{−ξ} m_r L`,
`L = L♯` the occupation envelope, at all levels `N^{-η} ≤ r ≤ r₀`. -/
def DriftStep : Prop :=
  ∀ (d : ℕ) (s b B Lam : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d → 0 < b → 0 < Lam →
  ∀ η : ℝ, 0 < η → η < 1 / wholeU d s →
  ∃ ξ : ℝ, ∃ mexp : ℕ, ∃ δ : ℝ, s + 2 - d < ξ ∧ ξ < 2 ∧ 2 < (mexp : ℝ) * ξ ∧ 0 < δ ∧
  ∀ CW : ℝ, 0 ≤ CW → ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ V : OneParticle d → ℝ, RlocalWell d Lam V →
  ∀ j : ℕ, (N : ℝ) ^ (-η) ≤ side j → side j ≤ r₀ →
  ∀ (c : OneParticle d) (W : OneParticle d → OneParticle d), FieldProps CW j c W →
  ∀ X : ParticleConfig d N, (β = 0 ∨ X ∉ CollisionSet d N) →
    dD (gibbsEnergy d N V s (s * b * β)) (commonField W) X +
        b₀ * side j ^ (2 - ξ) *
          (famSum (lamJ mexp j) (fun k m b' =>
              dD (dD (gibbsEnergy d N V s (s * b * β)) (commonField (locField ξ j c k m b')))
                (commonField (locField ξ j c k m b')) X) -
            famSum (lamJ mexp j) (fun k m b' =>
              dD (cdiv (commonField (N := N) (locField ξ j c k m b')))
                (commonField (locField ξ j c k m b')) X)) ≤
      C * ((1 + ‖c‖) * Locc (wholeU d s) j X ^ 2 * mr N (wholeU d s) j * side j ^ δ +
        B * Locc (wholeU d s) j X ^ 2 * mr N (wholeU d s) j * Kj mexp j ^ (s + 2) *
          side j ^ (wholeU d s - s) +
        Kj mexp j ^ (-ξ) * mr N (wholeU d s) j * Locc (wholeU d s) j X)

/-- **Test-derivative costs** (L3153–L3183): for fields with the bounds of `FieldProps C_W` at
every candidate cell, and `b₀ > 0`,
`∑_{Q ∈ 𝒬_{r,T}} (2|E[h_Q D_W h_Q]| + b₀ r^{2−ξ} E ∫_v (D_v h_Q)²)
   ≤ C(r √(m_r E[f²] ℰ(f)) + J³ E[f²]) + C(m_r r² ℰ(f) + J⁶ E[f²])`. -/
def TestCostStep : Prop :=
  ∀ (d : ℕ) (s b B Lam : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d → 0 < b → 0 < Lam →
  ∀ (a T η : ℝ), 0 < a → 0 < η → η < 1 / wholeU d s →
  ∀ (ξ : ℝ) (mexp : ℕ), 0 < ξ → ξ < 2 → ∀ CW : ℝ, 0 ≤ CW → ∀ b₀ : ℝ, 0 < b₀ →
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B → ∀ V : OneParticle d → ℝ, RlocalWell d Lam V →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∀ j : ℕ, (N : ℝ) ^ (-η) ≤ side j → side j ≤ 1 →
  ∀ W : (Fin d → ℤ) → OneParticle d → OneParticle d,
    (∀ κ, FieldProps CW j (cellCenter j κ) (W κ)) →
    ∑ κ ∈ cands d (wholeU d s) a T j,
        (2 * |∫ X, hQ (wholeU d s) a T j κ f X *
            dD (hQ (wholeU d s) a T j κ f) (commonField (W κ)) X ∂wholeLaw d N s b β V| +
          b₀ * side j ^ (2 - ξ) * ∫ X, famSum (lamJ mexp j) (fun k m b' =>
            dD (hQ (wholeU d s) a T j κ f)
              (commonField (locField ξ j (cellCenter j κ) k m b')) X ^ 2)
            ∂wholeLaw d N s b β V) ≤
      C * (side j * √(mr N (wholeU d s) j * (∫ X, f X ^ 2 ∂wholeLaw d N s b β V) *
            PhysicalEnergy (wholeLaw d N s b β V) f) +
          JJ j ^ 3 * ∫ X, f X ^ 2 ∂wholeLaw d N s b β V) +
        C * (mr N (wholeU d s) j * side j ^ 2 * PhysicalEnergy (wholeLaw d N s b β V) f +
          JJ j ^ 6 * ∫ X, f X ^ 2 ∂wholeLaw d N s b β V)

end RieszPoincare.Providers.WholeRmeso
