module

public import RieszPoincare.Providers.SmoothCase.Middle.Select

@[expose] public section

set_option autoImplicit false

/-!
# `eq:middle` from the integrated occupation bound (source L1293–L1305)

`MiddleCoreStmt` is the bound on `∑_Q E_P[f² w_Q n_Q]` for the concrete selection weights of
`Select.lean` (`ψ_Q`, `n_Q`, `L_{X_N}`, `p_Q`, `w_Q` as in L929–L948), in the form obtained in the
source after "Integration" (L1251–L1292, nodes `eq:middle#integrated-occupation-bound`,
`eq:middle#test-derivative-costs`) and the elementary bounds of the final assembly (L1293–L1305:
Young absorption, `r J³ ≤ J⁶`, `N r^d = m_r r^{d-u} ≤ m_r r^δ`, `K_j^{-ξ} ≤ J^{-2}`,
`B K_j^{s+2} r^{u-s} ≤ C r^δ`):

  `∑_Q E_P[f² w_Q n_Q] ≤ C m_r [J^{-2} + r^δ + J⁶/m_r + r² E_P(f)]`.

It is NOT proved here; it is the residual analytic core of `eq:middle` (eq:V, eq:localized,
eq:plain-covariance, eq:cov, eq:close, eq:middlepoint, ...).  `middle_of_core` proves
`MiddleStmt` from it by `eq:select` (`select_integral`) and `m_r ≥ N^{1-ηu} ≥ 1`.
-/

open MeasureTheory Finset Real

namespace RieszPoincare.Providers.SmoothCase.Middle

open RieszPoincare.Providers.SmoothCase

/-- **Residual core of `eq:middle`** (`eq:middle#integrated-occupation-bound` combined with
`eq:middle#test-derivative-costs` and the final elementary bounds, L1251–L1305), for the
concrete weights `w_Q, n_Q` of `Select.lean`, `u = (d+s)/2`, `δ = (d-u)/2`, `J = 1 + j`,
`m_r = N r^u`.  Conditional interface; not proved in this file. -/
def MiddleCoreStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
    (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
    ∀ η : ℝ, 0 < η → η < 1 / ((d + s) / 2) →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
        ∀ (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ),
          SmoothRef d s L κ α b b₁ b₂ b₃ c₀ →
        ∀ f ∈ SmoothCore d N, ∫ X, f X ^ 2 ∂(smoothLaw d s a N β b) = 1 →
        ∀ j : ℕ, j ≤ hLevel s N → (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹ → ((2 : ℝ) ^ j)⁻¹ ≤ r₀ →
          ∑ κ' ∈ cellBox d j, ∫ X, f X ^ 2 * (wQ d ((d + s) / 2) j X κ' * nQ d j κ' X)
              ∂(smoothLaw d s a N β b) ≤
            C * mr N ((d + s) / 2) j *
              (((1 + (j : ℝ)) ^ 2)⁻¹ + (((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) - (d + s) / 2) / 2) +
                (1 + (j : ℝ)) ^ 6 / mr N ((d + s) / 2) j +
                (((2 : ℝ) ^ j)⁻¹) ^ 2 * energy f (smoothLaw d s a N β b))

/-- `m_r ≥ N^{1-ηu} ≥ 1` for `N^{-η} ≤ r`, `0 < ηu < 1`. -/
theorem one_le_mr {N : ℕ} (hN : 1 ≤ N) {u η : ℝ} (hu : 0 < u) (hηu : η * u ≤ 1) {j : ℕ}
    (hr : (N : ℝ) ^ (-η) ≤ ((2 : ℝ) ^ j)⁻¹) : 1 ≤ mr N u j := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN1
  have h1 : ((N : ℝ) ^ (-η)) ^ u ≤ (((2 : ℝ) ^ j)⁻¹) ^ u :=
    Real.rpow_le_rpow (by positivity) hr hu.le
  rw [← Real.rpow_mul hN0.le] at h1
  unfold mr
  calc (1 : ℝ) ≤ (N : ℝ) ^ (1 + -η * u) := Real.one_le_rpow hN1 (by linarith)
    _ = N * (N : ℝ) ^ (-η * u) := by rw [Real.rpow_add hN0, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hN0.le

/-- **`eq:middle`** (L918–L924) from its residual analytic core: `MiddleCoreStmt → MiddleStmt`.
Route: `eq:select` (`select_integral`, with `K ≥ 1`, any `M`), `E_P[f²] = 1`, `m_r ≥ 1`. -/
theorem middle_of_core (hcore : MiddleCoreStmt) : MiddleStmt := by
  intro d hd s a B L κ α hs hsd ha hL η hη hηu
  obtain ⟨r₀, hr₀, C, hC, hc⟩ := hcore d hd s a B L κ α hs hsd ha hL η hη hηu
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set u : ℝ := (d + s) / 2 with hudef
  have hs0 : 0 < s := by linarith
  have hu : 0 < u := by rw [hudef]; linarith
  have hηu' : η * u ≤ 1 := by
    have h1 : η < 1 / u := hηu
    have := (lt_div_iff₀ hu).1 h1
    linarith
  refine ⟨1, 0, fun K hK M _ => ⟨r₀, hr₀, selConst d K M u * (1 + C), ?_, ?_⟩⟩
  · have : 0 ≤ selConst d K M u := by
      unfold selConst; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith [Real.exp_pos (popConst d K M u)]
    positivity
  intro N hN β hβ hβB b b₁ b₂ b₃ c₀ href f hf hnorm j hj hrN hrr₀
  have := smoothLaw_isProbability hd hs hsd ha hβ (b := b) (N := N) href.1
  set P := smoothLaw d s a N β b
  have hm : 1 ≤ mr N u j := one_le_mr (by omega) hu hηu' hrN
  have hm0 : 0 < mr N u j := lt_of_lt_of_le one_pos hm
  have hsel := select_integral (μ := P) hf hK (M := M) hu.le hm
  have hcore' := hc N hN β hβ hβB b b₁ b₂ b₃ c₀ href f hf hnorm j hj hrN hrr₀
  set Csel := selConst d K M u
  have hCsel : 0 ≤ Csel := by
    unfold Csel selConst; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith [Real.exp_pos (popConst d K M u)]
  set Bj := ((1 + (j : ℝ)) ^ 2)⁻¹
  set Rδ := (((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) - (d + s) / 2) / 2)
  set T6 := (1 + (j : ℝ)) ^ 6 / mr N u j
  set E := energy f P
  have hBj : 0 ≤ Bj := by positivity
  have hRδ : 0 ≤ Rδ := by positivity
  have hT6 : 0 ≤ T6 := div_nonneg (by positivity) hm0.le
  have hE : 0 ≤ E := integral_nonneg fun X => by positivity
  have hr2 : 0 ≤ (((2 : ℝ) ^ j)⁻¹) ^ 2 := by positivity
  set Sw := ∑ κ' ∈ cellBox d j, ∫ X, f X ^ 2 * (wQ d u j X κ' * nQ d j κ' X) ∂P
  have hstep : (mr N u j)⁻¹ * Sw ≤ C * (Bj + Rδ + T6 + (((2 : ℝ) ^ j)⁻¹) ^ 2 * E) := by
    rw [inv_mul_le_iff₀ hm0]
    calc Sw ≤ C * mr N u j * (Bj + Rδ + T6 + (((2 : ℝ) ^ j)⁻¹) ^ 2 * E) := hcore'
      _ = _ := by ring
  rw [hnorm, mul_one] at hsel
  have hX : (N : ℝ) * (((2 : ℝ) ^ j)⁻¹) ^ ((d + s) / 2) = mr N u j := rfl
  rw [hX]
  calc ∫ X in firstViol d K M N ((d + s) / 2) j, f X ^ 2 ∂P
      ≤ Csel * Bj + Csel * (mr N u j)⁻¹ * Sw := hsel
    _ = Csel * Bj + Csel * ((mr N u j)⁻¹ * Sw) := by ring
    _ ≤ Csel * Bj + Csel * (C * (Bj + Rδ + T6 + (((2 : ℝ) ^ j)⁻¹) ^ 2 * E)) := by gcongr
    _ ≤ Csel * (1 + C) * (Bj + Rδ + T6 + (((2 : ℝ) ^ j)⁻¹) ^ 2 * E) := by
        have h0 : 0 ≤ Rδ + T6 + (((2 : ℝ) ^ j)⁻¹) ^ 2 * E := by positivity
        nlinarith [mul_nonneg hCsel h0]

end RieszPoincare.Providers.SmoothCase.Middle
