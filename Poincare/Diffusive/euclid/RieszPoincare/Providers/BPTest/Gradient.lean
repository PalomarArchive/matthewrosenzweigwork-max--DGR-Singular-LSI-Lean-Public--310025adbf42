import RieszPoincare.Providers.BPTest.Theta

set_option autoImplicit false

/-!
# The gradient of `√w_Q` without division by a weight (source L4053–L4083)

Original file (no copied code).  Write `√w_Q = θ(t_Q) e^{g_Q}` with
`g_Q = ½(λ(t_Q − 3) − L̃ − log D)` (`sqrtWBP_eq`; `D ≥ 1`, so no division by `θ` or `p_Q`).  Then
`D√w_Q = θ(t_Q) e^{g_Q} Dg_Q + e^{g_Q} θ'(t_Q) Dt_Q`, with
* `|Dt_Q(Y)| ≤ c_ψ L♯ 2^j M`   (`gradBd_DnQ'` divided by `m_r`),
* `|DL̃(Y)| ≤ c_φ L♯ 2^j M`     (`exists_hasFDerivAt_Lsm`),
* `|D log D(Y)| ≤ (λ + 2C_d) c_ψ L♯ 2^j M`, from `Da_Q = (2θθ' e^{λ(t−3)} + λ a_Q) Dt_Q`,
  `θ|θ'| e^{λ(t−3)} ≤ d_Q`, `∑ a_Q ≤ D`, `D ≥ 1` and `∑ d_Q ≤ C_d` (the source's identity
  `∇ log D = ∑_Q (λp_Q + 2√p_Q d_Q)∇t_Q`, L4054–L4056),
* `e^{g_Q} |θ'(t_Q)| ≤ e^{−L̃/2} d_Q`.
Result (`exists_sqrtW_bound`): for `|Y_i| ≤ M`,
`|D√w_Q(Y)| ≤ (√w_Q + e^{−L̃/2} d_Q) · C_S J³ L♯ 2^j M`,
the per-cell form of L4065–L4083 (route deviation, constants only: we keep the pointwise
split `√w_Q + e^{−L̃/2} d_Q` instead of squaring with `(a+b+c)² ≤ 3(a²+b²+c²)`; the sum over `Q`
is taken in `BPTest.Main` with `∑_Q (d_Q + d_Q²) ≤ C_d` in place of `∑_Q d_Q² ≤ C`).
-/

open MeasureTheory Real Filter
open scoped ContDiff Topology

namespace RieszPoincare.Providers.BPTest

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.Providers.WholeRmeso RieszPoincare.EuclidIBP
open RieszPoincare.Providers.BPInter
open RieszPoincare.Providers.WholeRmesoTest (GradBd GradBd.smul GradBd.add GradBd.sub GradBd.sum
  GradBd.mono DnQ hasFDerivAt_nQ gradBd_DnQ' exists_hasFDerivAt_Lsm exists_bound_fderiv_cubeBump
  exists_bound_fderiv_ballBump sqrt_exp_eq)

variable {d N : ℕ}

/-- `g_Q = ½(λ(t_Q − 3) − L̃ − log D)`. -/
noncomputable def gBP (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) : ℝ :=
  2⁻¹ * (lamSel j * (tQ u j κ X - 3) - Lsm u j X - Real.log (DBP u R j X))

lemma exp_gBP (u R : ℝ) (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    Real.exp (gBP u R j κ X) = Real.exp (-Lsm u j X / 2) *
      Real.exp (lamSel j * (tQ u j κ X - 3) / 2) *
        Real.exp (-(Real.log (DBP u R j X) * 2⁻¹)) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; unfold gBP; ring

/-- `√w_Q = θ(t_Q) e^{g_Q}`. -/
lemma sqrtWBP_eq (u R : ℝ) (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    sqrtWBP u R j κ X = selTheta (tQ u j κ X) * Real.exp (gBP u R j κ X) := by
  have hs : (√(DBP u R j X))⁻¹ = Real.exp (-(Real.log (DBP u R j X) * 2⁻¹)) := by
    rw [Real.exp_neg, ← sqrt_exp_eq, Real.exp_log (DBP_pos u R j X)]
  unfold sqrtWBP
  rw [hs, exp_gBP]
  ring

lemma exp_gBP_le (u R : ℝ) (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    Real.exp (gBP u R j κ X) * |deriv selTheta (tQ u j κ X)| ≤
      Real.exp (-Lsm u j X / 2) * dQ u j κ X := by
  have hlog : 0 ≤ Real.log (DBP u R j X) := Real.log_nonneg (one_le_DBP u R j X)
  have h1 : Real.exp (-(Real.log (DBP u R j X) * 2⁻¹)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith)
  rw [exp_gBP]
  unfold dQ
  have h0 : 0 ≤ Real.exp (-Lsm u j X / 2) *
      (|deriv selTheta (tQ u j κ X)| * Real.exp (lamSel j * (tQ u j κ X - 3) / 2)) := by
    positivity
  calc Real.exp (-Lsm u j X / 2) * Real.exp (lamSel j * (tQ u j κ X - 3) / 2) *
        Real.exp (-(Real.log (DBP u R j X) * 2⁻¹)) * |deriv selTheta (tQ u j κ X)|
      = Real.exp (-Lsm u j X / 2) *
          (|deriv selTheta (tQ u j κ X)| * Real.exp (lamSel j * (tQ u j κ X - 3) / 2)) *
          Real.exp (-(Real.log (DBP u R j X) * 2⁻¹)) := by ring
    _ ≤ Real.exp (-Lsm u j X / 2) *
          (|deriv selTheta (tQ u j κ X)| * Real.exp (lamSel j * (tQ u j κ X - 3) / 2)) * 1 :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = _ := mul_one _

/-- The derivative of `s ↦ θ(s)² e^{λ(s−3)}`. -/
lemma hasDerivAt_aProfile (j : ℕ) (s : ℝ) :
    HasDerivAt (fun y => selTheta y ^ 2 * Real.exp (lamSel j * (y - 3)))
      (2 * selTheta s * deriv selTheta s * Real.exp (lamSel j * (s - 3)) +
        lamSel j * (selTheta s ^ 2 * Real.exp (lamSel j * (s - 3)))) s := by
  have h1 := (hasDerivAt_selTheta s).fun_pow 2
  have h2 := (((hasDerivAt_id' s).sub_const 3).const_mul (lamSel j)).exp
  refine (h1.fun_mul h2).congr_deriv ?_
  norm_num
  ring

lemma abs_aProfile_deriv_le (u : ℝ) (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    |2 * selTheta (tQ u j κ X) * deriv selTheta (tQ u j κ X) *
        Real.exp (lamSel j * (tQ u j κ X - 3)) +
      lamSel j * (selTheta (tQ u j κ X) ^ 2 * Real.exp (lamSel j * (tQ u j κ X - 3)))| ≤
      2 * dQ u j κ X + lamSel j * aBP u j κ X := by
  have hθ0 := selTheta_nonneg (tQ u j κ X)
  have hl := lamSel_nonneg j
  have he := (Real.exp_pos (lamSel j * (tQ u j κ X - 3))).le
  have hd := theta_mul_le_dQ u j κ X
  refine (abs_add_le _ _).trans ?_
  have e1 : |2 * selTheta (tQ u j κ X) * deriv selTheta (tQ u j κ X) *
      Real.exp (lamSel j * (tQ u j κ X - 3))| = 2 * (selTheta (tQ u j κ X) *
        |deriv selTheta (tQ u j κ X)| * Real.exp (lamSel j * (tQ u j κ X - 3))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg he]; norm_num; ring
  have e2 : |lamSel j * (selTheta (tQ u j κ X) ^ 2 * Real.exp (lamSel j * (tQ u j κ X - 3)))| =
      lamSel j * aBP u j κ X := by
    unfold aBP; rw [abs_of_nonneg (by positivity)]
  rw [e1, e2]
  linarith

/-- **Gradient of `√w_Q`** (no division by a selection weight). -/
theorem exists_sqrtW_bound (d : ℕ) {u : ℝ} (hu : 0 ≤ u) {Cθ : ℝ} (hθ0 : 0 ≤ Cθ)
    (hθ : ∀ t, |deriv selTheta t| ≤ Cθ) :
    ∃ CS : ℝ, 0 ≤ CS ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ (R : ℝ) (j : ℕ) (κ : Fin d → ℤ)
      (X : ParticleConfig d N), ∃ D, HasFDerivAt (fun X => sqrtWBP u R j κ X) D X ∧
        GradBd D ((sqrtWBP u R j κ X + Real.exp (-Lsm u j X / 2) * dQ u j κ X) *
          (CS * JJ j ^ 3 * Locc u j X * (2 : ℝ) ^ j)) := by
  obtain ⟨Bψ, hBψ0, hBψ⟩ := exists_bound_fderiv_cubeBump d
  obtain ⟨Bφ, hBφ0, hBφ⟩ := exists_bound_fderiv_ballBump d
  set Cd := (Cθ + Cθ ^ 2) * (((2 * d + 5 : ℕ) : ℝ) ^ d * Real.exp (u ^ 2 / 2)) with hCd
  have hCd0 : 0 ≤ Cd := by positivity
  set cψ := Bψ * ((2 : ℝ) ^ (d + 5)) ^ u with hcψ
  set cφ := 2 * Bφ * ((2 : ℝ) ^ 3) ^ u with hcφ
  have hcψ0 : 0 ≤ cψ := mul_nonneg hBψ0 (Real.rpow_nonneg (by positivity) _)
  have hcφ0 : 0 ≤ cφ := by
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ 3) ^ u := Real.rpow_nonneg (by positivity) _
    positivity
  set CS := cφ / 2 + (1 + Cd) * cψ with hCS
  have hCS0 : 0 ≤ CS := by positivity
  refine ⟨CS, hCS0, ?_⟩
  intro N hN R j κ X
  have hmr := mr_pos (by omega : 0 < N) u j
  have hL1 := one_le_Locc u j X
  set Gt := cψ * Locc u j X * (2 : ℝ) ^ j with hGt
  have hGt0 : 0 ≤ Gt := by have : 0 ≤ Locc u j X := by linarith
                           positivity
  set lam := lamSel j with hlam
  have hl1 : 1 ≤ lam := one_le_lamSel j
  -- `t_Q'`
  have hDt : ∀ κ' : Fin d → ℤ, HasFDerivAt (fun X => tQ u j κ' X)
      ((mr N u j)⁻¹ • DnQ j κ' X) X := fun κ' => by
    have := (hasFDerivAt_nQ j κ' X).mul_const (mr N u j)⁻¹
    simpa only [tQ, div_eq_mul_inv] using this
  have hGtb : ∀ κ' : Fin d → ℤ, GradBd ((mr N u j)⁻¹ • DnQ j κ' X) Gt := fun κ' => by
    refine ((gradBd_DnQ' hu hBψ0 hBψ j κ' X).smul (mr N u j)⁻¹).mono (le_of_eq ?_)
    rw [abs_of_pos (inv_pos.2 hmr), hGt, hcψ]
    field_simp
  -- `a_Q'` and `D`
  set A' : (Fin d → ℤ) → ℝ := fun κ' =>
    2 * selTheta (tQ u j κ' X) * deriv selTheta (tQ u j κ' X) *
        Real.exp (lamSel j * (tQ u j κ' X - 3)) +
      lamSel j * (selTheta (tQ u j κ' X) ^ 2 * Real.exp (lamSel j * (tQ u j κ' X - 3)))
    with hA'
  have hDa : ∀ κ' : Fin d → ℤ, HasFDerivAt (fun X => aBP u j κ' X)
      (A' κ' • ((mr N u j)⁻¹ • DnQ j κ' X)) X := fun κ' =>
    (hasDerivAt_aProfile j (tQ u j κ' X)).comp_hasFDerivAt X (hDt κ')
  set DD := ∑ κ' ∈ boxCells d R j, A' κ' • ((mr N u j)⁻¹ • DnQ j κ' X) with hDDdef
  have hDD : HasFDerivAt (fun X => DBP u R j X) DD X := by
    have := (HasFDerivAt.fun_sum (u := boxCells d R j) fun κ' _ => hDa κ').const_add 1
    exact this
  have hDDb : GradBd DD (∑ κ' ∈ boxCells d R j, |A' κ'| * Gt) :=
    GradBd.sum _ fun κ' _ => (hGtb κ').smul (A' κ')
  set Dv := DBP u R j X with hDv
  have hD1 : 1 ≤ Dv := one_le_DBP u R j X
  have hD0 : 0 < Dv := by linarith
  have hlogD := hDD.log hD0.ne'
  have hS1 : ∑ κ' ∈ boxCells d R j, dQ u j κ' X ≤ Cd := by
    refine le_trans (Finset.sum_le_sum fun κ' _ => ?_) (sum_dQ_le hθ0 hθ hu hN R j X)
    have := sq_nonneg (dQ u j κ' X); linarith
  have hS2 : ∑ κ' ∈ boxCells d R j, aBP u j κ' X ≤ Dv := by rw [hDv]; unfold DBP; linarith
  have hS20 : 0 ≤ ∑ κ' ∈ boxCells d R j, aBP u j κ' X :=
    Finset.sum_nonneg fun κ' _ => aBP_nonneg u j κ' X
  have hS10 : 0 ≤ ∑ κ' ∈ boxCells d R j, dQ u j κ' X :=
    Finset.sum_nonneg fun κ' _ => dQ_nonneg u j κ' X
  have hlogb : GradBd (Dv⁻¹ • DD) ((2 * Cd + lam) * Gt) := by
    refine (hDDb.smul Dv⁻¹).mono ?_
    rw [abs_of_pos (inv_pos.2 hD0), ← Finset.sum_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hGt0
    have hA : ∑ κ' ∈ boxCells d R j, |A' κ'| ≤
        2 * ∑ κ' ∈ boxCells d R j, dQ u j κ' X + lam * ∑ κ' ∈ boxCells d R j, aBP u j κ' X := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun κ' _ => abs_aProfile_deriv_le u j κ' X
    have hinv1 : Dv⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD1
    have hinv0 : 0 ≤ Dv⁻¹ := (inv_pos.2 hD0).le
    have k1 : Dv⁻¹ * ∑ κ' ∈ boxCells d R j, aBP u j κ' X ≤ 1 := by
      rw [inv_mul_le_iff₀ hD0, mul_one]; exact hS2
    have k2 : Dv⁻¹ * ∑ κ' ∈ boxCells d R j, dQ u j κ' X ≤ Cd :=
      (mul_le_of_le_one_left hS10 hinv1).trans hS1
    calc Dv⁻¹ * ∑ κ' ∈ boxCells d R j, |A' κ'|
        ≤ Dv⁻¹ * (2 * ∑ κ' ∈ boxCells d R j, dQ u j κ' X +
            lam * ∑ κ' ∈ boxCells d R j, aBP u j κ' X) := mul_le_mul_of_nonneg_left hA hinv0
      _ = 2 * (Dv⁻¹ * ∑ κ' ∈ boxCells d R j, dQ u j κ' X) +
            lam * (Dv⁻¹ * ∑ κ' ∈ boxCells d R j, aBP u j κ' X) := by ring
      _ ≤ 2 * Cd + lam * 1 := by gcongr
      _ = 2 * Cd + lam := by ring
  -- `L̃`
  obtain ⟨DL, hDL, hDLb⟩ := exists_hasFDerivAt_Lsm hu hBφ0 hBφ hN j X
  -- `g_Q`
  have hg : HasFDerivAt (fun X => gBP u R j κ X)
      ((2 : ℝ)⁻¹ • ((lam • ((mr N u j)⁻¹ • DnQ j κ X) - DL) - Dv⁻¹ • DD)) X := by
    have := ((((hDt κ).sub_const 3).const_mul lam).fun_sub hDL).fun_sub hlogD |>.const_mul
      (2 : ℝ)⁻¹
    exact this
  set Bg := |(2 : ℝ)⁻¹| * ((|lam| * Gt + cφ * Locc u j X * (2 : ℝ) ^ j) + (2 * Cd + lam) * Gt)
    with hBg
  have hgb : GradBd ((2 : ℝ)⁻¹ • ((lam • ((mr N u j)⁻¹ • DnQ j κ X) - DL) - Dv⁻¹ • DD)) Bg :=
    ((((hGtb κ).smul lam).sub hDLb).sub hlogb).smul _
  -- `√w_Q`
  have hs := ((hasDerivAt_selTheta (tQ u j κ X)).comp_hasFDerivAt X (hDt κ)).fun_mul hg.exp
  have e : (fun X : ParticleConfig d N => sqrtWBP u R j κ X) =
      fun X => (selTheta ∘ fun X => tQ u j κ X) X * Real.exp (gBP u R j κ X) :=
    funext fun X => sqrtWBP_eq u R j κ X
  refine ⟨_, e ▸ hs, ?_⟩
  have hb := (hgb.smul (Real.exp (gBP u R j κ X))).smul (selTheta (tQ u j κ X)) |>.add
    (((hGtb κ).smul (deriv selTheta (tQ u j κ X))).smul (Real.exp (gBP u R j κ X)))
  refine hb.mono ?_
  -- the final comparison
  set K := CS * JJ j ^ 3 * Locc u j X * (2 : ℝ) ^ j with hK
  have hJ : JJ j ^ 3 = lam := rfl
  have hLp : 0 ≤ Locc u j X * (2 : ℝ) ^ j := by
    have : 0 ≤ Locc u j X := by linarith
    positivity
  have hBgK : Bg ≤ K := by
    have eB : Bg = (lam + Cd) * Gt + cφ / 2 * (Locc u j X * (2 : ℝ) ^ j) := by
      rw [hBg, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), abs_of_pos (by linarith : (0 : ℝ) < lam)]
      ring
    have eK : K - Bg = (lam - 1) * (cφ / 2 + Cd * cψ) * (Locc u j X * (2 : ℝ) ^ j) := by
      rw [eB, hK, hJ, hGt, hCS]; ring
    have : 0 ≤ (lam - 1) * (cφ / 2 + Cd * cψ) * (Locc u j X * (2 : ℝ) ^ j) := by
      have : 0 ≤ lam - 1 := by linarith
      positivity
    linarith
  have hGtK : Gt ≤ K := by
    have eK : K - Gt = (CS * lam - cψ) * (Locc u j X * (2 : ℝ) ^ j) := by
      rw [hK, hJ, hGt]; ring
    have h1 : cψ ≤ CS * lam := by
      have : CS ≤ CS * lam := le_mul_of_one_le_right hCS0 hl1
      have : cψ ≤ CS := by
        rw [hCS]; have : 0 ≤ Cd * cψ := mul_nonneg hCd0 hcψ0
        nlinarith
      linarith
    have : 0 ≤ (CS * lam - cψ) * (Locc u j X * (2 : ℝ) ^ j) :=
      mul_nonneg (by linarith) hLp
    linarith
  have hθ0' := selTheta_nonneg (tQ u j κ X)
  have heg := Real.exp_pos (gBP u R j κ X)
  have hsw : selTheta (tQ u j κ X) * Real.exp (gBP u R j κ X) = sqrtWBP u R j κ X :=
    (sqrtWBP_eq u R j κ X).symm
  have hsw0 := sqrtWBP_nonneg u R j κ X
  have hdq := exp_gBP_le u R j κ X
  have hBg0 : 0 ≤ Bg := by
    rw [hBg]; have : 0 ≤ |lam| := abs_nonneg _; positivity
  rw [abs_of_nonneg hθ0', abs_of_pos heg]
  calc selTheta (tQ u j κ X) * (Real.exp (gBP u R j κ X) * Bg) +
        Real.exp (gBP u R j κ X) * (|deriv selTheta (tQ u j κ X)| * Gt)
      = sqrtWBP u R j κ X * Bg +
          (Real.exp (gBP u R j κ X) * |deriv selTheta (tQ u j κ X)|) * Gt := by
        rw [← hsw]; ring
    _ ≤ sqrtWBP u R j κ X * K + (Real.exp (-Lsm u j X / 2) * dQ u j κ X) * K :=
        add_le_add (mul_le_mul_of_nonneg_left hBgK hsw0)
          (mul_le_mul hdq hGtK hGt0 (mul_nonneg (Real.exp_pos _).le (dQ_nonneg u j κ X)))
    _ = _ := by ring

end RieszPoincare.Providers.BPTest
