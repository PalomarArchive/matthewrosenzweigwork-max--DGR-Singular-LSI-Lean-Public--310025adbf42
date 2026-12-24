module

public import RieszPoincare.Providers.SmoothCase.MPBgIbp.IBP

@[expose] public section

set_option autoImplicit false

/-!
# `#background-test-derivative-terms` (source L1205–L1216)

For a field with `|v| ≤ K χ` (here `K = A L ≤ C r²`), with `h_Q = f √w̃_Q`:
`D_v h_Q = √w̃_Q (D_v f + (f/2) D_v log w̃_Q)` (`commonDeriv_hQ`),
`∑_i |v(x_i)|² ≤ K² ∑_i χ_i ≤ K² C L_X m_r` (weighted shell sum, `σ = 0`) and
`|D_v log w̃_Q| ≤ K ∑_i |∇_i log w̃_Q| ≤ 3 K₁ K J³ L̃ 2^j` (`eq:weight`, `logwS_BB`).
Summing `w̃_Q = e^{-L̃} p_Q` over cubes (`e^{-L̃} L̃ ≤ 1`) and Cauchy–Schwarz
`E|f||∇f| ≤ (E f²)^{1/2} E(f)^{1/2}` give
`∑_Q E_P|h_Q D_v h_Q| ≤ K √(C m_r) √(E f²) √E(f) + (3/2) K₁ K J³ 2^j E f²`.
-/

open MeasureTheory Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.SmoothCase.MidTestCost
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d N : ℕ}

/-- Pointwise test-derivative cost of one cube. -/
theorem point_test {u : ℝ} (hu : 0 ≤ u) (hN : 1 ≤ N) {j : ℕ} {κ : Fin d → ℤ} {Csh K : ℝ}
    (hCsh : 0 ≤ Csh) (hK : 0 ≤ K)
    (hsh : ∀ (c : UnitAddTorus (Fin d)) (X : Configuration d N),
      ∑ l, chiP d j c (X l) ≤ Csh * Lx d u j X * mr N u j)
    {v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ x, ‖v x‖ ≤ K * chiP d j (cellCenter d j κ) x)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) (X : Configuration d N) :
    |hQ d u j κ f X * commonDeriv v (hQ d u j κ f) X| ≤
      pQ d u j X κ * (K * √(Csh * mr N u j) * (|f X| * ‖CoordinateGradient f X‖) +
        K * (3 / 2 * K1 d u) * (1 + (j : ℝ)) ^ 3 * 2 ^ j * f X ^ 2) := by
  obtain ⟨G', hBB, hD⟩ := commonDeriv_hQ hu hN j κ hf X
  obtain ⟨β, hβ0, hβ, hβs⟩ := hBB
  rw [hD v]
  set w := wS d u j X κ
  have hw : 0 < w := wS_pos u j X κ
  set Lt := LxS d u j X
  set Lv := Lx d u j X
  have hLv1 : 1 ≤ Lv := one_le_Lx u j X
  have hLvt : Lv ≤ Lt := Lx_le_LxS u j X
  have hm := mr_nonneg N u j
  have hp := pQ_nonneg u j X κ
  set e := Real.exp (-Lt)
  have he0 : 0 < e := Real.exp_pos _
  have hwe : w = e * pQ d u j X κ := rfl
  have heL : e * Lt ≤ 1 := mul_exp_neg_le_one (by linarith)
  set Y := commonField v X
  have hχ : ∀ x, ‖v x‖ ≤ K := fun x =>
    (hv x).trans (mul_le_of_le_one_right hK (chiP_le_one _ _ _))
  -- `‖Y‖ ≤ K √(Csh m_r) √L_X`
  have hY2 : ‖Y‖ ^ 2 ≤ K ^ 2 * (Csh * mr N u j) * Lv := by
    rw [norm_commonField_sq]
    calc ∑ l, ‖v (X l)‖ ^ 2 ≤ ∑ l, K ^ 2 * chiP d j (cellCenter d j κ) (X l) := by
          refine sum_le_sum fun l _ => ?_
          have h1 := hv (X l)
          have h0 := chiP_nonneg j (cellCenter d j κ) (X l)
          have h2 := chiP_le_one j (cellCenter d j κ) (X l)
          have h3 : ‖v (X l)‖ ^ 2 ≤ (K * chiP d j (cellCenter d j κ) (X l)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          have h4 : (K * chiP d j (cellCenter d j κ) (X l)) ^ 2 ≤
              K ^ 2 * chiP d j (cellCenter d j κ) (X l) := by
            have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg K) h0)
            nlinarith
          linarith
      _ = K ^ 2 * ∑ l, chiP d j (cellCenter d j κ) (X l) := by rw [mul_sum]
      _ ≤ K ^ 2 * (Csh * Lv * mr N u j) := by gcongr; exact hsh _ X
      _ = K ^ 2 * (Csh * mr N u j) * Lv := by ring
  have hY : ‖Y‖ ≤ K * √(Csh * mr N u j) * √Lv := by
    rw [← Real.sqrt_sq (norm_nonneg Y)]
    calc √(‖Y‖ ^ 2) ≤ √(K ^ 2 * (Csh * mr N u j) * Lv) := Real.sqrt_le_sqrt hY2
      _ = K * √(Csh * mr N u j) * √Lv := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hK]
  -- `|G'(Y)| ≤ 3 K₁ J³ L̃ 2^j K`
  have hG : |G' Y| ≤ (3 * K1 d u * (1 + (j : ℝ)) ^ 3 * Lt * 2 ^ j) * K := by
    calc |G' Y| ≤ ∑ l, β l * ‖TorusKernel.labelProj d N l Y‖ := hβ _
      _ = ∑ l, β l * ‖v (X l)‖ := by simp only [Y, MidTestCost.labelProj_commonField]
      _ ≤ ∑ l, β l * K := sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hχ _) (hβ0 l)
      _ = (∑ l, β l) * K := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hβs hK
  have hDf : |commonDeriv v f X| ≤ ‖CoordinateGradient f X‖ * ‖Y‖ := abs_commonDeriv_le v f X
  have e1 : hQ d u j κ f X * (√w * (commonDeriv v f X + f X / 2 * G' Y)) =
      w * (f X * commonDeriv v f X + f X ^ 2 / 2 * G' Y) := by
    unfold hQ
    have := Real.mul_self_sqrt hw.le
    calc f X * √w * (√w * (commonDeriv v f X + f X / 2 * G' Y))
        = (√w * √w) * (f X * commonDeriv v f X + f X ^ 2 / 2 * G' Y) := by ring
      _ = _ := by rw [this]
  rw [e1, abs_mul, abs_of_pos hw]
  have hsqL : √Lv ≤ Lt := by
    have : √Lv ≤ Lv := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hJ : 0 ≤ (1 + (j : ℝ)) ^ 3 := by positivity
  have hK1 := K1_nonneg d u
  have t1 : |f X * commonDeriv v f X| ≤ |f X| * ‖CoordinateGradient f X‖ *
      (K * √(Csh * mr N u j) * √Lv) := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hDf.trans
      (mul_le_mul_of_nonneg_left hY (norm_nonneg _))) (abs_nonneg _)
  have t2 : |f X ^ 2 / 2 * G' Y| ≤ f X ^ 2 / 2 *
      ((3 * K1 d u * (1 + (j : ℝ)) ^ 3 * Lt * 2 ^ j) * K) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hG (by positivity)
  have tsum := (abs_add_le (f X * commonDeriv v f X) (f X ^ 2 / 2 * G' Y)).trans (add_le_add t1 t2)
  have hA0 : 0 ≤ |f X| * ‖CoordinateGradient f X‖ * (K * √(Csh * mr N u j)) := by positivity
  have hB0 : 0 ≤ f X ^ 2 / 2 * (3 * K1 d u * (1 + (j : ℝ)) ^ 3 * 2 ^ j * K) := by positivity
  calc w * |f X * commonDeriv v f X + f X ^ 2 / 2 * G' Y|
      ≤ w * (|f X| * ‖CoordinateGradient f X‖ * (K * √(Csh * mr N u j) * √Lv) +
          f X ^ 2 / 2 * ((3 * K1 d u * (1 + (j : ℝ)) ^ 3 * Lt * 2 ^ j) * K)) :=
        mul_le_mul_of_nonneg_left tsum hw.le
    _ = pQ d u j X κ * ((|f X| * ‖CoordinateGradient f X‖ * (K * √(Csh * mr N u j))) * (e * √Lv) +
          (f X ^ 2 / 2 * (3 * K1 d u * (1 + (j : ℝ)) ^ 3 * 2 ^ j * K)) * (e * Lt)) := by
        rw [hwe]; ring
    _ ≤ pQ d u j X κ * ((|f X| * ‖CoordinateGradient f X‖ * (K * √(Csh * mr N u j))) * 1 +
          (f X ^ 2 / 2 * (3 * K1 d u * (1 + (j : ℝ)) ^ 3 * 2 ^ j * K)) * 1) := by
        gcongr
        · exact (mul_le_mul_of_nonneg_left hsqL he0.le).trans heL
    _ = _ := by ring

/-- Cauchy–Schwarz: `E|f||∇f| ≤ (E f²)^{1/2} E(f)^{1/2}`. -/
theorem integral_abs_mul_grad_le {P : Measure (Configuration d N)} [IsFiniteMeasure P]
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) :
    ∫ X, |f X| * ‖CoordinateGradient f X‖ ∂P ≤ √(∫ X, f X ^ 2 ∂P) * √(energy f P) := by
  have hf1 := contDiff_one_of_smoothCore hf
  obtain ⟨Cf, hCf⟩ := exists_abs_le_of_lift hf1.continuous
  obtain ⟨Cg, hCg⟩ := exists_norm_coordinateGradient_le hf1
  have hfm : Measurable f := measurable_of_lift hf1.continuous
  have hgm := (measurable_coordinateGradient hf1).norm
  have m1 : MemLp (fun X => |f X|) (ENNReal.ofReal 2) P :=
    MemLp.of_bound hfm.abs.aestronglyMeasurable Cf (ae_of_all _ fun X => by
      rw [Real.norm_eq_abs, abs_abs]; exact hCf X)
  have m2 : MemLp (fun X => ‖CoordinateGradient f X‖) (ENNReal.ofReal 2) P :=
    MemLp.of_bound hgm.aestronglyMeasurable Cg (ae_of_all _ fun X => by
      rw [Real.norm_eq_abs, abs_norm]; exact hCg X)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun X => abs_nonneg (f X)) (ae_of_all _ fun X => norm_nonneg _) m1 m2
  have e1 : (fun X => |f X| ^ (2 : ℝ)) = fun X => f X ^ 2 := funext fun X => by
    rw [Real.rpow_two, sq_abs]
  have e2 : (fun X => ‖CoordinateGradient f X‖ ^ (2 : ℝ)) =
      fun X => ‖CoordinateGradient f X‖ ^ 2 := funext fun X => by rw [Real.rpow_two]
  simp only [e1, e2] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact h

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp
