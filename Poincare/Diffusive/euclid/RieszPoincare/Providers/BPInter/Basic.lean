import RieszPoincare.Providers.BPInter.Defs
import RieszPoincare.Providers.WholeRmeso.CoreAssembly

set_option autoImplicit false

/-!
# Basic properties of the no-cutoff selection weights

Nonnegativity, `∑ p_Q ≤ 1`, continuity, and smoothness of `h_Q = f √w_Q`: since `θ ≥ 0`,
`√w_Q = e^{−L̃/2} θ(t_Q) e^{λ(t_Q−3)/2} D^{−1/2}` is smooth with no division by a selection weight
(source L4062–L4064).
-/

open MeasureTheory Real
open scoped ContDiff

namespace RieszPoincare.Providers.BPInter

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.Providers.WholeRmeso RieszPoincare.EuclidIBP

variable {d : ℕ}

lemma selTheta_nonneg (t : ℝ) : 0 ≤ selTheta t := Real.smoothTransition.nonneg _

lemma selTheta_le_one (t : ℝ) : selTheta t ≤ 1 := Real.smoothTransition.le_one _

lemma selTheta_eq_zero {t : ℝ} (ht : t ≤ 1) : selTheta t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma selTheta_eq_one {t : ℝ} (ht : 2 ≤ t) : selTheta t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma contDiff_selTheta {n : ℕ∞} : ContDiff ℝ n selTheta :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma aBP_nonneg (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    0 ≤ aBP u j κ X :=
  mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

lemma one_le_DBP (u R : ℝ) {N : ℕ} (j : ℕ) (X : ParticleConfig d N) : 1 ≤ DBP u R j X := by
  unfold DBP
  linarith [Finset.sum_nonneg fun κ (_ : κ ∈ boxCells d R j) => aBP_nonneg u j κ X]

lemma DBP_pos (u R : ℝ) {N : ℕ} (j : ℕ) (X : ParticleConfig d N) : 0 < DBP u R j X :=
  lt_of_lt_of_le one_pos (one_le_DBP u R j X)

lemma pBP_nonneg (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    0 ≤ pBP u R j κ X :=
  div_nonneg (aBP_nonneg u j κ X) (DBP_pos u R j X).le

lemma wBP_nonneg (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    0 ≤ wBP u R j κ X :=
  mul_nonneg (Real.exp_pos _).le (pBP_nonneg u R j κ X)

lemma sum_pBP_le_one (u R : ℝ) {N : ℕ} (j : ℕ) (X : ParticleConfig d N) :
    ∑ κ ∈ boxCells d R j, pBP u R j κ X ≤ 1 := by
  unfold pBP
  rw [← Finset.sum_div, div_le_one (DBP_pos u R j X)]
  unfold DBP; linarith

lemma pBP_le_one (u R : ℝ) {N : ℕ} (j : ℕ) {κ : Fin d → ℤ} (hκ : κ ∈ boxCells d R j)
    (X : ParticleConfig d N) : pBP u R j κ X ≤ 1 :=
  (Finset.single_le_sum (f := fun κ' => pBP u R j κ' X)
    (fun κ' _ => pBP_nonneg u R j κ' X) hκ).trans (sum_pBP_le_one u R j X)

lemma wBP_le_one (u R : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) {κ : Fin d → ℤ}
    (hκ : κ ∈ boxCells d R j) (X : ParticleConfig d N) : wBP u R j κ X ≤ 1 := by
  have hL : 0 ≤ Lsm u j X := le_trans (by linarith [one_le_Locc u j X]) (Locc_le_Lsm u hN j X)
  have he : Real.exp (-Lsm u j X) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  unfold wBP
  calc Real.exp (-Lsm u j X) * pBP u R j κ X ≤ 1 * 1 :=
        mul_le_mul he (pBP_le_one u R j hκ X) (pBP_nonneg u R j κ X) zero_le_one
    _ = 1 := one_mul 1

/-! ### Smoothness -/

lemma contDiff_tQ (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) {n : ℕ∞} :
    ContDiff ℝ n fun X : ParticleConfig d N => tQ u j κ X := by
  unfold tQ; exact (contDiff_nQ j κ).div_const _

lemma contDiff_aBP (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) {n : ℕ∞} :
    ContDiff ℝ n fun X : ParticleConfig d N => aBP u j κ X := by
  unfold aBP
  exact ((contDiff_selTheta.comp (contDiff_tQ u j κ)).pow 2).mul
    (Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_tQ u j κ).sub contDiff_const)))

lemma contDiff_DBP (u R : ℝ) {N : ℕ} (j : ℕ) {n : ℕ∞} :
    ContDiff ℝ n fun X : ParticleConfig d N => DBP u R j X := by
  unfold DBP
  exact contDiff_const.add (ContDiff.sum fun κ _ => contDiff_aBP u j κ)

/-- The explicit square root `e^{−L̃/2} θ(t_Q) e^{λ(t_Q−3)/2} D^{−1/2}` of `w_Q`. -/
noncomputable def sqrtWBP (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) : ℝ :=
  Real.exp (-Lsm u j X / 2) * selTheta (tQ u j κ X) *
    Real.exp (lamSel j * (tQ u j κ X - 3) / 2) * (√(DBP u R j X))⁻¹

lemma sqrtWBP_nonneg (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    0 ≤ sqrtWBP u R j κ X := by
  unfold sqrtWBP
  have := selTheta_nonneg (tQ u j κ X)
  have := Real.exp_pos (-Lsm u j X / 2)
  have := Real.exp_pos (lamSel j * (tQ u j κ X - 3) / 2)
  have := Real.sqrt_nonneg (DBP u R j X)
  positivity

lemma exp_half_sq (x : ℝ) : Real.exp (x / 2) ^ 2 = Real.exp x := by
  rw [sq, ← Real.exp_add]; congr 1; ring

lemma sqrtWBP_sq (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    sqrtWBP u R j κ X ^ 2 = wBP u R j κ X := by
  unfold sqrtWBP wBP pBP aBP
  have hD := DBP_pos u R j X
  rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hD.le, exp_half_sq, exp_half_sq,
    div_eq_mul_inv]
  ring

lemma sqrt_wBP (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    √(wBP u R j κ X) = sqrtWBP u R j κ X := by
  rw [← sqrtWBP_sq, Real.sqrt_sq (sqrtWBP_nonneg u R j κ X)]

lemma contDiff_sqrtWBP (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) {n : ℕ∞} :
    ContDiff ℝ n fun X : ParticleConfig d N => sqrtWBP u R j κ X := by
  unfold sqrtWBP
  refine (((Real.contDiff_exp.comp ((contDiff_Lsm u j).neg.div_const _)).mul
    (contDiff_selTheta.comp (contDiff_tQ u j κ))).mul
    (Real.contDiff_exp.comp ((contDiff_const.mul
      ((contDiff_tQ u j κ).sub contDiff_const)).div_const _))).mul ?_
  exact ((contDiff_DBP u R j).sqrt fun X => (DBP_pos u R j X).ne').inv
    fun X => (Real.sqrt_pos.2 (DBP_pos u R j X)).ne'

lemma hBP_eq (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (f : ParticleConfig d N → ℝ) :
    hBP u R j κ f = fun X => f X * sqrtWBP u R j κ X := by
  funext X; unfold hBP; rw [sqrt_wBP]

lemma contDiff_hBP (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) {f : ParticleConfig d N → ℝ}
    {n : ℕ∞} (hf : ContDiff ℝ n f) : ContDiff ℝ n (hBP u R j κ f) := by
  rw [hBP_eq]; exact hf.mul (contDiff_sqrtWBP u R j κ)

lemma hasCompactSupport_hBP (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ)
    {f : ParticleConfig d N → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (hBP u R j κ f) := by
  unfold hBP; exact hf.mul_right

lemma hBP_sq (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (f : ParticleConfig d N → ℝ)
    (X : ParticleConfig d N) : hBP u R j κ f X ^ 2 = f X ^ 2 * wBP u R j κ X := by
  unfold hBP; rw [mul_pow, Real.sq_sqrt (wBP_nonneg u R j κ X)]

lemma continuous_wBP (u R : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) :
    Continuous fun X : ParticleConfig d N => wBP u R j κ X := by
  have : (fun X : ParticleConfig d N => wBP u R j κ X) =
      fun X => sqrtWBP u R j κ X ^ 2 := funext fun X => (sqrtWBP_sq u R j κ X).symm
  rw [this]; exact ((contDiff_sqrtWBP u R j κ (n := 0)).continuous).pow 2

end RieszPoincare.Providers.BPInter
