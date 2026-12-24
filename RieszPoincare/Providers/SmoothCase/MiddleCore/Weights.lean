module

public import RieszPoincare.Providers.SmoothCase.MiddleCore.Defs

@[expose] public section

set_option autoImplicit false

/-!
# The smoothed selection weights (route deviation for L978–L979)

`L_{X_N} ≤ L̃ ≤ L_{X_N} + 1`, `w_Q ≤ e w̃_Q`, `∑_Q w̃_Q ≤ 1`, and `C^∞` regularity of `L̃`, `p_Q`,
`w̃_Q` and `h_Q = f √w̃_Q` on the configuration lift.
-/

open MeasureTheory Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle

variable {d : ℕ}

lemma one_lt_card_levelCells_add_one (j : ℕ) : (1 : ℝ) < ((levelCells d j).card : ℝ) + 1 := by
  have : (0 : ℝ) < (levelCells d j).card := by
    exact_mod_cast (levelCells_nonempty (d := d) j).card_pos
  linarith

lemma lseTemp_pos (j : ℕ) : 0 < lseTemp d j :=
  inv_pos.2 (Real.log_pos (one_lt_card_levelCells_add_one j))

lemma lseTemp_mul_log (j : ℕ) :
    lseTemp d j * Real.log (((levelCells d j).card : ℝ) + 1) = 1 := by
  unfold lseTemp
  exact inv_mul_cancel₀ (Real.log_pos (one_lt_card_levelCells_add_one j)).ne'

/-- The sum inside the smoothed maximum. -/
lemma lse_sum_pos (u : ℝ) {N : ℕ} (j : ℕ) (X : Configuration d N) :
    0 < Real.exp (1 / lseTemp d j) +
      ∑ p ∈ levelCells d j, Real.exp (nQ d p.1 p.2 X / mr N u p.1 / lseTemp d j) := by
  have := Finset.sum_nonneg (s := levelCells d j)
    (fun p _ => (Real.exp_pos (nQ d p.1 p.2 X / mr N u p.1 / lseTemp d j)).le)
  linarith [Real.exp_pos (1 / lseTemp d j)]

theorem Lx_le_LxS (u : ℝ) {N : ℕ} (j : ℕ) (X : Configuration d N) :
    Lx d u j X ≤ LxS d u j X := by
  have hT := lseTemp_pos (d := d) j
  set T := lseTemp d j
  set S := Real.exp (1 / T) + ∑ p ∈ levelCells d j, Real.exp (nQ d p.1 p.2 X / mr N u p.1 / T)
  have hS := lse_sum_pos (d := d) u j X
  have hsum0 : 0 ≤ ∑ p ∈ levelCells d j, Real.exp (nQ d p.1 p.2 X / mr N u p.1 / T) :=
    Finset.sum_nonneg fun p _ => (Real.exp_pos _).le
  have key : Real.exp (Lx d u j X / T) ≤ S := by
    unfold Lx
    rcases max_cases 1 ((levelCells d j).sup' (levelCells_nonempty j)
        fun p => nQ d p.1 p.2 X / mr N u p.1) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; linarith
    · rw [h]
      obtain ⟨p, hp, hpM⟩ := Finset.exists_mem_eq_sup' (levelCells_nonempty (d := d) j)
        (fun p => nQ d p.1 p.2 X / mr N u p.1)
      rw [hpM]
      have := Finset.single_le_sum (f := fun p => Real.exp (nQ d p.1 p.2 X / mr N u p.1 / T))
        (fun p _ => (Real.exp_pos _).le) hp
      linarith [Real.exp_pos (1 / T)]
  have hlog := Real.log_le_log (Real.exp_pos _) key
  rw [Real.log_exp] at hlog
  unfold LxS
  rw [div_le_iff₀ hT] at hlog
  linarith

lemma le_Lx_of_mem (u : ℝ) {N : ℕ} (j : ℕ) (X : Configuration d N) {p : Σ _ : ℕ, Fin d → ℤ}
    (hp : p ∈ levelCells d j) : nQ d p.1 p.2 X / mr N u p.1 ≤ Lx d u j X := by
  unfold Lx
  refine le_trans ?_ (le_max_right _ _)
  exact Finset.le_sup' (fun p : Σ _ : ℕ, Fin d → ℤ => nQ d p.1 p.2 X / mr N u p.1) hp

theorem LxS_le_Lx_add_one (u : ℝ) {N : ℕ} (j : ℕ) (X : Configuration d N) :
    LxS d u j X ≤ Lx d u j X + 1 := by
  have hT := lseTemp_pos (d := d) j
  have hL1 : 1 ≤ Lx d u j X := one_le_Lx u j X
  have hterm := fun p (hp : p ∈ levelCells d j) => le_Lx_of_mem u j X hp
  have hpos := lse_sum_pos (d := d) u j X
  have hTl := lseTemp_mul_log (d := d) j
  unfold LxS
  generalize Lx d u j X = L at hL1 hterm ⊢
  generalize lseTemp d j = T at hT hpos hTl ⊢
  have hS : Real.exp (1 / T) + ∑ p ∈ levelCells d j, Real.exp (nQ d p.1 p.2 X / mr N u p.1 / T)
      ≤ (((levelCells d j).card : ℝ) + 1) * Real.exp (L / T) := by
    have h1 : Real.exp (1 / T) ≤ Real.exp (L / T) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right hL1 hT.le)
    have h2 : ∑ p ∈ levelCells d j, Real.exp (nQ d p.1 p.2 X / mr N u p.1 / T) ≤
        ∑ _p ∈ levelCells d j, Real.exp (L / T) :=
      Finset.sum_le_sum fun p hp =>
        Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hterm p hp) hT.le)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have e : (((levelCells d j).card : ℝ) + 1) * Real.exp (L / T) =
        ((levelCells d j).card : ℝ) * Real.exp (L / T) + Real.exp (L / T) := by ring
    rw [e]; linarith
  have hc : (0 : ℝ) < ((levelCells d j).card : ℝ) + 1 :=
    lt_trans one_pos (one_lt_card_levelCells_add_one j)
  have hlog := Real.log_le_log hpos hS
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  calc T * Real.log (Real.exp (1 / T) +
        ∑ p ∈ levelCells d j, Real.exp (nQ d p.1 p.2 X / mr N u p.1 / T))
      ≤ T * (Real.log (((levelCells d j).card : ℝ) + 1) + L / T) :=
        mul_le_mul_of_nonneg_left hlog hT.le
    _ = T * Real.log (((levelCells d j).card : ℝ) + 1) + L := by
        rw [mul_add, mul_div_cancel₀ _ hT.ne']
    _ = L + 1 := by rw [hTl]; ring

lemma one_le_LxS (u : ℝ) {N : ℕ} (j : ℕ) (X : Configuration d N) : 1 ≤ LxS d u j X :=
  (one_le_Lx u j X).trans (Lx_le_LxS u j X)

lemma sum_pQ (u : ℝ) {N : ℕ} (j : ℕ) (X : Configuration d N) :
    ∑ κ ∈ cellBox d j, pQ d u j X κ = 1 := by
  unfold pQ
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨_, one_mem_cellBox j⟩).ne'

lemma pQ_pos (u : ℝ) {N : ℕ} (j : ℕ) (X : Configuration d N) (κ : Fin d → ℤ) :
    0 < pQ d u j X κ := by
  unfold pQ
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨_, one_mem_cellBox j⟩)

lemma wS_pos (u : ℝ) {N : ℕ} (j : ℕ) (X : Configuration d N) (κ : Fin d → ℤ) :
    0 < wS d u j X κ :=
  mul_pos (Real.exp_pos _) (pQ_pos u j X κ)

lemma sum_wS_le_one (u : ℝ) {N : ℕ} (j : ℕ) (X : Configuration d N) :
    ∑ κ ∈ cellBox d j, wS d u j X κ ≤ 1 := by
  unfold wS
  rw [← Finset.mul_sum, sum_pQ, mul_one, Real.exp_le_one_iff]
  linarith [one_le_LxS u j X]

lemma wS_le_one (u : ℝ) {N : ℕ} (j : ℕ) (X : Configuration d N) {κ : Fin d → ℤ}
    (hκ : κ ∈ cellBox d j) : wS d u j X κ ≤ 1 :=
  (Finset.single_le_sum (fun κ _ => (wS_pos u j X κ).le) hκ).trans (sum_wS_le_one u j X)

/-- `w_Q ≤ e w̃_Q`. -/
theorem wQ_le_wS (u : ℝ) {N : ℕ} (j : ℕ) (X : Configuration d N) (κ : Fin d → ℤ) :
    wQ d u j X κ ≤ Real.exp 1 * wS d u j X κ := by
  unfold wQ wS
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (pQ_nonneg u j X κ)
  linarith [LxS_le_Lx_add_one u j X]

lemma hQ_sq (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (f : Configuration d N → ℝ)
    (X : Configuration d N) : hQ d u j κ f X ^ 2 = f X ^ 2 * wS d u j X κ := by
  unfold hQ
  rw [mul_pow, Real.sq_sqrt (wS_pos u j X κ).le]

/-! ### Regularity -/

lemma continuous_LxS (u : ℝ) {N : ℕ} (j : ℕ) :
    Continuous (fun X : Configuration d N => LxS d u j X) := by
  unfold LxS
  refine continuous_const.mul (Continuous.log ?_ fun X => (lse_sum_pos u j X).ne')
  exact continuous_const.add (continuous_finsetSum _ fun p _ =>
    Real.continuous_exp.comp (((continuous_nQ p.1 p.2).div_const _).div_const _))

lemma continuous_wS (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) :
    Continuous (fun X : Configuration d N => wS d u j X κ) := by
  unfold wS
  exact (Real.continuous_exp.comp (continuous_LxS u j).neg).mul (continuous_pQ u j κ)

lemma contDiff_nQ_lift {N : ℕ} (i : ℕ) (κ : Fin d → ℤ) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N × Fin d) =>
      nQ d i κ (ConfigurationLift d N y)) :=
  nQ_mem_smoothCore i κ

lemma contDiff_LxS_lift (u : ℝ) {N : ℕ} (j : ℕ) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N × Fin d) =>
      LxS d u j (ConfigurationLift d N y)) := by
  unfold LxS
  refine contDiff_const.mul (ContDiff.log ?_ fun y => (lse_sum_pos u j _).ne')
  refine contDiff_const.add (ContDiff.sum fun p _ => Real.contDiff_exp.comp ?_)
  exact ((contDiff_nQ_lift p.1 p.2).div_const _).div_const _

lemma contDiff_pQ_lift (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N × Fin d) =>
      pQ d u j (ConfigurationLift d N y) κ) := by
  unfold pQ
  refine ContDiff.div ?_ ?_ fun y => ?_
  · exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_nQ_lift j κ))
  · exact ContDiff.sum fun κ' _ => Real.contDiff_exp.comp (contDiff_const.mul (contDiff_nQ_lift j κ'))
  · exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨_, one_mem_cellBox j⟩).ne'

lemma contDiff_wS_lift (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N × Fin d) =>
      wS d u j (ConfigurationLift d N y) κ) := by
  unfold wS
  exact (Real.contDiff_exp.comp (contDiff_LxS_lift u j).neg).mul (contDiff_pQ_lift u j κ)

theorem hQ_mem_smoothCore (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) {f : Configuration d N → ℝ}
    (hf : f ∈ SmoothCore d N) : hQ d u j κ f ∈ SmoothCore d N := by
  show ContDiff ℝ ∞ (fun y => hQ d u j κ f (ConfigurationLift d N y))
  unfold hQ
  exact (show ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) from hf).mul
    ((contDiff_wS_lift u j κ).sqrt fun y => (wS_pos u j _ κ).ne')

end RieszPoincare.Providers.SmoothCase.MiddleCore
