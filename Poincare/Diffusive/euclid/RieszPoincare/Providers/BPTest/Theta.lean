import RieszPoincare.Providers.BPInter.Basic
import RieszPoincare.Providers.BPInter.Selection
import RieszPoincare.Providers.WholeRmesoTest.Main

set_option autoImplicit false

/-!
# The derivative of the cut `θ` and the weights `d_Q` (source L4050–L4053)

Original file (no copied code).  `θ' = 0` off `[1, 2]`, so `θ'` is bounded (`exists_bound_deriv_selTheta`).
Put `d_Q = |θ'(t_Q)| e^{λ(t_Q−3)/2}` (`dQ`; the source's `d_Q` carries the extra factor
`D^{-1/2} ≤ 1`, which we keep inside `√w_Q`).  Its support has `1 ≤ t_Q ≤ 2`, so
`d_Q ≤ C_θ 1_{t_Q ≥ 1} e^{-λ/2}`; at most `(2d+5)^d r^{-u}` box cells have `t_Q ≥ 1`
(bounded overlap, `sum_nQ_le`), and `r^{-u} e^{-J³/2} ≤ e^{u²/2}`.  Hence
`∑_{Q ∈ box} (d_Q + d_Q²) ≤ (C_θ + C_θ²)(2d+5)^d e^{u²/2}` (`sum_dQ_le`), uniformly in `N, j, R, X`
(the source's `∑_Q d_Q² ≤ C r^{-u} e^{-λ} ≤ C`, L4051–L4052).
-/

open MeasureTheory Real Filter
open scoped ContDiff Topology

namespace RieszPoincare.Providers.BPTest

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.Providers.WholeRmeso RieszPoincare.EuclidIBP
open RieszPoincare.Providers.BPInter

variable {d : ℕ}

/-! ### `θ'` -/

lemma hasDerivAt_selTheta (t : ℝ) : HasDerivAt selTheta (deriv selTheta t) t :=
  ((contDiff_selTheta (n := 1)).differentiable one_ne_zero t).hasDerivAt

lemma continuous_deriv_selTheta : Continuous (deriv selTheta) :=
  (contDiff_selTheta (n := 1)).continuous_deriv le_rfl

lemma deriv_selTheta_eq_zero_of_lt {t : ℝ} (ht : t < 1) : deriv selTheta t = 0 := by
  have h : selTheta =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds ht) fun x hx => selTheta_eq_zero (le_of_lt hx)
  rw [h.deriv_eq]; exact deriv_const t 0

lemma deriv_selTheta_eq_zero_of_gt {t : ℝ} (ht : 2 < t) : deriv selTheta t = 0 := by
  have h : selTheta =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x hx => selTheta_eq_one (le_of_lt hx)
  rw [h.deriv_eq]; exact deriv_const t 1

lemma mem_of_deriv_selTheta_ne {t : ℝ} (h : deriv selTheta t ≠ 0) : 1 ≤ t ∧ t ≤ 2 := by
  refine ⟨?_, ?_⟩
  · by_contra h'; exact h (deriv_selTheta_eq_zero_of_lt (lt_of_not_ge h'))
  · by_contra h'; exact h (deriv_selTheta_eq_zero_of_gt (lt_of_not_ge h'))

/-- `sup |θ'| < ∞`. -/
lemma exists_bound_deriv_selTheta : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv selTheta t| ≤ C := by
  have hs : HasCompactSupport (deriv selTheta) :=
    HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2)) fun t ht => by
      by_contra h; exact ht (Set.mem_Icc.2 (mem_of_deriv_selTheta_ne h))
  obtain ⟨C, hC⟩ := continuous_deriv_selTheta.bounded_above_of_compact_support hs
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  have := hC t
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-! ### `d_Q` -/

/-- `d_Q = |θ'(t_Q)| e^{λ(t_Q−3)/2}`. -/
noncomputable def dQ (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) : ℝ :=
  |deriv selTheta (tQ u j κ X)| * Real.exp (lamSel j * (tQ u j κ X - 3) / 2)

lemma dQ_nonneg (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    0 ≤ dQ u j κ X :=
  mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

lemma lamSel_nonneg (j : ℕ) : 0 ≤ lamSel j := by
  unfold lamSel; exact pow_nonneg (JJ_pos j).le 3

lemma one_le_lamSel (j : ℕ) : 1 ≤ lamSel j := by
  unfold lamSel; exact one_le_pow₀ (one_le_JJ j)

lemma continuous_dQ (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) :
    Continuous fun X : ParticleConfig d N => dQ u j κ X := by
  have ht : Continuous fun X : ParticleConfig d N => tQ u j κ X :=
    (contDiff_tQ u j κ (n := 0)).continuous
  unfold dQ
  exact (continuous_deriv_selTheta.comp ht).abs.mul
    (Real.continuous_exp.comp (((continuous_const.mul (ht.sub continuous_const))).div_const _))

/-- `d_Q ≤ C_θ 1_{t_Q ≥ 1} e^{-λ/2}`. -/
lemma dQ_le {Cθ : ℝ} (hθ0 : 0 ≤ Cθ) (hθ : ∀ t, |deriv selTheta t| ≤ Cθ) (u : ℝ) {N : ℕ}
    (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    dQ u j κ X ≤ Cθ * ((if 1 ≤ tQ u j κ X then (1 : ℝ) else 0) * Real.exp (-lamSel j / 2)) := by
  unfold dQ
  by_cases h : deriv selTheta (tQ u j κ X) = 0
  · rw [h, abs_zero, zero_mul]
    have : (0 : ℝ) ≤ (if 1 ≤ tQ u j κ X then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have := Real.exp_pos (-lamSel j / 2)
    positivity
  · obtain ⟨h1, h2⟩ := mem_of_deriv_selTheta_ne h
    rw [if_pos h1, one_mul]
    refine mul_le_mul (hθ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hθ0
    have := lamSel_nonneg j
    have : lamSel j * (tQ u j κ X - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos this (by linarith)
    linarith

/-- `θ(t_Q) |θ'(t_Q)| e^{λ(t_Q−3)} ≤ d_Q`. -/
lemma theta_mul_le_dQ (u : ℝ) {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    selTheta (tQ u j κ X) * |deriv selTheta (tQ u j κ X)| *
      Real.exp (lamSel j * (tQ u j κ X - 3)) ≤ dQ u j κ X := by
  unfold dQ
  by_cases h : deriv selTheta (tQ u j κ X) = 0
  · rw [h, abs_zero, mul_zero, zero_mul, zero_mul]
  · obtain ⟨-, h2⟩ := mem_of_deriv_selTheta_ne h
    have hθ1 := selTheta_le_one (tQ u j κ X)
    have hl := lamSel_nonneg j
    have hneg : lamSel j * (tQ u j κ X - 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl (by linarith)
    have he : Real.exp (lamSel j * (tQ u j κ X - 3)) ≤
        Real.exp (lamSel j * (tQ u j κ X - 3) / 2) := Real.exp_le_exp.2 (by linarith)
    calc selTheta (tQ u j κ X) * |deriv selTheta (tQ u j κ X)| *
          Real.exp (lamSel j * (tQ u j κ X - 3))
        ≤ 1 * |deriv selTheta (tQ u j κ X)| * Real.exp (lamSel j * (tQ u j κ X - 3) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)) he (Real.exp_pos _).le
            (by positivity)
      _ = _ := by ring

/-! ### Counting the cells with `t_Q ≥ 1` -/

lemma card_tQ_ge_one_le {N : ℕ} (hN : 1 ≤ N) (u R : ℝ) (j : ℕ) (X : ParticleConfig d N) :
    ∑ κ ∈ boxCells d R j, (if 1 ≤ tQ u j κ X then (1 : ℝ) else 0) ≤
      ((2 * d + 5 : ℕ) : ℝ) ^ d * (side j ^ u)⁻¹ := by
  have hm := mr_pos (by omega : 0 < N) u j
  set S := ∑ κ ∈ boxCells d R j, (if 1 ≤ tQ u j κ X then (1 : ℝ) else 0)
  have key : mr N u j * S ≤ N * ((2 * d + 5 : ℕ) : ℝ) ^ d := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun κ _ => ?_) (sum_nQ_le (boxCells d R j) j X)
    split_ifs with h
    · unfold tQ at h; rw [le_div_iff₀ hm] at h; linarith
    · rw [mul_zero]; exact nQ_nonneg j κ X
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs : 0 < side j ^ u := Real.rpow_pos_of_pos (side_pos j) u
  unfold mr at key
  have k2 : side j ^ u * S ≤ ((2 * d + 5 : ℕ) : ℝ) ^ d := by
    refine le_of_mul_le_mul_left ?_ hN0
    rw [← mul_assoc]; exact key
  rw [← div_eq_mul_inv, le_div_iff₀ hs, mul_comm]
  exact k2

/-- `r^{-u} e^{-J³/2} ≤ e^{u²/2}`. -/
lemma inv_side_rpow_mul_exp_le {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    (side j ^ u)⁻¹ * Real.exp (-lamSel j / 2) ≤ Real.exp (u ^ 2 / 2) := by
  have h1 : (side j ^ u)⁻¹ = ((2 : ℝ) ^ j) ^ u := by
    unfold side; rw [Real.inv_rpow (by positivity), inv_inv]
  have h2j : (2 : ℝ) ^ j ≤ Real.exp j := by
    calc (2 : ℝ) ^ j ≤ (Real.exp 1) ^ j :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) j
      _ = Real.exp j := Real.exp_one_pow j
  have h2 : ((2 : ℝ) ^ j) ^ u ≤ Real.exp (j * u) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (by positivity) h2j hu
  rw [h1]
  calc ((2 : ℝ) ^ j) ^ u * Real.exp (-lamSel j / 2)
      ≤ Real.exp (j * u) * Real.exp (-lamSel j / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (j * u - lamSel j / 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (u ^ 2 / 2) := by
        refine Real.exp_le_exp.2 ?_
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        unfold lamSel JJ
        nlinarith [sq_nonneg ((j : ℝ) - u), pow_nonneg hj 3, sq_nonneg (j : ℝ)]

/-- **`∑_{Q ∈ box} (d_Q + d_Q²) ≤ C`**, uniformly in `N, j, R, X`. -/
theorem sum_dQ_le {Cθ : ℝ} (hθ0 : 0 ≤ Cθ) (hθ : ∀ t, |deriv selTheta t| ≤ Cθ) {u : ℝ}
    (hu : 0 ≤ u) {N : ℕ} (hN : 1 ≤ N) (R : ℝ) (j : ℕ) (X : ParticleConfig d N) :
    ∑ κ ∈ boxCells d R j, (dQ u j κ X + dQ u j κ X ^ 2) ≤
      (Cθ + Cθ ^ 2) * (((2 * d + 5 : ℕ) : ℝ) ^ d * Real.exp (u ^ 2 / 2)) := by
  set e := Real.exp (-lamSel j / 2)
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by have := lamSel_nonneg j; linarith)
  have hterm : ∀ κ ∈ boxCells d R j, dQ u j κ X + dQ u j κ X ^ 2 ≤
      (Cθ + Cθ ^ 2) * ((if 1 ≤ tQ u j κ X then (1 : ℝ) else 0) * e) := by
    intro κ _
    set z := (if 1 ≤ tQ u j κ X then (1 : ℝ) else 0) * e
    have hz0 : 0 ≤ z := mul_nonneg (by split_ifs <;> norm_num) he0
    have hz1 : z ≤ 1 := by
      have : (if 1 ≤ tQ u j κ X then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      calc z ≤ 1 * 1 := mul_le_mul this he1 he0 zero_le_one
        _ = 1 := one_mul 1
    have h1 := dQ_le hθ0 hθ u j κ X
    have hq0 := dQ_nonneg u j κ X
    have h2 : dQ u j κ X ^ 2 ≤ Cθ ^ 2 * z := by
      calc dQ u j κ X ^ 2 ≤ (Cθ * z) ^ 2 := pow_le_pow_left₀ hq0 h1 2
        _ = Cθ ^ 2 * (z * z) := by ring
        _ ≤ Cθ ^ 2 * (z * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz1 hz0) (sq_nonneg _)
        _ = Cθ ^ 2 * z := by ring
    have : Cθ * z + Cθ ^ 2 * z = (Cθ + Cθ ^ 2) * z := by ring
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (∑ κ ∈ boxCells d R j, (if 1 ≤ tQ u j κ X then (1 : ℝ) else 0)) * e
      ≤ (((2 * d + 5 : ℕ) : ℝ) ^ d * (side j ^ u)⁻¹) * e :=
        mul_le_mul_of_nonneg_right (card_tQ_ge_one_le hN u R j X) he0
    _ = ((2 * d + 5 : ℕ) : ℝ) ^ d * ((side j ^ u)⁻¹ * e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_side_rpow_mul_exp_le hu j) (by positivity)

end RieszPoincare.Providers.BPTest
