import RieszPoincare.Providers.WholeRmeso.Defs

set_option autoImplicit false

/-!
# Elementary facts on the objects of `Defs.lean`

Scales (`side`, `mr`, `JJ`), the bumps `ψ_Q`, `φ` (values in `[0,1]`, `ψ_Q = 1` on its cell),
`cellCount ≤ n_Q`, the cell-centre distance `|x − c_Q| ≤ √d r/2`, and the occupation levels
(`occ ≤ L♯ ≤ L̃ ≤ L♯ + 1`).
-/

open MeasureTheory Real

namespace RieszPoincare.Providers.WholeRmeso

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail

variable {d : ℕ}

/-! ### Scales -/

lemma side_pos (j : ℕ) : 0 < side j := by unfold side; positivity

lemma side_le_one (j : ℕ) : side j ≤ 1 := by
  unfold side; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma side_mul_two_pow (j : ℕ) : side j * (2 : ℝ) ^ j = 1 := by
  unfold side; exact inv_mul_cancel₀ (by positivity)

lemma log_side (j : ℕ) : Real.log (side j) = -(j * Real.log 2) := by
  unfold side; rw [Real.log_inv, Real.log_pow]

lemma side_succ (i : ℕ) : side i = 2 * side (i + 1) := by
  unfold side; rw [pow_succ]; field_simp

lemma side_anti {i j : ℕ} (h : i ≤ j) : side j ≤ side i := by
  unfold side
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma mr_nonneg (N : ℕ) (u : ℝ) (j : ℕ) : 0 ≤ mr N u j := by
  unfold mr; exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (side_pos j).le _)

lemma mr_pos {N : ℕ} (hN : 0 < N) (u : ℝ) (j : ℕ) : 0 < mr N u j := by
  unfold mr; exact mul_pos (Nat.cast_pos.2 hN) (Real.rpow_pos_of_pos (side_pos j) _)

lemma mr_anti {N : ℕ} {u : ℝ} (hu : 0 ≤ u) {i j : ℕ} (h : i ≤ j) : mr N u j ≤ mr N u i := by
  unfold mr
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (side_pos j).le (side_anti h) hu) (Nat.cast_nonneg _)

lemma mr_zero (N : ℕ) (u : ℝ) : mr N u 0 = N := by simp [mr, side]

lemma JJ_pos (j : ℕ) : 0 < JJ j := by unfold JJ; positivity

lemma one_le_JJ (j : ℕ) : 1 ≤ JJ j := by unfold JJ; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-! ### Norm bounds in `ℝ^d` -/

lemma norm_le_sqrt_mul_of_abs_le {v : OneParticle d} {t : ℝ} (ht : 0 ≤ t)
    (hv : ∀ k, |v k| ≤ t) : ‖v‖ ≤ Real.sqrt d * t := by
  rw [EuclideanSpace.norm_eq]
  have hs : ∑ k, ‖v k‖ ^ 2 ≤ (d : ℝ) * t ^ 2 := by
    calc ∑ k, ‖v k‖ ^ 2 ≤ ∑ _k : Fin d, t ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hv k) 2
      _ = (d : ℝ) * t ^ 2 := by simp
  calc √(∑ k, ‖v k‖ ^ 2) ≤ √((d : ℝ) * t ^ 2) := Real.sqrt_le_sqrt hs
    _ = Real.sqrt d * t := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ht]

lemma abs_apply_le_norm (v : OneParticle d) (k : Fin d) : |v k| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v k
  rwa [Real.norm_eq_abs] at this

lemma sqrt_nat_le (d : ℕ) : Real.sqrt d ≤ d + 1 := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-! ### Dyadic cells -/

lemma dyadicIndex_bounds {j : ℕ} {κ : Fin d → ℤ} {x : OneParticle d}
    (h : dyadicIndex j x = κ) (k : Fin d) :
    (κ k : ℝ) ≤ (2 : ℝ) ^ j * x k ∧ (2 : ℝ) ^ j * x k < κ k + 1 := by
  subst h
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

lemma norm_sub_cellCenter_le {j : ℕ} {κ : Fin d → ℤ} {x : OneParticle d}
    (h : dyadicIndex j x = κ) : ‖x - cellCenter j κ‖ ≤ Real.sqrt d * (side j / 2) := by
  refine norm_le_sqrt_mul_of_abs_le (by linarith [side_pos j]) fun k => ?_
  obtain ⟨h1, h2⟩ := dyadicIndex_bounds h k
  have hs := side_mul_two_pow j
  have hsp := side_pos j
  simp only [cellCenter, PiLp.sub_apply, PiLp.toLp_apply]
  -- `x k ∈ [κ r, (κ+1) r)`
  have e1 : (κ k : ℝ) * side j ≤ x k := by
    have := mul_le_mul_of_nonneg_left h1 hsp.le
    rw [← mul_assoc, hs, one_mul] at this; linarith
  have e2 : x k < ((κ k : ℝ) + 1) * side j := by
    have := mul_lt_mul_of_pos_left h2 hsp
    rw [← mul_assoc, hs, one_mul] at this; linarith
  rw [abs_le]; constructor <;> nlinarith

/-! ### Bumps -/

lemma bumpProfile_nonneg (d : ℕ) (t : ℝ) : 0 ≤ bumpProfile d t :=
  Real.smoothTransition.nonneg _

lemma bumpProfile_le_one (d : ℕ) (t : ℝ) : bumpProfile d t ≤ 1 :=
  Real.smoothTransition.le_one _

lemma bumpProfile_gap_pos (d : ℕ) : 0 < ((d : ℝ) + 2) ^ 2 - ((d : ℝ) + 1) ^ 2 := by
  nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

lemma bumpProfile_eq_one {d : ℕ} {t : ℝ} (ht : t ≤ ((d : ℝ) + 1) ^ 2) : bumpProfile d t = 1 := by
  unfold bumpProfile
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (bumpProfile_gap_pos d)]; linarith

lemma bumpProfile_eq_zero {d : ℕ} {t : ℝ} (ht : ((d : ℝ) + 2) ^ 2 ≤ t) : bumpProfile d t = 0 := by
  unfold bumpProfile
  refine Real.smoothTransition.zero_of_nonpos ?_
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (bumpProfile_gap_pos d).le

lemma contDiff_bumpProfile (d : ℕ) {n : ℕ∞} : ContDiff ℝ n (bumpProfile d) := by
  unfold bumpProfile
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

lemma cubeBump_nonneg (y : OneParticle d) : 0 ≤ cubeBump d y := bumpProfile_nonneg _ _

lemma cubeBump_le_one (y : OneParticle d) : cubeBump d y ≤ 1 := bumpProfile_le_one _ _

lemma contDiff_cubeBump (d : ℕ) {n : ℕ∞} : ContDiff ℝ n (cubeBump d) := by
  unfold cubeBump
  exact (contDiff_bumpProfile d).comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)

lemma psiQ_nonneg (j : ℕ) (κ : Fin d → ℤ) (x : OneParticle d) : 0 ≤ psiQ j κ x :=
  cubeBump_nonneg _

lemma psiQ_le_one (j : ℕ) (κ : Fin d → ℤ) (x : OneParticle d) : psiQ j κ x ≤ 1 :=
  cubeBump_le_one _

lemma psiQ_eq_one {j : ℕ} {κ : Fin d → ℤ} {x : OneParticle d} (h : dyadicIndex j x = κ) :
    psiQ j κ x = 1 := by
  unfold psiQ cubeBump
  refine bumpProfile_eq_one ?_
  have hn : ‖cellCoord j κ x - halfPt d‖ ≤ Real.sqrt d * (1 / 2) := by
    refine norm_le_sqrt_mul_of_abs_le (by norm_num) fun k => ?_
    obtain ⟨h1, h2⟩ := dyadicIndex_bounds h k
    simp only [cellCoord, halfPt, PiLp.sub_apply, PiLp.toLp_apply]
    rw [abs_le]; constructor <;> linarith
  have := sqrt_nat_le d
  have h1 : ‖cellCoord j κ x - halfPt d‖ ≤ (d : ℝ) + 1 := by nlinarith [Real.sqrt_nonneg d]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

lemma nQ_nonneg {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) : 0 ≤ nQ j κ X :=
  Finset.sum_nonneg fun i _ => psiQ_nonneg _ _ _

lemma cellCount_le_nQ {N : ℕ} (j : ℕ) (κ : Fin d → ℤ) (X : ParticleConfig d N) :
    (cellCount j κ X : ℝ) ≤ nQ j κ X := by
  classical
  unfold cellCount nQ
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · rw [psiQ_eq_one h]; simp
  · simpa using psiQ_nonneg j κ (ParticlePosition X i)

lemma ballBump_nonneg (y : OneParticle d) : 0 ≤ ballBump d y := (ballBumpData d).nonneg

lemma ballBump_le_one (y : OneParticle d) : ballBump d y ≤ 1 := (ballBumpData d).le_one

lemma norm_lt_one_of_ballBump_ne_zero {y : OneParticle d} (h : ballBump d y ≠ 0) : ‖y‖ < 1 := by
  have hy : y ∈ Function.support (ballBump d) := h
  unfold ballBump at hy
  rw [ContDiffBump.support_eq, Metric.mem_ball, dist_zero_right] at hy
  exact hy

/-! ### Occupation levels -/

lemma one_le_Locc (u : ℝ) {N : ℕ} (j : ℕ) (X : ParticleConfig d N) : 1 ≤ Locc u j X :=
  le_max_left _ _

lemma occ_le_Locc (u : ℝ) {N : ℕ} {j : ℕ} (p : Fin (j + 1) × Fin N) (X : ParticleConfig d N) :
    occ u p.1 p.2 X ≤ Locc u j X :=
  le_max_of_le_right (le_ciSup (f := fun p : Fin (j + 1) × Fin N => occ u p.1 p.2 X)
    (Set.finite_range _).bddAbove p)

lemma lseTemp_pos {N : ℕ} (hN : 1 ≤ N) (j : ℕ) : 0 < lseTemp N j := by
  unfold lseTemp
  refine inv_pos.2 (Real.log_pos ?_)
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma exp_inv_lseTemp {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    Real.exp (1 / lseTemp N j) = 1 + ((j : ℝ) + 1) * N := by
  unfold lseTemp
  rw [one_div, inv_inv, Real.exp_log]
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma Locc_le_Lsm (u : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) (X : ParticleConfig d N) :
    Locc u j X ≤ Lsm u j X := by
  have hτ := lseTemp_pos hN j
  set τ := lseTemp N j
  set S := ∑ p : Fin (j + 1) × Fin N, Real.exp (occ u p.1 p.2 X / τ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hZ : 0 < Real.exp (1 / τ) + S := by positivity
  -- `e^{L♯/τ} ≤ Z`
  have key : Real.exp (Locc u j X / τ) ≤ Real.exp (1 / τ) + S := by
    unfold Locc
    rcases le_total 1 (⨆ p : Fin (j + 1) × Fin N, occ u p.1 p.2 X) with h | h
    · rw [max_eq_right h]
      have hne : Nonempty (Fin (j + 1) × Fin N) := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        rw [Real.iSup_of_isEmpty] at h; linarith
      obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p : Fin (j + 1) × Fin N =>
        occ u p.1 p.2 X)
      rw [← hp]
      have := Finset.single_le_sum (f := fun p : Fin (j + 1) × Fin N =>
        Real.exp (occ u p.1 p.2 X / τ)) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ p)
      have := (Real.exp_pos (1 / τ)).le
      beta_reduce at *
      linarith
    · rw [max_eq_left h]; linarith
  have := Real.log_le_log (Real.exp_pos _) key
  rw [Real.log_exp] at this
  unfold Lsm
  rw [div_le_iff₀ hτ] at this
  linarith [mul_comm τ (Real.log (Real.exp (1 / τ) + S))]

lemma Lsm_le_Locc_add_one (u : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) (X : ParticleConfig d N) :
    Lsm u j X ≤ Locc u j X + 1 := by
  have hτ := lseTemp_pos hN j
  set τ := lseTemp N j
  set L := Locc u j X
  have hL1 : 1 ≤ L := one_le_Locc u j X
  have hsum : ∑ p : Fin (j + 1) × Fin N, Real.exp (occ u p.1 p.2 X / τ) ≤
      ((j : ℝ) + 1) * N * Real.exp (L / τ) := by
    calc ∑ p : Fin (j + 1) × Fin N, Real.exp (occ u p.1 p.2 X / τ)
        ≤ ∑ _p : Fin (j + 1) × Fin N, Real.exp (L / τ) := by
          refine Finset.sum_le_sum fun p _ => Real.exp_le_exp.2 ?_
          exact div_le_div_of_nonneg_right (occ_le_Locc u p X) hτ.le
      _ = ((j : ℝ) + 1) * N * Real.exp (L / τ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin]
          push_cast; ring
  have h1 : Real.exp (1 / τ) ≤ Real.exp (L / τ) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right hL1 hτ.le)
  have hZ : Real.exp (1 / τ) + ∑ p : Fin (j + 1) × Fin N, Real.exp (occ u p.1 p.2 X / τ) ≤
      Real.exp (1 / τ) * Real.exp (L / τ) := by
    rw [exp_inv_lseTemp hN j] at h1 ⊢
    nlinarith [Real.exp_pos (L / τ)]
  have hZpos : 0 < Real.exp (1 / τ) +
      ∑ p : Fin (j + 1) × Fin N, Real.exp (occ u p.1 p.2 X / τ) :=
    add_pos_of_pos_of_nonneg (Real.exp_pos _)
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have := Real.log_le_log hZpos hZ
  rw [← Real.exp_add, Real.log_exp] at this
  unfold Lsm
  have hmul := mul_le_mul_of_nonneg_left this hτ.le
  rw [mul_add, mul_one_div_cancel hτ.ne', mul_div_cancel₀ _ hτ.ne'] at hmul
  linarith

end RieszPoincare.Providers.WholeRmeso
