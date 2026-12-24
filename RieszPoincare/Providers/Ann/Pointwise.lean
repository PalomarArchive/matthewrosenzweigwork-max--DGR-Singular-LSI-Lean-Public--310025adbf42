module

public import RieszPoincare.Providers.Ann.Statement

@[expose] public section

/-!
# `lem:ann#pointwise` (manuscript L589–L591): `|T_R(z)| ≤ C_R (1 + |z|^{-s})`

`S_w = O_R(|z|²)` (each summand `2 w_k (1 - cos 2πk·z) P_k` has norm `≤ 16π²R² w_k |z|²` on the
annulus `|k| ≤ 2R`, and `∑ w_k ≤ 1`), while `|D²g(z)| ≤ C|z|^{-s-2}` on the centred cell
(`kernel_D2_cell_bound`, from the audited local expansion `ext:crs`).
-/

open Real Finset

namespace RieszPoincare.Providers.Ann

open RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Norm bound `‖S_w(z)‖ ≤ 16π² R² |z|²` for the annular weights. -/
theorem norm_covSK_annulus_le (R : ℕ) (z : E d) :
    ‖covSK (annWeight d R) (annulus d R) z‖ ≤ 16 * π ^ 2 * (R : ℝ) ^ 2 * ‖z‖ ^ 2 := by
  unfold covSK
  have hw : ∀ k, 0 ≤ annWeight d R k := annWeight_nonneg R
  have hterm : ∀ k ∈ annulus d R, ‖covTerm (annWeight d R) z k‖ ≤
      annWeight d R k * (16 * π ^ 2 * (R : ℝ) ^ 2 * ‖z‖ ^ 2) := by
    intro k hk
    refine (norm_covTerm_le hw z k).trans ?_
    have hkR : ‖freqVec k‖ ≤ 2 * R := (mem_annulus.1 hk).2
    set θ := 2 * π * inner ℝ (freqVec k) z
    have h1 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
    have h2 : |inner ℝ (freqVec k) z| ≤ 2 * R * ‖z‖ :=
      (abs_real_inner_le_norm _ _).trans (by gcongr)
    have h3 : inner ℝ (freqVec k) z ^ 2 ≤ (2 * R * ‖z‖) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rwa [sq_abs] at this
    have hθ : θ ^ 2 / 2 = 2 * π ^ 2 * inner ℝ (freqVec k) z ^ 2 := by simp only [θ]; ring
    have hwk := hw k
    have : 1 - Real.cos θ ≤ 8 * π ^ 2 * (R : ℝ) ^ 2 * ‖z‖ ^ 2 := by
      rw [hθ] at h1; nlinarith [Real.pi_pos]
    calc 2 * (annWeight d R k * (1 - Real.cos θ))
        ≤ 2 * (annWeight d R k * (8 * π ^ 2 * (R : ℝ) ^ 2 * ‖z‖ ^ 2)) := by gcongr
      _ = _ := by ring
  calc ‖∑ k ∈ annulus d R, covTerm (annWeight d R) z k‖
      ≤ ∑ k ∈ annulus d R, ‖covTerm (annWeight d R) z k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ annulus d R, annWeight d R k * (16 * π ^ 2 * (R : ℝ) ^ 2 * ‖z‖ ^ 2) :=
        sum_le_sum hterm
    _ = (∑ k ∈ annulus d R, annWeight d R k) * (16 * π ^ 2 * (R : ℝ) ^ 2 * ‖z‖ ^ 2) := by
        rw [sum_mul]
    _ ≤ 1 * (16 * π ^ 2 * (R : ℝ) ^ 2 * ‖z‖ ^ 2) := by
        gcongr
        exact annWeight_sum_le R
    _ = _ := one_mul _

/-- **lem:ann#pointwise**: for every `R`, `|T_R(z)| ≤ C_R |z|^{-s}` for `z ≠ 0`. -/
theorem annT_abs_le (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : UnitAddTorus (Fin d), z ≠ 0 →
      |annT d s a R z| ≤ C * ‖shortLift d z‖ ^ (-s) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  obtain ⟨CG, hCG, hG2⟩ := kernel_D2_cell_bound hd hs0 hsd ha
  refine ⟨(d : ℝ) ^ 2 * (16 * π ^ 2 * (R : ℝ) ^ 2 * CG), by positivity, fun z hz => ?_⟩
  set y := shortLift d z
  have hy : y ≠ 0 := shortLift_ne_zero hz
  have hc : ∀ j, |y j| ≤ 1 / 2 := abs_shortLift_le z
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  unfold annT
  refine (abs_hessPair_le' _ _ fun i j => hG2 y hy hc i j).trans ?_
  have hpow : ‖y‖ ^ 2 * ‖y‖ ^ (-s - 2) = ‖y‖ ^ (-s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]; congr 1; push_cast; ring
  calc (d : ℝ) ^ 2 * (‖covSK (annWeight d R) (annulus d R) y‖ * (CG * ‖y‖ ^ (-s - 2)))
      ≤ (d : ℝ) ^ 2 * (16 * π ^ 2 * (R : ℝ) ^ 2 * ‖y‖ ^ 2 * (CG * ‖y‖ ^ (-s - 2))) := by
        gcongr
        exact norm_covSK_annulus_le R y
    _ = _ := by rw [← hpow]; ring

/-- Part 2 of `lem:ann` (in fact for every `R`). -/
theorem annPointwise : AnnPointwiseStmt := by
  intro d s a hd hs hsd ha
  refine ⟨0, fun R _ => ?_⟩
  obtain ⟨C, hC, h⟩ := annT_abs_le hd hs hsd ha R
  refine ⟨C, fun z hz => (h z hz).trans ?_⟩
  nlinarith

end RieszPoincare.Providers.Ann
