module

public import RieszPoincare.Providers.SmoothCase.MidTestCost.Bump

@[expose] public section

set_option autoImplicit false

/-!
# `eq:weight` for the smoothed weight (source L968–L979)

`BB L B`: the linear form `L` on the lift space has per-label majorants `β_l ≥ 0`
(`|L W| ≤ ∑_l β_l |W_l|`) with `∑_l β_l ≤ B`.  We prove that the derivative of
`log w̃_Q = -L̃ + J³ n_Q/m_r - log ∑_{Q'} e^{J³ n_{Q'}/m_r}` satisfies
`BB (∇ log w̃_Q) (C J³ L̃ / r)` (`logwS_BB`), from `∑_l |∇_l n_Q| ≤ C L_{X_N} N R^u/R`
(`sum_nBeta_le`) and `L_{X_N} ≤ L̃`.
-/

open Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MidTestCost

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
  RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.TorusIBP
  RieszPoincare.Providers.TorusKernel RieszPoincareDraft

variable {d N : ℕ}

/-- Per-label majorants with total `≤ B`. -/
def BB (L : LiftSpace d N →L[ℝ] ℝ) (B : ℝ) : Prop :=
  ∃ β : Fin N → ℝ, (∀ l, 0 ≤ β l) ∧ (∀ W, |L W| ≤ ∑ l, β l * ‖labelProj d N l W‖) ∧
    ∑ l, β l ≤ B

lemma BB.zero : BB (0 : LiftSpace d N →L[ℝ] ℝ) 0 :=
  ⟨0, fun _ => le_rfl, fun W => by simp, by simp⟩

lemma BB.add {L M : LiftSpace d N →L[ℝ] ℝ} {B C : ℝ} (hL : BB L B) (hM : BB M C) :
    BB (L + M) (B + C) := by
  obtain ⟨β, hβ0, hβ, hβs⟩ := hL
  obtain ⟨γ, hγ0, hγ, hγs⟩ := hM
  refine ⟨fun l => β l + γ l, fun l => add_nonneg (hβ0 l) (hγ0 l), fun W => ?_, ?_⟩
  · rw [ContinuousLinearMap.add_apply]
    calc |L W + M W| ≤ |L W| + |M W| := abs_add_le _ _
      _ ≤ (∑ l, β l * ‖labelProj d N l W‖) + ∑ l, γ l * ‖labelProj d N l W‖ :=
          add_le_add (hβ W) (hγ W)
      _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
  · rw [sum_add_distrib]; linarith

lemma BB.neg {L : LiftSpace d N →L[ℝ] ℝ} {B : ℝ} (hL : BB L B) : BB (-L) B := by
  obtain ⟨β, h0, h, hs⟩ := hL
  exact ⟨β, h0, fun W => by rw [ContinuousLinearMap.neg_apply, abs_neg]; exact h W, hs⟩

lemma BB.sub {L M : LiftSpace d N →L[ℝ] ℝ} {B C : ℝ} (hL : BB L B) (hM : BB M C) :
    BB (L - M) (B + C) := by
  rw [sub_eq_add_neg]; exact hL.add hM.neg

lemma BB.smul (c : ℝ) {L : LiftSpace d N →L[ℝ] ℝ} {B : ℝ} (hL : BB L B) :
    BB (c • L) (|c| * B) := by
  obtain ⟨β, h0, h, hs⟩ := hL
  refine ⟨fun l => |c| * β l, fun l => mul_nonneg (abs_nonneg c) (h0 l), fun W => ?_, ?_⟩
  · rw [ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul]
    calc |c| * |L W| ≤ |c| * ∑ l, β l * ‖labelProj d N l W‖ :=
          mul_le_mul_of_nonneg_left (h W) (abs_nonneg c)
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg c)

lemma BB.mono {L : LiftSpace d N →L[ℝ] ℝ} {B C : ℝ} (hL : BB L B) (h : B ≤ C) : BB L C := by
  obtain ⟨β, h0, h1, hs⟩ := hL
  exact ⟨β, h0, h1, hs.trans h⟩

lemma BB.sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {L : ι → LiftSpace d N →L[ℝ] ℝ}
    {B : ι → ℝ} (h : ∀ p ∈ s, BB (L p) (B p)) : BB (∑ p ∈ s, L p) (∑ p ∈ s, B p) := by
  induction s using Finset.induction_on with
  | empty => simpa using (BB.zero (d := d) (N := N))
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun p hp => h p (mem_insert_of_mem hp))

lemma BB_nDer (i : ℕ) (κ : Fin d → ℤ) (y : LiftSpace d N) :
    BB (nDer i κ y) (∑ l, nBeta i κ y l) :=
  ⟨nBeta i κ y, nBeta_nonneg i κ y, nDer_bound i κ y, le_rfl⟩

lemma mr_pos {N : ℕ} (hN : 1 ≤ N) (u : ℝ) (i : ℕ) : 0 < mr N u i := by
  unfold mr
  have : (0 : ℝ) < N := by exact_mod_cast hN
  positivity

/-- The constant of `sum_nBeta_le`. -/
noncomputable def K1 (d : ℕ) (u : ℝ) : ℝ := d * (bumpD * (4 * π)) * 9 ^ d * 2 ^ u * 2 ^ u

lemma K1_nonneg (d : ℕ) (u : ℝ) : 0 ≤ K1 d u := by
  unfold K1; have := bumpD_nonneg; positivity

/-- **`eq:weight`, block form**: `∇ log w̃_Q` has per-label majorants summing to
`≤ 3 K₁ J³ L̃ / r`. -/
theorem logwS_BB {u : ℝ} (hu : 0 ≤ u) (hN : 1 ≤ N) (j : ℕ) (κ : Fin d → ℤ)
    (y : LiftSpace d N) :
    ∃ G' : LiftSpace d N →L[ℝ] ℝ,
      HasFDerivAt (fun y => Real.log (wS d u j (ConfigurationLift d N y) κ)) G' y ∧
      BB G' (3 * K1 d u * (1 + (j : ℝ)) ^ 3 * LxS d u j (ConfigurationLift d N y) * 2 ^ j) := by
  classical
  have hT := lseTemp_pos (d := d) j
  -- the pieces
  let c : (Σ _ : ℕ, Fin d → ℤ) → ℝ := fun p => (mr N u p.1 * lseTemp d j)⁻¹
  let Sf : LiftSpace d N → ℝ := fun y => Real.exp (1 / lseTemp d j) +
    ∑ p ∈ levelCells d j, Real.exp (c p * nQ d p.1 p.2 (ConfigurationLift d N y))
  let Zf : LiftSpace d N → ℝ := fun y =>
    ∑ κ' ∈ cellBox d j, Real.exp (selTemp N u j * nQ d j κ' (ConfigurationLift d N y))
  have hSpos : ∀ y, 0 < Sf y := fun y => by
    have := Finset.sum_nonneg (s := levelCells d j)
      (fun p _ => (Real.exp_pos (c p * nQ d p.1 p.2 (ConfigurationLift d N y))).le)
    simp only [Sf]; linarith [Real.exp_pos (1 / lseTemp d j)]
  have hZpos : ∀ y, 0 < Zf y := fun y =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨_, one_mem_cellBox j⟩
  have hLx : ∀ y, LxS d u j (ConfigurationLift d N y) = lseTemp d j * Real.log (Sf y) := by
    intro y
    unfold LxS
    have : ∑ p ∈ levelCells d j, Real.exp (nQ d p.1 p.2 (ConfigurationLift d N y) /
          mr N u p.1 / lseTemp d j) =
        ∑ p ∈ levelCells d j, Real.exp (c p * nQ d p.1 p.2 (ConfigurationLift d N y)) :=
      sum_congr rfl fun p _ => by simp only [c]; rw [div_div, div_eq_inv_mul]
    rw [this]
  have hfun : (fun y => Real.log (wS d u j (ConfigurationLift d N y) κ)) =
      fun y => -(lseTemp d j * Real.log (Sf y)) +
        selTemp N u j * nQ d j κ (ConfigurationLift d N y) - Real.log (Zf y) := by
    funext y
    unfold wS pQ
    rw [hLx y, Real.log_mul (Real.exp_pos _).ne' (div_pos (Real.exp_pos _) (hZpos y)).ne',
      Real.log_exp, Real.log_div (Real.exp_pos _).ne' (hZpos y).ne', Real.log_exp]
    ring
  have hn : ∀ (i : ℕ) (κ' : Fin d → ℤ), HasFDerivAt
      (fun y => nQ d i κ' (ConfigurationLift d N y)) (nDer i κ' y) y :=
    fun i κ' => hasFDerivAt_nQ i κ' y
  have hS' := (hasFDerivAt_const (Real.exp (1 / lseTemp d j)) y).fun_add
    (HasFDerivAt.fun_sum (u := levelCells d j) fun p _ => ((hn p.1 p.2).const_mul (c p)).exp)
  have hZ' := HasFDerivAt.fun_sum (u := cellBox d j) fun κ' _ =>
    ((hn j κ').const_mul (selTemp N u j)).exp
  have hG := (((hS'.log (hSpos y).ne').const_mul (lseTemp d j)).fun_neg.fun_add
    ((hn j κ).const_mul (selTemp N u j))).fun_sub (hZ'.log (hZpos y).ne')
  rw [hfun]
  refine ⟨_, hG, ?_⟩
  -- block bounds of the pieces
  set L := Lx d u j (ConfigurationLift d N y) with hLdef
  have hL1 : 1 ≤ L := one_le_Lx u j _
  have bp : ∀ p ∈ levelCells d j,
      BB (nDer p.1 p.2 y) (K1 d u * L * 2 ^ p.1 * mr N u p.1) := by
    intro p hp
    have hpj : p.1 ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hp).1)
    exact (BB_nDer p.1 p.2 y).mono (sum_nBeta_le hu hpj p.2 y)
  have bj : ∀ κ' : Fin d → ℤ, BB (nDer j κ' y) (K1 d u * L * 2 ^ j * mr N u j) :=
    fun κ' => (BB_nDer j κ' y).mono (sum_nBeta_le hu le_rfl κ' y)
  have hBB := ((((BB.zero.add (BB.sum (levelCells d j) fun p hp =>
      ((bp p hp).smul (c p)).smul
        (Real.exp (c p * nQ d p.1 p.2 (ConfigurationLift d N y))))).smul
      (Sf y)⁻¹).smul (lseTemp d j)).neg.add ((bj κ).smul (selTemp N u j))).sub
    ((BB.sum (cellBox d j) fun κ' _ => ((bj κ').smul (selTemp N u j)).smul
      (Real.exp (selTemp N u j * nQ d j κ' (ConfigurationLift d N y)))).smul (Zf y)⁻¹)
  refine hBB.mono ?_
  -- the scalar bound
  have hK1 := K1_nonneg d u
  have hJ : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 3 := one_le_pow₀ (by linarith [(j.cast_nonneg : (0:ℝ) ≤ j)])
  have hmj := mr_pos hN u j
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hLS : L ≤ LxS d u j (ConfigurationLift d N y) := Lx_le_LxS u j _
  have hsel : selTemp N u j * mr N u j = (1 + (j : ℝ)) ^ 3 := by
    unfold selTemp; field_simp
  -- term 1
  have hterm1 : ∀ p ∈ levelCells d j,
      |Real.exp (c p * nQ d p.1 p.2 (ConfigurationLift d N y))| *
          (|c p| * (K1 d u * L * 2 ^ p.1 * mr N u p.1)) ≤
        (lseTemp d j)⁻¹ * (K1 d u * L * 2 ^ j) *
          Real.exp (c p * nQ d p.1 p.2 (ConfigurationLift d N y)) := by
    intro p hp
    have hpj : p.1 ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_sigma.1 hp).1)
    have hmp := mr_pos hN u p.1
    have hc : |c p| * mr N u p.1 = (lseTemp d j)⁻¹ := by
      simp only [c]
      rw [abs_of_pos (inv_pos.2 (mul_pos hmp hT))]
      field_simp
    have h2p : (2 : ℝ) ^ p.1 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hpj
    rw [abs_of_pos (Real.exp_pos _)]
    calc Real.exp (c p * nQ d p.1 p.2 (ConfigurationLift d N y)) *
          (|c p| * (K1 d u * L * 2 ^ p.1 * mr N u p.1))
        = (|c p| * mr N u p.1) * (K1 d u * L * 2 ^ p.1) *
          Real.exp (c p * nQ d p.1 p.2 (ConfigurationLift d N y)) := by ring
      _ ≤ (|c p| * mr N u p.1) * (K1 d u * L * 2 ^ j) *
          Real.exp (c p * nQ d p.1 p.2 (ConfigurationLift d N y)) := by
          gcongr
      _ = _ := by rw [hc]
  have hsumS : ∑ p ∈ levelCells d j, Real.exp (c p * nQ d p.1 p.2 (ConfigurationLift d N y))
      ≤ Sf y := by
    simp only [Sf]; linarith [Real.exp_pos (1 / lseTemp d j)]
  have hT1 : |lseTemp d j| * (|(Sf y)⁻¹| * (0 + ∑ p ∈ levelCells d j,
      |Real.exp (c p * nQ d p.1 p.2 (ConfigurationLift d N y))| *
        (|c p| * (K1 d u * L * 2 ^ p.1 * mr N u p.1)))) ≤ K1 d u * L * 2 ^ j := by
    rw [abs_of_pos hT, abs_of_pos (inv_pos.2 (hSpos y)), zero_add]
    have h1 := sum_le_sum hterm1
    rw [← mul_sum] at h1
    have h2 : (lseTemp d j)⁻¹ * (K1 d u * L * 2 ^ j) *
        ∑ p ∈ levelCells d j, Real.exp (c p * nQ d p.1 p.2 (ConfigurationLift d N y)) ≤
        (lseTemp d j)⁻¹ * (K1 d u * L * 2 ^ j) * Sf y :=
      mul_le_mul_of_nonneg_left hsumS (by positivity)
    calc lseTemp d j * ((Sf y)⁻¹ * ∑ p ∈ levelCells d j,
          |Real.exp (c p * nQ d p.1 p.2 (ConfigurationLift d N y))| *
            (|c p| * (K1 d u * L * 2 ^ p.1 * mr N u p.1)))
        ≤ lseTemp d j * ((Sf y)⁻¹ * ((lseTemp d j)⁻¹ * (K1 d u * L * 2 ^ j) * Sf y)) := by
          gcongr; exact h1.trans h2
      _ = K1 d u * L * 2 ^ j := by
          have := (hSpos y).ne'; have := hT.ne'; field_simp
  -- term 2
  have hT2 : |selTemp N u j| * (K1 d u * L * 2 ^ j * mr N u j) =
      K1 d u * (1 + (j : ℝ)) ^ 3 * L * 2 ^ j := by
    rw [abs_of_nonneg (by unfold selTemp; positivity)]
    rw [← hsel]; ring
  -- term 3
  have hT3 : |(Zf y)⁻¹| * ∑ κ' ∈ cellBox d j,
      |Real.exp (selTemp N u j * nQ d j κ' (ConfigurationLift d N y))| *
        (|selTemp N u j| * (K1 d u * L * 2 ^ j * mr N u j)) =
      K1 d u * (1 + (j : ℝ)) ^ 3 * L * 2 ^ j := by
    rw [abs_of_pos (inv_pos.2 (hZpos y))]
    simp only [abs_of_pos (Real.exp_pos _)]
    rw [← sum_mul, ← mul_assoc]
    have : (Zf y)⁻¹ * ∑ κ' ∈ cellBox d j,
        Real.exp (selTemp N u j * nQ d j κ' (ConfigurationLift d N y)) = 1 :=
      inv_mul_cancel₀ (hZpos y).ne'
    rw [this, one_mul, hT2]
  rw [hT3]
  have hL0 : 0 ≤ L := by linarith
  calc _ ≤ K1 d u * L * 2 ^ j + K1 d u * (1 + (j : ℝ)) ^ 3 * L * 2 ^ j +
        K1 d u * (1 + (j : ℝ)) ^ 3 * L * 2 ^ j := by
        have := hT1; rw [hT2]; linarith
    _ ≤ 3 * K1 d u * (1 + (j : ℝ)) ^ 3 * L * 2 ^ j := by
        have : K1 d u * L * 2 ^ j ≤ K1 d u * (1 + (j : ℝ)) ^ 3 * L * 2 ^ j := by
          have := mul_le_mul_of_nonneg_left hJ hK1
          have h0 : 0 ≤ L * 2 ^ j := by positivity
          nlinarith
        linarith
    _ ≤ _ := by gcongr

end RieszPoincare.Providers.SmoothCase.MidTestCost
