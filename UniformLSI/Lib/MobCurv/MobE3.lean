module

public import Mathlib
public import UniformLSI.Lib.MobCurv.MobRow

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

theorem mcTheta_nonneg (d : ℕ) (α : ℝ) (m : ℕ) (lam : ℝ) (ε : ℝ≥0) (X : Config d m)
    (hε : 0 < (ε : ℝ)) (hlam : 0 ≤ lam) : 0 ≤ mcTheta d α m lam ε X := by
  unfold mcTheta
  split_ifs
  · exact add_nonneg (mul_nonneg (mul_nonneg hlam (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (le_trans (Real.sqrt_nonneg _)
        (le_max_right _ _)) _)) (mul_nonneg hlam (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => (hk_pos hε _).le))
  · exact le_rfl

theorem mobile_energy_row (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) {w : Torus d → ℝ} (hw : IsSmoothTorus w) (hwe : ∀ x, w (-x) = w x)
    (hG : ∀ x : Torus d, x ≠ 0 → 0 ≤ gKernel d hd a ha 0 x + w x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (ε : ℝ≥0), 0 < ε → ∀ (lam : ℝ), 0 ≤ lam →
      ∀ X : Config d m,
        mcEnergy d hd a ha w ε m lam X ≤ C * mcTheta d α m lam ε X + C * (lam * (m : ℝ) ^ 2) ∧
        ∑ i, mcRow d hd a ha w ε m lam X i ^ mcExp d α ≤
          C * (lam * m) ^ (mcExp d α - 1) *
            (mcTheta d α m lam ε X + lam * (m : ℝ) ^ 2) 
:= by
  classical
  have _hwe := hwe
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨CG, hCG⟩ := G_profile d hd a ha hw hG
  obtain ⟨CB, hCB0, hCB⟩ := G_bdd d hd a ha hw hG
  obtain ⟨CT, hCT0, hCT⟩ := T_bound d hd hα0 hα1
  set A : ℝ := |CG| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  set p : ℝ := mcExp d α with hpdef
  have hp1 : 1 < p := by
    rw [hpdef, mcExp, lt_div_iff₀ (by linarith)]; linarith
  have hp0 : 0 < p := by linarith
  have hC1 : 0 ≤ A * (1 + CT) := mul_nonneg hA0 (by linarith)
  have hC2 : 0 ≤ A ^ p * CT := mul_nonneg (Real.rpow_nonneg hA0 _) hCT0
  have hC3 : 0 ≤ CB ^ p := Real.rpow_nonneg hCB0 _
  set Cc : ℝ := max (max (A * (1 + CT)) (A ^ p * CT)) (max CB (CB ^ p)) with hCc
  have hCc0 : 0 ≤ Cc := le_max_of_le_left (le_max_of_le_left hC1)
  have hcc1 : A * (1 + CT) ≤ Cc := le_max_of_le_left (le_max_left _ _)
  have hcc2 : A ^ p * CT ≤ Cc := le_max_of_le_left (le_max_right _ _)
  have hcc3 : CB ≤ Cc := le_max_of_le_right (le_max_left _ _)
  have hcc4 : CB ^ p ≤ Cc := le_max_of_le_right (le_max_right _ _)
  refine ⟨Cc, hCc0, ?_⟩
  intro m ε hε lam hlam X
  have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hY : 0 ≤ lam * (m : ℝ) ^ 2 := by positivity
  have hR : 0 ≤ (lam * m) ^ (p - 1) := Real.rpow_nonneg (mul_nonneg hlam hm0) _
  have hrowdef : ∀ i, mcRow d hd a ha w ε m lam X i =
      lam * ∑ j ∈ Finset.univ.erase i, coreG d hd a ha w ε (X i - X j) := fun i => rfl
  have hEdef : mcEnergy d hd a ha w ε m lam X =
      lam * ∑ i, ∑ j ∈ Finset.Ioi i, coreG d hd a ha w ε (X i - X j) := by
    unfold mcEnergy; rw [pairEnergy_eq]
  -- Theta
  have hΘ : 0 ≤ mcTheta d α m lam ε X := mcTheta_nonneg d α m lam ε X hε' hlam
  by_cases hm2 : m < 2
  · -- empty
    have hem : ∀ i : Fin m, Finset.univ.erase i = ∅ := by
      intro i
      apply Finset.card_eq_zero.1
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp; omega
    have hΘ0 : mcTheta d α m lam ε X = 0 := by
      unfold mcTheta; simp only [show ¬ (2 ≤ m) by omega, ite_false]
    have hsub : ∀ i j : Fin m, j ∈ Finset.Ioi i → False := by
      intro i j hj
      have := Finset.mem_Ioi.1 hj
      have h1 : i.val < j.val := this
      have := i.2; have := j.2; omega
    constructor
    · rw [hEdef]
      have : ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, coreG d hd a ha w ε (X i - X j) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => (hsub i j hj).elim
      rw [this, mul_zero, hΘ0, mul_zero, zero_add]
      exact mul_nonneg hCc0 hY
    · have : ∑ i, mcRow d hd a ha w ε m lam X i ^ p = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hrowdef, hem i, Finset.sum_empty, mul_zero, Real.zero_rpow hp0.ne']
      rw [this]
      exact mul_nonneg (mul_nonneg hCc0 hR) (add_nonneg hΘ hY)
  · have hm2' : 2 ≤ m := by omega
    by_cases hεb : 1 / 16 ≤ (ε : ℝ)
    · -- large epsilon: G bounded
      have hb := fun i j => hCB ε hεb (X i - X j)
      have hg0 : ∀ i j, 0 ≤ coreG d hd a ha w ε (X i - X j) := fun i j => (hb i j).1
      have hg1 : ∀ i j, coreG d hd a ha w ε (X i - X j) ≤ CB := fun i j => (hb i j).2
      have hrow := row_general (fun i j => coreG d hd a ha w ε (X i - X j)) hg0 hp1.le hlam
      have hP : ∑ i, ∑ j ∈ Finset.univ.erase i, coreG d hd a ha w ε (X i - X j) ^ p ≤
          (m : ℝ) ^ 2 * CB ^ p := by
        refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Real.rpow_le_rpow (hg0 i j) (hg1 i j) hp0.le) ?_
        exact sum_erase_const_le hC3
      have hE : ∑ i, ∑ j ∈ Finset.univ.erase i, coreG d hd a ha w ε (X i - X j) ≤
          (m : ℝ) ^ 2 * CB := by
        refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hg1 i j) ?_
        exact sum_erase_const_le hCB0
      constructor
      · rw [hEdef]
        have h1 := sum_Ioi_le_erase (fun i j => coreG d hd a ha w ε (X i - X j)) hg0
        have h2 : lam * ∑ i, ∑ j ∈ Finset.Ioi i, coreG d hd a ha w ε (X i - X j) ≤
            lam * ((m : ℝ) ^ 2 * CB) :=
          mul_le_mul_of_nonneg_left (h1.trans hE) hlam
        have h3 : lam * ((m : ℝ) ^ 2 * CB) ≤ Cc * (lam * (m : ℝ) ^ 2) := by
          have : lam * ((m : ℝ) ^ 2 * CB) = CB * (lam * (m : ℝ) ^ 2) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hcc3 hY
        have h4 : 0 ≤ Cc * mcTheta d α m lam ε X := mul_nonneg hCc0 hΘ
        linarith
      · have h1 : ∑ i, mcRow d hd a ha w ε m lam X i ^ p ≤
            (lam * m) ^ (p - 1) * (lam * ((m : ℝ) ^ 2 * CB ^ p)) := by
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [hrowdef])) ?_
          refine hrow.trans (mul_le_mul_of_nonneg_left ?_ hR)
          exact mul_le_mul_of_nonneg_left hP hlam
        have h2 : (lam * m) ^ (p - 1) * (lam * ((m : ℝ) ^ 2 * CB ^ p)) =
            CB ^ p * ((lam * m) ^ (p - 1) * (lam * (m : ℝ) ^ 2)) := by ring
        rw [h2] at h1
        have h3 : CB ^ p * ((lam * m) ^ (p - 1) * (lam * (m : ℝ) ^ 2)) ≤
            Cc * ((lam * m) ^ (p - 1) * (lam * (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcc4 (mul_nonneg hR hY)
        have h4 : Cc * ((lam * m) ^ (p - 1) * (lam * (m : ℝ) ^ 2)) ≤
            Cc * ((lam * m) ^ (p - 1) * (mcTheta d α m lam ε X + lam * (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hR) hCc0
        calc _ ≤ _ := h1
          _ ≤ _ := h3
          _ ≤ _ := h4
          _ = _ := by ring
    · -- small epsilon
      push Not at hεb
      have hh : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε'
      have hε1 : (ε : ℝ) ≤ 1 := by linarith
      have hb : ∀ i j, 0 ≤ coreG d hd a ha w ε (X i - X j) ∧
          coreG d hd a ha w ε (X i - X j) ≤
            A * (max (torusDist (X i - X j)) (Real.sqrt ε)) ^ (-((d : ℝ) - 2)) := by
        intro i j
        have := hCG ε hε1 (X i - X j) (Or.inl hε.ne')
        refine ⟨this.1, this.2.trans ?_⟩
        exact mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg (le_max_of_le_left (torusDist_nonneg _)) _)
      have hg0 : ∀ i j, 0 ≤ coreG d hd a ha w ε (X i - X j) := fun i j => (hb i j).1
      have hMnn : ∀ i j, 0 ≤ (max (torusDist (X i - X j)) (Real.sqrt ε)) ^ (-((d : ℝ) - 2)) :=
        fun i j => Real.rpow_nonneg (le_max_of_le_left (torusDist_nonneg _)) _
      have hgp : ∀ i j, coreG d hd a ha w ε (X i - X j) ^ p ≤ A ^ p * tt d α (Real.sqrt ε) X i j := by
        intro i j
        calc coreG d hd a ha w ε (X i - X j) ^ p
            ≤ (A * (max (torusDist (X i - X j)) (Real.sqrt ε)) ^ (-((d : ℝ) - 2))) ^ p :=
              Real.rpow_le_rpow (hg0 i j) (hb i j).2 hp0.le
          _ = A ^ p * tt d α (Real.sqrt ε) X i j := by
              rw [Real.mul_rpow hA0 (hMnn i j)]
              congr 1
              exact M_rpow_eq_tt d hd α X (Real.sqrt ε) i j
      have hg1 : ∀ i j, coreG d hd a ha w ε (X i - X j) ≤ A * 1 + A * tt d α (Real.sqrt ε) X i j := by
        intro i j
        have h1 := M_le_one_add (hMnn i j) hp1.le
        rw [M_rpow_eq_tt d hd α X (Real.sqrt ε) i j] at h1
        calc _ ≤ A * (max (torusDist (X i - X j)) (Real.sqrt ε)) ^ (-((d : ℝ) - 2)) := (hb i j).2
          _ ≤ A * (1 + tt d α (Real.sqrt ε) X i j) := mul_le_mul_of_nonneg_left h1 hA0
          _ = _ := by ring
      have hT := hCT m hm2' ε hε' hεb.le X
      set Tt : ℝ := ∑ i, ∑ j ∈ Finset.univ.erase i, tt d α (Real.sqrt ε) X i j with hTt
      set S : ℝ := ∑ i, (max (mcNear X i) (Real.sqrt ε)) ^ (-((d : ℝ) - α)) with hS
      set PH : ℝ := ∑ p ∈ pairs m, hk d (ε : ℝ) (X p.1 - X p.2) with hPH
      set Q : ℝ := (m : ℝ) ^ (α / (d : ℝ)) * S + (m : ℝ) ^ 2 + PH with hQ
      have hPH' : PH = ∑ i, ∑ j ∈ Finset.Ioi i, hk d (ε : ℝ) (X i - X j) :=
        sum_pairs_eq (fun i j => hk d (ε : ℝ) (X i - X j))
      have hΘe : mcTheta d α m lam ε X =
          lam * (m : ℝ) ^ (α / (d : ℝ)) * S + lam * PH := by
        unfold mcTheta
        simp only [show 2 ≤ m from hm2', ite_true, hPH']
        rfl
      have hlamQ : lam * Q = mcTheta d α m lam ε X + lam * (m : ℝ) ^ 2 := by
        rw [hΘe, hQ]; ring
      have hrow := row_general (fun i j => coreG d hd a ha w ε (X i - X j)) hg0 hp1.le hlam
      have hP : ∑ i, ∑ j ∈ Finset.univ.erase i, coreG d hd a ha w ε (X i - X j) ^ p ≤
          A ^ p * (CT * Q) := by
        calc _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, A ^ p * tt d α (Real.sqrt ε) X i j :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hgp i j
          _ = A ^ p * Tt := by simp only [← Finset.mul_sum]; rfl
          _ ≤ A ^ p * (CT * Q) := mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg hA0 _)
      have hE : ∑ i, ∑ j ∈ Finset.univ.erase i, coreG d hd a ha w ε (X i - X j) ≤
          (m : ℝ) ^ 2 * A + A * (CT * Q) := by
        calc _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, (A * 1 + A * tt d α (Real.sqrt ε) X i j) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hg1 i j
          _ = ∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, (A * 1) + A * Tt := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
          _ ≤ (m : ℝ) ^ 2 * (A * 1) + A * (CT * Q) := by
              refine add_le_add (sum_erase_const_le (by linarith)) ?_
              exact mul_le_mul_of_nonneg_left hT hA0
          _ = _ := by ring
      constructor
      · rw [hEdef]
        have h1 := sum_Ioi_le_erase (fun i j => coreG d hd a ha w ε (X i - X j)) hg0
        have h2 : lam * ∑ i, ∑ j ∈ Finset.Ioi i, coreG d hd a ha w ε (X i - X j) ≤
            lam * ((m : ℝ) ^ 2 * A + A * (CT * Q)) :=
          mul_le_mul_of_nonneg_left (h1.trans hE) hlam
        have e : lam * ((m : ℝ) ^ 2 * A + A * (CT * Q)) =
            A * (lam * (m : ℝ) ^ 2) + A * CT * (mcTheta d α m lam ε X + lam * (m : ℝ) ^ 2) := by
          rw [← hlamQ]; ring
        have h5 : A * CT * mcTheta d α m lam ε X ≤ Cc * mcTheta d α m lam ε X :=
          mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left (by linarith) hA0) hcc1) hΘ
        have h6 : (A + A * CT) * (lam * (m : ℝ) ^ 2) ≤ Cc * (lam * (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_trans (le_of_eq (by ring)) hcc1) hY
        nlinarith [h2, e, h5, h6]
      · have h1 : ∑ i, mcRow d hd a ha w ε m lam X i ^ p ≤
            (lam * m) ^ (p - 1) * (lam * (A ^ p * (CT * Q))) := by
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [hrowdef])) ?_
          refine hrow.trans (mul_le_mul_of_nonneg_left ?_ hR)
          exact mul_le_mul_of_nonneg_left hP hlam
        have h2 : (lam * m) ^ (p - 1) * (lam * (A ^ p * (CT * Q))) =
            (A ^ p * CT) * ((lam * m) ^ (p - 1) * (mcTheta d α m lam ε X + lam * (m : ℝ) ^ 2)) := by
          rw [← hlamQ]; ring
        rw [h2] at h1
        refine h1.trans ?_
        calc (A ^ p * CT) * ((lam * m) ^ (p - 1) * (mcTheta d α m lam ε X + lam * (m : ℝ) ^ 2))
            ≤ Cc * ((lam * m) ^ (p - 1) * (mcTheta d α m lam ε X + lam * (m : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hcc2 (mul_nonneg hR (add_nonneg hΘ hY))
          _ = _ := by ring

end
end UniformLSI.Lib.MobCurv
