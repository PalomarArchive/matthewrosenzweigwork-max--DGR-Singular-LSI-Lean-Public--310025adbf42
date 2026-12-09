module

public import Mathlib
public import UniformLSI.Lib.Sparse.Test

/-!
# Bounds for the test of `prop:sparse-jumps`

The fibre gradient and the square of the test, each bounded by the cutoff-support indicator
times the local costs; measurability and boundedness.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.PosSplit
  UniformLSI.Lib.UpperLap UniformLSI.Lib.GlobalPI UniformLSI.Lib.ReplGap

noncomputable section

variable {d N : ℕ}

/-- The constant of the gradient bound. -/
def Kt (d : ℕ) : ℝ := 162 * C1 d ^ 2 + 4

theorem Kt_pos : 0 < Kt d := by unfold Kt; positivity

theorem measurableSet_card_ge (i j : Fin N) (b : ℕ) (ρ : ℝ) :
    MeasurableSet {p : Config d N × Torus d | b ≤ (nearSet p.1 i j p.2 ρ).card} := by
  classical
  have e : {p : Config d N × Torus d | b ≤ (nearSet p.1 i j p.2 ρ).card} =
      ⋃ T ∈ (pairO i j).powersetCard b, ⋂ k ∈ T,
        {p : Config d N × Torus d | torusDist (p.2 - p.1 k) < ρ} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    exact card_nearSet_ge_iff p.1 i j p.2 _ b
  rw [e]
  refine Finset.measurableSet_biUnion _ fun T _ => Finset.measurableSet_biInter _ fun k _ => ?_
  exact measurableSet_lt (measurable_torusDist.comp
    (measurable_snd.sub ((measurable_pi_apply k).comp measurable_fst))) measurable_const

theorem measurableSet_supp (i j : Fin N) (b : ℕ) (ℓ : ℝ) :
    MeasurableSet {X : Config d N | supp X i j b ℓ} := by
  have hc : Measurable fun X : Config d N => torusDist (X i - X j) :=
    measurable_torusDist.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have h3 : MeasurableSet {X : Config d N | (nearSet X i j (X i) (9 * ℓ)).card < b} := by
    have := (measurableSet_card_ge (d := d) i j b (9 * ℓ)).compl.preimage
      (f := fun X : Config d N => (X, X i)) (measurable_id.prodMk (measurable_pi_apply i))
    convert this using 1
    ext X
    simp
  exact (measurableSet_le measurable_const hc).inter
    ((measurableSet_le hc measurable_const).inter h3)

open Classical in
/-- The support indicator. -/
def suppI (X : Config d N) (i j : Fin N) (b : ℕ) (ℓ : ℝ) : ℝ := if supp X i j b ℓ then 1 else 0

theorem suppI_nonneg (X : Config d N) (i j : Fin N) (b : ℕ) (ℓ : ℝ) : 0 ≤ suppI X i j b ℓ := by
  unfold suppI; split_ifs <;> norm_num

theorem suppI_le_one (X : Config d N) (i j : Fin N) (b : ℕ) (ℓ : ℝ) : suppI X i j b ℓ ≤ 1 := by
  unfold suppI; split_ifs <;> norm_num

theorem measurable_suppI (i j : Fin N) (b : ℕ) (ℓ : ℝ) :
    Measurable fun X : Config d N => suppI X i j b ℓ := by
  classical
  unfold suppI
  exact Measurable.ite (measurableSet_supp i j b ℓ) measurable_const measurable_const

/-- The local cost `g² + ℓ² (|∇_i f(X)|² + |∇_j f(X)|² + |∇_j f(Y)|²)`. -/
def costL (f : Config d N → ℝ) (hf : IsSmoothTest f) (i j : Fin N) (ℓ : ℝ) (X : Config d N)
    (z : Torus d) : ℝ :=
  (f X - f (Function.update X i z)) ^ 2 + ℓ ^ 2 * (blk (labeledGradient f hf X) i +
    blk (labeledGradient f hf X) j + blk (labeledGradient f hf (Function.update X i z)) j)

theorem costL_nonneg (f : Config d N → ℝ) (hf : IsSmoothTest f) (i j : Fin N) (ℓ : ℝ)
    (X : Config d N) (z : Torus d) : 0 ≤ costL f hf i j ℓ X z := by
  unfold costL
  have := blk_nonneg (labeledGradient f hf X) i
  have := blk_nonneg (labeledGradient f hf X) j
  have := blk_nonneg (labeledGradient f hf (Function.update X i z)) j
  positivity

variable {f : Config d N → ℝ} {i j : Fin N} {b : ℕ} {ℓ : ℝ}

theorem pairGradSq_testV_le (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 1 / 2) (hf : IsSmoothTest f) (hij : i ≠ j)
    (X : Config d N) (Y : Config d 1) :
    pairGradSq (testV f i j b ℓ) i j (isSmoothTest_testV hℓ hf hij) X Y ≤
      suppI X i j b ℓ * (Kt d * costL f hf i j ℓ X (Y 0)) := by
  classical
  unfold pairGradSq
  rw [labeledGradient_congr (funext fun u => testV_pairUpd hij X u Y) _
    (isSmoothTest_fibF hℓ hf X i j b (Y 0))]
  have h := norm_grad_fibF_le (b := b) hℓ hℓ2 hf hij X (Y 0)
  unfold suppI
  by_cases hs : supp X i j b ℓ
  · rw [ite_pos' hs, one_mul] at h ⊢
    set a := 9 * C1 d * |f X - f (Function.update X i (Y 0))| with ha
    set s1 := Real.sqrt (blk (labeledGradient f hf X) i + blk (labeledGradient f hf X) j)
    set s2 := Real.sqrt (blk (labeledGradient f hf (Function.update X i (Y 0))) j)
    have hs1 : s1 ^ 2 = blk (labeledGradient f hf X) i + blk (labeledGradient f hf X) j :=
      Real.sq_sqrt (add_nonneg (blk_nonneg _ _) (blk_nonneg _ _))
    have hs2 : s2 ^ 2 = blk (labeledGradient f hf (Function.update X i (Y 0))) j :=
      Real.sq_sqrt (blk_nonneg _ _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have k1 : (a + ℓ * (s1 + s2)) ^ 2 ≤ 2 * a ^ 2 + 4 * ℓ ^ 2 * (s1 ^ 2 + s2 ^ 2) := by
      nlinarith [sq_nonneg (a - ℓ * (s1 + s2)), sq_nonneg (ℓ * (s1 - s2))]
    have ha2 : a ^ 2 = 81 * C1 d ^ 2 * (f X - f (Function.update X i (Y 0))) ^ 2 := by
      rw [ha, mul_pow, mul_pow, sq_abs]; ring
    refine h2.trans (k1.trans ?_)
    rw [ha2, hs1, hs2]
    unfold costL Kt
    have hg := sq_nonneg (f X - f (Function.update X i (Y 0)))
    have hb := add_nonneg (add_nonneg (blk_nonneg (labeledGradient f hf X) i)
      (blk_nonneg (labeledGradient f hf X) j))
      (blk_nonneg (labeledGradient f hf (Function.update X i (Y 0))) j)
    have hC := sq_nonneg (C1 d)
    have hl := sq_nonneg ℓ
    nlinarith [mul_nonneg hC hg, mul_nonneg hl hb, mul_nonneg hC (mul_nonneg hl hb)]
  · rw [ite_neg' hs, zero_mul] at h ⊢
    have : ‖labeledGradient (fibF f X i j b ℓ (Y 0)) (isSmoothTest_fibF hℓ hf X i j b (Y 0))
        ![X i, X j]‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [this]; norm_num

theorem testV_sq_le (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 1 / 2) (X : Config d N) (Y : Config d 1) :
    testV f i j b ℓ X Y ^ 2 ≤
      suppI X i j b ℓ * (ℓ ^ 2 * (f X - f (Function.update X i (Y 0))) ^ 2) := by
  classical
  unfold testV suppI
  have hA0 := chiR_nonneg (d := d) hℓ (X i - X j)
  have hA1 := chiR_le_one (d := d) hℓ (X i - X j)
  have hP0 := psiF_nonneg hℓ X i j b (X i)
  have hP1 := psiF_le_one hℓ X i j b (X i)
  by_cases hs : supp X i j b ℓ
  · rw [ite_pos' hs, one_mul]
    have h1 : (chiR ℓ (X i - X j) * psiF X i j b ℓ (X i)) ^ 2 ≤ 1 := by
      have : chiR ℓ (X i - X j) * psiF X i j b ℓ (X i) ≤ 1 :=
        (mul_le_mul hA1 hP1 hP0 zero_le_one).trans (by norm_num)
      have h0 := mul_nonneg hA0 hP0
      nlinarith
    have e : (ℓ * chiR ℓ (X i - X j) * psiF X i j b ℓ (X i) *
        (f X - f (Function.update X i (Y 0)))) ^ 2 =
        (chiR ℓ (X i - X j) * psiF X i j b ℓ (X i)) ^ 2 *
          (ℓ ^ 2 * (f X - f (Function.update X i (Y 0))) ^ 2) := by ring
    rw [e]
    exact mul_le_of_le_one_left (by positivity) h1
  · rw [ite_neg' hs, zero_mul]
    simp only [supp, not_and_or, not_le] at hs
    have hz : chiR ℓ (X i - X j) * psiF X i j b ℓ (X i) = 0 := by
      rcases hs with h | h | h
      · rw [chiR_eq_zero hℓ (by linarith) (Or.inl h), zero_mul]
      · rw [chiR_eq_zero hℓ (by linarith) (Or.inr (by linarith)), zero_mul]
      · rw [psiF_eq_zero_near hℓ hℓ2 X i j b h (by
          rw [sub_self, show torusDist (0 : Torus d) = 0 by simp [torusDist]]; positivity),
          mul_zero]
    rw [show ℓ * chiR ℓ (X i - X j) * psiF X i j b ℓ (X i) *
        (f X - f (Function.update X i (Y 0))) =
        ℓ * (chiR ℓ (X i - X j) * psiF X i j b ℓ (X i)) *
          (f X - f (Function.update X i (Y 0))) by ring, hz]
    norm_num

theorem testV_sq_ann (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 2) {X : Config d N} (hX : X ∈ pairAnnulus i j ℓ)
    (Y : Config d 1) :
    testV f i j b ℓ X Y ^ 2 =
      ℓ ^ 2 * (psiF X i j b ℓ (X i) ^ 2 * (f X - f (Function.update X i (Y 0))) ^ 2) := by
  unfold testV
  rw [chiR_eq_one hℓ hℓ2 hX.1 hX.2]
  ring

theorem measurable_testV (hf : IsSmoothTest f) (i j : Fin N) (b : ℕ) (ℓ : ℝ) :
    Measurable (Function.uncurry (testV f i j b ℓ)) := by
  classical
  have hfm := (SmoothTransfer.bm_of_isSmoothTest hf).1
  have h1 : Measurable fun p : Config d N × Config d 1 => chiR ℓ (p.1 i - p.1 j) :=
    (measurable_chiR ℓ).comp (((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply j).comp measurable_fst))
  have h2 : Measurable fun p : Config d N × Config d 1 => psiF p.1 i j b ℓ (p.1 i) :=
    (measurable_psiC i j b ℓ).comp measurable_fst
  have h3 : Measurable fun p : Config d N × Config d 1 =>
      f p.1 - f (Function.update p.1 i (p.2 0)) :=
    (hfm.comp measurable_fst).sub (hfm.comp (measurable_update' (a := i) |>.comp
      (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))))
  exact ((measurable_const.mul h1).mul h2).mul h3

theorem bdd_testV (hℓ : 0 < ℓ) (hf : IsSmoothTest f) (i j : Fin N) (b : ℕ) :
    ∃ M : ℝ, ∀ X Y, |testV f i j b ℓ X Y| ≤ M := by
  obtain ⟨Mf, hMf⟩ := (SmoothTransfer.bm_of_isSmoothTest hf).2
  refine ⟨ℓ * (Mf + Mf), fun X Y => ?_⟩
  unfold testV
  have hA0 := chiR_nonneg (d := d) hℓ (X i - X j)
  have hA1 := chiR_le_one (d := d) hℓ (X i - X j)
  have hP0 := psiF_nonneg hℓ X i j b (X i)
  have hP1 := psiF_le_one hℓ X i j b (X i)
  have hg : |f X - f (Function.update X i (Y 0))| ≤ Mf + Mf :=
    (abs_sub _ _).trans (add_le_add (hMf _) (hMf _))
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hℓ, abs_of_nonneg hA0, abs_of_nonneg hP0]
  calc ℓ * chiR ℓ (X i - X j) * psiF X i j b ℓ (X i) * |f X - f (Function.update X i (Y 0))|
      ≤ ℓ * 1 * 1 * (Mf + Mf) := by gcongr
    _ = _ := by ring

theorem bdd_pairGradSq_testV (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 1 / 2) (hf : IsSmoothTest f) (hij : i ≠ j) :
    ∃ M : ℝ, ∀ X Y, pairGradSq (testV f i j b ℓ) i j (isSmoothTest_testV hℓ hf hij) X Y ≤ M := by
  obtain ⟨Mf, hMf⟩ := (SmoothTransfer.bm_of_isSmoothTest hf).2
  obtain ⟨Mi, -, hMi⟩ := (bm_blk_labeledGradient hf i).exists_bound
  obtain ⟨Mj, -, hMj⟩ := (bm_blk_labeledGradient hf j).exists_bound
  refine ⟨Kt d * ((Mf + Mf) ^ 2 + ℓ ^ 2 * (Mi + Mj + Mj)), fun X Y => ?_⟩
  refine (pairGradSq_testV_le hℓ hℓ2 hf hij X Y).trans ?_
  have hc := costL_nonneg f hf i j ℓ X (Y 0)
  have hK := Kt_pos (d := d)
  refine (mul_le_of_le_one_left (by positivity) (suppI_le_one X i j b ℓ)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  unfold costL
  have hg : |f X - f (Function.update X i (Y 0))| ≤ Mf + Mf :=
    (abs_sub _ _).trans (add_le_add (hMf _) (hMf _))
  have hg2 : (f X - f (Function.update X i (Y 0))) ^ 2 ≤ (Mf + Mf) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
  have b1 := (le_abs_self _).trans (hMi X)
  have b2 := (le_abs_self _).trans (hMj X)
  have b3 := (le_abs_self _).trans (hMj (Function.update X i (Y 0)))
  have hl := sq_nonneg ℓ
  have : ℓ ^ 2 * (blk (labeledGradient f hf X) i + blk (labeledGradient f hf X) j +
      blk (labeledGradient f hf (Function.update X i (Y 0))) j) ≤ ℓ ^ 2 * (Mi + Mj + Mj) :=
    mul_le_mul_of_nonneg_left (by linarith) hl
  linarith

end

end UniformLSI.Lib.Sparse
