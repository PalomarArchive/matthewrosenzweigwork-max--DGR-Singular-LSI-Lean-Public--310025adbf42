module

public import Mathlib
public import UniformLSI.Lib.Sparse.Bound

/-!
# Summing the annulus terms over labels; the restricted inner integral
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Calculus UniformLSI.Lib.Mobile UniformLSI.Lib.PosSplit
  UniformLSI.Lib.GlobalPI UniformLSI.Lib.ReplGap UniformLSI.Lib.Replace

noncomputable section

variable {d N : ℕ} {G : Torus d → ℝ} {β qp : ℝ} {q : Fin N → Torus d → ℝ}

theorem integral_gradSq_eq (hs : Std G β q qp) {f : Config d N → ℝ} (hf : IsSmoothTest f) :
    ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q =
      ∑ i, ∫ X, blk (labeledGradient f hf X) i ∂repLaw G β q := by
  have := hs.isProb
  simp_rw [norm_sq_eq_sum_blk]
  exact integral_finsetSum _ fun i _ => (bm_blk_labeledGradient hf i).integrable

theorem integral_gradSq_nonneg {f : Config d N → ℝ} (hf : IsSmoothTest f) :
    0 ≤ ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q :=
  integral_nonneg fun _ => sq_nonneg _

theorem sum_T3f_le (hs : Std G β q qp) {f : Config d N → ℝ} (hf : IsSmoothTest f) (b : ℕ)
    {L : ℝ} (hL : 0 < L) (K : Finset ℕ) :
    ∑ i, ∫ X, T3f f hf i b L K X ∂repLaw G β q ≤
      2 * b * L ^ 2 * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q := by
  have := hs.isProb
  rw [← integral_finsetSum _ fun i _ => (bm_T3f hf i b L K).integrable, ← integral_const_mul]
  refine integral_mono (BM.sum _ fun i _ => bm_T3f hf i b L K).integrable
    ((bm_gradSq hf).const_mul _).integrable fun X => ?_
  have h := sum_suppI_swap_le X b hL K (fun j => blk (labeledGradient f hf X) j)
    fun j => blk_nonneg _ _
  rw [norm_sq_eq_sum_blk]
  exact h

theorem sum_jumpInner_eq {f : Config d N → ℝ} :
    ∑ i, ∫ X, jumpInner G β q f i X ∂repLaw G β q = jumpForm G β q (fun _ _ => 1) f := by
  rw [jumpForm_eq]
  simp

/-- All dyadic annulus terms, summed over labels. -/
theorem main_sum_le (hs : Std G β q qp) {c0 : ℝ}
    (hZ : ∀ X i, Real.exp (-c0) ≤ siteZ G β q X i) {Bp : ℝ} (hβB : β ≤ Bp)
    {f : Config d N → ℝ} (hf : IsSmoothTest f) (b : ℕ) {L : ℝ} (hL : 0 < L) (hL2 : L ≤ 1 / 2)
    (K : Finset ℕ) {Cp CA : ℝ} (hCp : 0 ≤ Cp) (hCA : 0 ≤ CA) (hBp : 0 ≤ Bp)
    (hPA : ∀ i, ∀ k ∈ K, ∀ j (hij : i ≠ j), β / N * dyad L k ^ (-(d : ℝ)) *
        ∫ X, (pairAnnulus i j (dyad L k)).indicator
          (fun X => ∫ Y, testV f i j b (dyad L k) X Y ^ 2 ∂siteCond G β q X i) X
            ∂repLaw G β q ≤
      CA * ∫ X, ∫ Y, (pairGradSq (testV f i j b (dyad L k)) i j
        (isSmoothTest_testV (dyad_pos hL k) hf hij) X Y +
        β * testV f i j b (dyad L k) X Y ^ 2) ∂siteCond G β q X i ∂repLaw G β q) :
    ∑ i, ∫ X, mTerm (β / N) Cp (((d : ℝ) - 2) / 2) L b K i X * jumpInner G β q f i X
        ∂repLaw G β q ≤
      Cp * (CA * (Kt d + Bp)) * (3 * b * jumpForm G β q (fun _ _ => 1) f +
        5 * b * L ^ 2 * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q +
        N * (Real.exp c0 * (qp * 6 ^ d * ∑ k ∈ K, dyad L k ^ (d + 2))) *
          ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q) := by
  have hK0 : 0 ≤ Cp * (CA * (Kt d + Bp)) := mul_nonneg hCp (mul_nonneg hCA
    (add_nonneg Kt_pos.le hBp))
  set E := ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q
  set c4 := Real.exp c0 * (qp * 6 ^ d * ∑ k ∈ K, dyad L k ^ (d + 2))
  have h1 : ∀ i, ∫ X, mTerm (β / N) Cp (((d : ℝ) - 2) / 2) L b K i X *
      jumpInner G β q f i X ∂repLaw G β q ≤
      Cp * (CA * (Kt d + Bp)) * (3 * b * ∫ X, jumpInner G β q f i X ∂repLaw G β q +
        3 * b * L ^ 2 * ∫ X, blk (labeledGradient f hf X) i ∂repLaw G β q +
        ∫ X, T3f f hf i b L K X ∂repLaw G β q + c4 * E) := fun i =>
    (mTerm_int_le hs hβB hf b hL hL2 K hCp hCA i (hPA i)).trans
      (mul_le_mul_of_nonneg_left (SI_cost_le hs (fun X => hZ X i) hf b hL K) hK0)
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_jumpInner_eq, ← integral_gradSq_eq hs hf, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h3 := sum_T3f_le hs hf b hL K
  have hE := integral_gradSq_nonneg (G := G) (β := β) (q := q) hf
  nlinarith

end

end UniformLSI.Lib.Sparse
