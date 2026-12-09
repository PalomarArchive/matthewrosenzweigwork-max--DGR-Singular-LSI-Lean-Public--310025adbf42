module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.SiteFisher
public import UniformLSI.Lib.SelSeeds.Combine

/-!
# The seed bounds for a general smooth kernel

The one-site bounds (`mass_mean`, `fisher_mean`, `fisher_cent`) and the one-site Poincaré
inequality, summed with `seed_sum_le`, and `∑_i λ m_i ≤ β M₀`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.Seeds UniformLSI.Lib.ReplGap
  UniformLSI.Lib.GlobalPI

noncomputable section

section Finish

variable {d N : ℕ}

theorem isSmoothTest_subConst {u : Config d N → ℝ} (hu : IsSmoothTest u) (c : ℝ) :
    IsSmoothTest (fun X => u X - c) := by
  unfold IsSmoothTest at hu ⊢
  exact ContDiff.sub (f := u ∘ coverProj) hu contDiff_const

theorem labeledGradient_subConst {u : Config d N → ℝ} (hu : IsSmoothTest u) (c : ℝ)
    (X : Config d N) :
    labeledGradient (fun X => u X - c) (isSmoothTest_subConst hu c) X =
      labeledGradient u hu X := by
  unfold labeledGradient
  show gradient (fun y => (u ∘ coverProj) y - c) _ = _
  unfold gradient
  rw [fderiv_sub_const]

theorem card_erase_mul_le {β : ℝ} (hβ : 0 ≤ β) (i : Fin N) :
    ((Finset.univ.erase i).card : ℝ) * (β / N) ≤ β := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  have hc : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  calc _ ≤ (N : ℝ) * (β / N) := mul_le_mul_of_nonneg_right hc (div_nonneg hβ hN.le)
    _ = β := by field_simp

variable {G : Torus d → ℝ}

theorem bm_card_marked (hGm : Measurable G) (c lam : ℝ) (k : ℕ) (T₀ : ℝ) (i : Fin N) :
    BM (fun X : Config d N => c * (lam * (marked G lam k T₀ X i).card)) := by
  refine ⟨measurable_const.mul (measurable_const.mul (measurable_card_marked hGm lam k T₀ i)),
    |c| * (|lam| * N), fun X => ?_⟩
  have h1 : ((marked G lam k T₀ X i).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  rw [abs_mul, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (abs_nonneg _)

theorem bm_bigRows (hGm : Measurable G) (lam : ℝ) (k : ℕ) (T₀ : ℝ) :
    BM (fun X : Config d N => (bigRows G lam k T₀ X : ℝ)) := by
  refine ⟨measurable_bigRows hGm lam k T₀, N, fun X => ?_⟩
  rw [Nat.abs_cast]
  exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

theorem sum_card_marked_le (hG0 : ∀ x, 0 ≤ G x) {D : ℝ} (hD : Doubling G D) {β : ℝ}
    (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) {T T₀ : ℝ} (hT : 1 ≤ T) (hT₀ : 0 ≤ T₀)
    (hTT₀ : T₀ < T / D) (X : Config d N) :
    ∑ i, β / N * ((marked G (β / N) k T₀ X i).card : ℝ) ≤
      β * (bigRows G (β / N) k T₀ X : ℝ) := by
  have hlam : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg _)
  have h : ∀ i, ((marked G (β / N) k T₀ X i).card : ℝ) ≤ bigRows G (β / N) k T₀ X := fun i => by
    have := (hs_mark_geometry hG0 hD hlam hk hT hT₀ hTT₀ X i (X i)).1
    rw [Function.update_eq_self] at this
    exact_mod_cast this
  calc ∑ i, β / N * ((marked G (β / N) k T₀ X i).card : ℝ)
      ≤ ∑ _i : Fin N, β / N * (bigRows G (β / N) k T₀ X : ℝ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) hlam
    _ ≤ β * bigRows G (β / N) k T₀ X := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos N with hN | hN
        · subst hN
          simp only [Nat.cast_zero, zero_mul]
          exact mul_nonneg hβ (Nat.cast_nonneg _)
        · have hN' : (N : ℝ) ≠ 0 := by positivity
          have e : (N : ℝ) * (β / N) = β := by field_simp
          rw [← mul_assoc, e]

variable {θ : ℝ → ℝ} {Cθ : ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ} {qp : ℝ}

/-- Summation of the one-site bounds. -/
theorem seed_finish (hs : Std G β q qp) {D : ℝ} (hD : Doubling G D) {k : ℕ} (hk : 1 ≤ k)
    {T T₀ : ℝ} (hT : 1 ≤ T) (hT₀ : 0 ≤ T₀) (hTT₀ : T₀ < T / D)
    {f : Config d N → ℝ} (hf : IsSmoothTest f) {w : Fin N → Config d N → ℝ}
    (hw : ∀ i, BM (w i)) (hw0 : ∀ i X, 0 ≤ w i X) {A c : ℝ} (hc : 0 ≤ c)
    (hcent : ∀ i X, ∫ Y, w i (Function.update X i (Y 0)) *
        (f (Function.update X i (Y 0)) -
          ∫ Y', f (Function.update X i (Y' 0)) ∂siteCond G β q X i) ^ 2 ∂siteCond G β q X i ≤
      A * ∫ Y, blk (labeledGradient f hf (Function.update X i (Y 0))) i ∂siteCond G β q X i)
    (hmean : ∀ i X, ∫ Y, w i (Function.update X i (Y 0)) ∂siteCond G β q X i ≤
      c * (β / N * (marked G (β / N) k T₀ X i).card)) :
    ∫ X, f X ^ 2 * ∑ i, w i X ∂repLaw G β q ≤
      2 * A * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q +
        2 * c * β * ∫ X, (bigRows G (β / N) k T₀ X : ℝ) * f X ^ 2 ∂repLaw G β q := by
  have := hs.isProb
  have hGm := hs.gm
  have h := seed_sum_le hs hf hw hw0
    (E := fun i X => c * (β / N * (marked G (β / N) k T₀ X i).card))
    (fun i => bm_card_marked hGm c _ k T₀ i) (fun i X z => by simp only [marked_update])
    hcent hmean
  refine h.trans (add_le_add le_rfl ?_)
  have hfB : BM f := ⟨measurable_of_isSmoothTest hf, exists_bound_of_isSmoothTest hf⟩
  have hi1 : Integrable (fun X => (∑ i, c * (β / N * (marked G (β / N) k T₀ X i).card)) *
      f X ^ 2) (repLaw G β q) :=
    ((BM.sum _ fun i _ => bm_card_marked hGm c _ k T₀ i).mul (hfB.pow 2)).integrable
  have hi2 : Integrable (fun X => c * β * ((bigRows G (β / N) k T₀ X : ℝ) * f X ^ 2))
      (repLaw G β q) :=
    (((bm_bigRows hGm _ k T₀).mul (hfB.pow 2)).const_mul (c * β)).integrable
  calc 2 * ∫ X, (∑ i, c * (β / N * (marked G (β / N) k T₀ X i).card)) * f X ^ 2
        ∂repLaw G β q
      ≤ 2 * ∫ X, c * β * ((bigRows G (β / N) k T₀ X : ℝ) * f X ^ 2) ∂repLaw G β q := by
        refine mul_le_mul_of_nonneg_left (integral_mono hi1 hi2 fun X => ?_) (by norm_num)
        have hsum := sum_card_marked_le hs.g0 hD hs.β0 hk hT hT₀ hTT₀ X
        simp only
        rw [← Finset.mul_sum]
        calc (c * ∑ i, β / N * ((marked G (β / N) k T₀ X i).card : ℝ)) * f X ^ 2
            ≤ (c * (β * bigRows G (β / N) k T₀ X)) * f X ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hc) (sq_nonneg _)
          _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; ring

/-- Centred bound for a weight in `[0, 1]`. -/
theorem cent_of_le_one (hs : Std G β q qp) {Cc : ℝ} {f : Config d N → ℝ} (hf : IsSmoothTest f)
    (X : Config d N) (i : Fin N)
    (hvar : siteVar G β q f X i ≤ Cc * siteOp G β q i (fun Z => blk (labeledGradient f hf Z) i) X)
    {w : Config d N → ℝ} (hw0 : ∀ X, 0 ≤ w X) (hw1 : ∀ X, w X ≤ 1) :
    ∫ Y, w (Function.update X i (Y 0)) *
        (f (Function.update X i (Y 0)) -
          ∫ Y', f (Function.update X i (Y' 0)) ∂siteCond G β q X i) ^ 2 ∂siteCond G β q X i ≤
      Cc * ∫ Y, blk (labeledGradient f hf (Function.update X i (Y 0))) i ∂siteCond G β q X i := by
  have hfB : BM f := ⟨measurable_of_isSmoothTest hf, exists_bound_of_isSmoothTest hf⟩
  set c := ∫ Y', f (Function.update X i (Y' 0)) ∂siteCond G β q X i with hc
  have hub : BM (fun z => (f (Function.update X i z) - c) ^ 2) :=
    ((hfB.comp (measurable_update X)).sub (BM.const c)).pow 2
  have hle : siteVar G β q f X i =
      (∫ z, siteWeight G β q X i z * (f (Function.update X i z) - c) ^ 2 ∂torusHaar d) /
        siteZ G β q X i := by
    unfold siteVar
    rw [← hc, integral_siteCond hs X i (fun z => (f (Function.update X i z) - c) ^ 2)]
  have hop : siteOp G β q i (fun Z => blk (labeledGradient f hf Z) i) X =
      ∫ Y, blk (labeledGradient f hf (Function.update X i (Y 0))) i ∂siteCond G β q X i :=
    (integral_siteCond hs X i (fun z => blk (labeledGradient f hf (Function.update X i z)) i)).symm
  rw [← hop]
  refine le_trans ?_ hvar
  rw [hle, integral_siteCond hs X i (fun z => w (Function.update X i z) *
    (f (Function.update X i z) - c) ^ 2)]
  refine div_le_div_of_nonneg_right ?_ (hs.siteZ_pos X i).le
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg
    (siteWeight_nonneg hs.q0 X i z) (mul_nonneg (hw0 _) (sq_nonneg _)))
    ((hs.bm_w X i).mul hub).integrable (Eventually.of_forall fun z => ?_)
  simp only
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (hw1 _))
    (siteWeight_nonneg hs.q0 X i z)

end Finish

end

end UniformLSI.Lib.SelSeeds

end
