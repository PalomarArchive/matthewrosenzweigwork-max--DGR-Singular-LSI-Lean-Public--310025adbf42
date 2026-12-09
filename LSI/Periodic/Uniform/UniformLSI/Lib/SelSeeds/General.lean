module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.Finish

/-!
# The seed bounds for a general smooth kernel with explicit constants

`seeds_mass_general` and `seeds_fisher_general`: under the standing hypotheses, a pointwise
Laplacian bound `ΔG ≤ K`, the one-site Poincaré inequality with constant `Cc` and a lower bound
`Zlow` on the site normalisations.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.Seeds UniformLSI.Lib.ReplGap
  UniformLSI.Lib.GlobalPI

noncomputable section

section General

variable {d N : ℕ} {G : Torus d → ℝ} {θ : ℝ → ℝ} {Cθ : ℝ} {β : ℝ}
  {q : Fin N → Torus d → ℝ} {qp : ℝ}

/-- **Mass part** for a general kernel. -/
theorem seeds_mass_general (hs : Std G β q qp) (hθ : IsSelCutoff θ Cθ) {D : ℝ}
    (hD : Doubling G D) {k : ℕ} (hk : 1 ≤ k) {T T₀ L : ℝ} (hT : 1 ≤ T) (hT₀ : 0 ≤ T₀)
    (hTT₀ : T₀ < T / D) (hA₀ : 0 < T - D * T₀) {Cc : ℝ}
    {f : Config d N → ℝ} (hf : IsSmoothTest f)
    (hvar : ∀ X i, siteVar G β q f X i ≤
      Cc * siteOp G β q i (fun Z => blk (labeledGradient f hf Z) i) X)
    {Zlow : ℝ} (hZ0 : 0 < Zlow) (hZ : ∀ X i, Zlow ≤ siteZ G β q X i) (hqp : 0 ≤ qp) :
    ∫ X, f X ^ 2 * ∑ i, seedProb θ G (β / N) L T k X i ∂repLaw G β q ≤
      2 * Cc * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q +
        2 * (qp * (∫ x, G x ∂torusHaar d) / Zlow * Real.exp (-(T / 2)) / (T - D * T₀)) * β *
          ∫ X, (bigRows G (β / N) k T₀ X : ℝ) * f X ^ 2 ∂repLaw G β q := by
  have hT0 : 0 < T := by linarith
  have hlam : 0 ≤ β / N := div_nonneg hs.β0 (Nat.cast_nonneg _)
  have hM0 : 0 ≤ ∫ x, G x ∂torusHaar d := integral_nonneg hs.g0
  set M := ∫ x, G x ∂torusHaar d with hM
  have hw : ∀ i, BM (fun X : Config d N => seedProb θ G (β / N) L T k X i) := fun i =>
    ⟨measurable_seedProb hs.gm hθ.differentiable.continuous _ L hT0 k i, 1, fun X => by
      simp only; unfold seedProb; rw [abs_of_nonneg (hθ.nonneg _)]; exact hθ.le_one _⟩
  refine seed_finish hs hD hk hT hT₀ hTT₀ hf (w := fun i X => seedProb θ G (β / N) L T k X i) hw
    (fun i X => hθ.nonneg _) ?_ (fun i X => cent_of_le_one hs hf X i (hvar X i)
      (w := fun X => seedProb θ G (β / N) L T k X i) (fun X => hθ.nonneg _)
      (fun X => hθ.le_one _)) fun i X => ?_
  · positivity
  · have hqp : 0 ≤ qp := (hs.q0 i 0).trans (hs.qle i 0)
    refine (mass_mean hs hθ hD hk hT hT₀ hTT₀ hA₀ X i).trans ?_
    rw [← hM]
    set m : ℝ := ((marked G (β / N) k T₀ X i).card : ℝ) with hm
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hn : 0 ≤ qp * Real.exp (-T) * (β / N * m * M) / (T - D * T₀) := by positivity
    refine (div_le_div_of_nonneg_left hn hZ0 (hZ X i)).trans ?_
    have hc : 0 ≤ qp * M / Zlow / (T - D * T₀) * (β / N * m) := by positivity
    calc qp * Real.exp (-T) * (β / N * m * M) / (T - D * T₀) / Zlow
        = qp * M / Zlow / (T - D * T₀) * (β / N * m) * Real.exp (-T) := by ring
      _ ≤ qp * M / Zlow / (T - D * T₀) * (β / N * m) * Real.exp (-(T / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hc
      _ = _ := by ring

/-- **Fisher part** for a general kernel. -/
theorem seeds_fisher_general (hG1 : IsSmoothTest (fun Y : Config d 1 => G (Y 0)))
    (hs : Std G β q qp) (hθ : IsSelCutoff θ Cθ) {qlo : ℝ} (hqlo : 0 < qlo)
    (hqb : ∀ i z, qlo ≤ q i z) {D : ℝ}
    (hD : Doubling G D) {k : ℕ} (hk : 1 ≤ k) {T T₀ L : ℝ} (hT : 1 ≤ T) (hT₀ : 0 ≤ T₀)
    (hTT₀ : T₀ < T / D) (hA₀ : 0 < T - D * T₀) (hL : 2 * T ≤ L) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (x : Torus d) (Y : Config d 1), covLap (fun Y : Config d 1 => G (Y 0 - x)) Y ≤ K)
    {B : ℝ} (hβB : β ≤ B) {Cc : ℝ}
    {f : Config d N → ℝ} (hf : IsSmoothTest f)
    (hvar : ∀ X i, siteVar G β q f X i ≤
      Cc * siteOp G β q i (fun Z => blk (labeledGradient f hf Z) i) X)
    {Zlow : ℝ} (hZ0 : 0 < Zlow) (hZ : ∀ X i, Zlow ≤ siteZ G β q X i) (hqp : 0 ≤ qp) :
    ∫ X, f X ^ 2 * ∑ i, fisherW θ G (β / N) L T k X i ∂repLaw G β q ≤
      2 * (fisherC Cθ * (2 * (qp / qlo) + 2 * (qp / qlo) * (B * K / 2 + B * K) * Cc)) *
          ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂repLaw G β q +
        2 * (fisherC Cθ * qp * (K + 2 * B * K * ∫ x, G x ∂torusHaar d) /
            (1 - Real.exp (-1)) ^ 2 / Zlow * Real.exp (-(T / 2)) / (T - D * T₀)) * β *
          ∫ X, (bigRows G (β / N) k T₀ X : ℝ) * f X ^ 2 ∂repLaw G β q := by
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hlam : 0 ≤ β / N := div_nonneg hs.β0 (Nat.cast_nonneg _)
  have hB0 : 0 ≤ B := hs.β0.trans hβB
  have hM0 : 0 ≤ ∫ x, G x ∂torusHaar d := integral_nonneg hs.g0
  set M := ∫ x, G x ∂torusHaar d with hM
  have hC1 := fisherC_pos Cθ
  have hc₀ : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0); linarith
  have hw : ∀ i, BM (fun X : Config d N => fisherW θ G (β / N) L T k X i) := fun i =>
    bm_fisherW hG1 hs.g0 hs.gm hθ hlam hL0 hT0 k i
  -- the constants
  have hKF : ∀ i : Fin N,
      ((Finset.univ.erase i).card : ℝ) * (β / N * K / (2 * T)) ≤ B * K / 2 := fun i => by
    calc ((Finset.univ.erase i).card : ℝ) * (β / N * K / (2 * T))
        = (((Finset.univ.erase i).card : ℝ) * (β / N)) * (K / (2 * T)) := by ring
      _ ≤ B * (K / 2) :=
          mul_le_mul ((card_erase_mul_le hs.β0 i).trans hβB)
            (div_le_div_of_nonneg_left hK0 (by norm_num) (by linarith)) (by positivity) hB0
      _ = B * K / 2 := by ring
  have hcK : ∀ i : Fin N, β / N * (((Finset.univ.erase i).card : ℝ) * K) ≤ B * K := fun i => by
    calc β / N * (((Finset.univ.erase i).card : ℝ) * K)
        = (((Finset.univ.erase i).card : ℝ) * (β / N)) * K := by ring
      _ ≤ B * K := mul_le_mul_of_nonneg_right ((card_erase_mul_le hs.β0 i).trans hβB) hK0
  refine seed_finish hs hD hk hT hT₀ hTT₀ hf (w := fun i X => fisherW θ G (β / N) L T k X i) hw
    (fun i X => fisherW_nonneg hθ _ _ _ _ _ _) ?_ (fun i X => ?_) fun i X => ?_
  · positivity
  · -- the centred bound
    set c := ∫ Y', f (Function.update X i (Y' 0)) ∂siteCond G β q X i with hc
    have hu := isSmoothTest_subConst (isSmoothTest_slice hf X i) c
    have hKU : ∀ Y, covLap (fun Y : Config d 1 => sitePot G β X i (Y 0)) Y ≤ B * K := fun Y =>
      (covLap_sum_translate_le hG1 hlam hK _ X Y).trans (hcK i)
    have h := fisher_cent hG1 hs.g0 hs.gm hs hθ hqlo hqb hL0 hT0 hK0 k X i (fun j => hK (X j))
      (hKF i) hKU _ hu
    have hg : ∫ Y, ‖labeledGradient (fun Y => slice f X i Y - c) hu Y‖ ^ 2
        ∂siteCond G β q X i =
        ∫ Y, blk (labeledGradient f hf (Function.update X i (Y 0))) i ∂siteCond G β q X i :=
      integral_congr_ae (Eventually.of_forall fun Y => by
        simp only
        rw [labeledGradient_subConst (isSmoothTest_slice hf X i) c Y,
          norm_sq_labeledGradient_slice hf X i Y])
    have hV : ∫ Y, (slice f X i Y - c) ^ 2 ∂siteCond G β q X i ≤
        Cc * ∫ Y, blk (labeledGradient f hf (Function.update X i (Y 0))) i
          ∂siteCond G β q X i := by
      have hop : siteOp G β q i (fun Z => blk (labeledGradient f hf Z) i) X =
          ∫ Y, blk (labeledGradient f hf (Function.update X i (Y 0))) i ∂siteCond G β q X i :=
        (integral_siteCond hs X i
          (fun z => blk (labeledGradient f hf (Function.update X i z)) i)).symm
      rw [← hop]
      exact hvar X i
    rw [hg] at h
    set Ib := ∫ Y, blk (labeledGradient f hf (Function.update X i (Y 0))) i ∂siteCond G β q X i
    have hk' : 0 ≤ 2 * (qp / qlo) * (B * K / 2 + B * K) := by positivity
    calc ∫ Y, fisherW θ G (β / N) L T k (Function.update X i (Y 0)) i *
          (f (Function.update X i (Y 0)) - c) ^ 2 ∂siteCond G β q X i
        = ∫ Y, fisherW θ G (β / N) L T k (Function.update X i (Y 0)) i *
          (fun Y => slice f X i Y - c) Y ^ 2 ∂siteCond G β q X i := rfl
      _ ≤ _ := h
      _ ≤ fisherC Cθ * (2 * (qp / qlo) * Ib + 2 * (qp / qlo) * (B * K / 2 + B * K) * (Cc * Ib)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV hk')) hC1.le
      _ = _ := by ring
  · -- the mean bound
    refine (fisher_mean hG1 hs.g0 hs.gm hs hθ hL0 hD hk hT hT₀ hTT₀ hA₀ hK0 hK X i
      (hKF i)).trans ?_
    rw [← hM]
    set m : ℝ := ((marked G (β / N) k T₀ X i).card : ℝ) with hm
    set A₀ := T - D * T₀
    set e := Real.exp (-(T / 2))
    have he : 0 < e := Real.exp_pos _
    set c₀ := 1 - Real.exp (-1)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    set P := fisherC Cθ * qp * e / c₀ ^ 2 with hP
    have hP0 : 0 ≤ P := by positivity
    set br := 2 * (β / N * m * K / (2 * A₀)) +
      (2 * (B * K / 2) + 1 / 2 * (β / N * (((Finset.univ.erase i).card : ℝ) * K))) *
        (β / N * m * M / A₀) with hbr
    have hbr0 : 0 ≤ br := by positivity
    have hbr : br ≤ β / N * m / A₀ * (K + 2 * B * K * M) := by
      have h1 : 2 * (B * K / 2) + 1 / 2 * (β / N * (((Finset.univ.erase i).card : ℝ) * K)) ≤
          2 * B * K := by
        have := hcK i
        have : 0 ≤ B * K := mul_nonneg hB0 hK0
        linarith
      have h2 : 0 ≤ β / N * m * M / A₀ := by positivity
      calc br ≤ 2 * (β / N * m * K / (2 * A₀)) + 2 * B * K * (β / N * m * M / A₀) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 h2)
        _ = _ := by field_simp
    calc P * br / siteZ G β q X i ≤ P * br / Zlow :=
          div_le_div_of_nonneg_left (mul_nonneg hP0 hbr0) hZ0 (hZ X i)
      _ ≤ P * (β / N * m / A₀ * (K + 2 * B * K * M)) / Zlow :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbr hP0) hZ0.le
      _ = _ := by rw [hP]; ring

end General

end

end UniformLSI.Lib.SelSeeds

end
