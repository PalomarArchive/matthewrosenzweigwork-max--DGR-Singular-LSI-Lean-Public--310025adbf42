module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.Pair
public import UniformLSI.Lib.SelSeeds.Score

/-!
# The seed probabilities are Lipschitz at positive heat

At `ε > 0` the core is smooth, so each pair value `λ G(x_i - x_j)` is Lipschitz on the cover; the
cap, the transform `c ↦ 1 - e^{-c/(2T)}` on the bounded range, the deletion `rowAfter` and the
cutoff `θ` preserve the Lipschitz property (`lipschitz_seedProb`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.GroundState UniformLSI.Lib.Seeds

noncomputable section

/-- **The seed probabilities are Lipschitz on the cover** at positive heat. -/
theorem lipschitz_seedProb (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 1 < p)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1 / 16) {θ : ℝ → ℝ} {Cθ : ℝ} (hθ : IsSelCutoff θ Cθ)
    {N : ℕ} (β : ℝ) (ε : ℝ≥0) (hε : 0 < ε) (L T : ℝ) (hT : 0 < T) (k : ℕ) (i : Fin N) :
    ∃ K : ℝ≥0, LipschitzWith K
      ((fun Y => seedProb θ (shortKernel d ((d : ℝ) - 2) a p R ε) (β / N) L T k Y i) ∘
        coverProj) := by
  have _ := ha
  have _ := hR1
  set G := shortKernel d ((d : ℝ) - 2) a p R ε with hGdef
  have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
  have hp' : ((d : ℝ) - ((d : ℝ) - 2)) / 2 < p := by
    have e : ((d : ℝ) - ((d : ℝ) - 2)) / 2 = 1 := by ring
    rw [e]; exact_mod_cast hp
  have hG1 : IsSmoothTest (fun Y : Config d 1 => G (Y 0)) :=
    isSmoothTest_shortKernel (by omega) (by linarith) hp' hR hε'
  obtain ⟨MG, hMG⟩ := exists_bound_of_isSmoothTest hG1
  have hMGx : ∀ x : Torus d, |G x| ≤ MG := fun x => hMG fun _ => x
  have hKj : ∀ j : Fin N, ∃ K : ℝ≥0,
      LipschitzWith K ((fun X : Config d N => G (X i - X j)) ∘ coverProj) := fun j =>
    lipschitz_of_isSmoothTest (isSmoothTest_pair hG1 i j)
  choose Kj hKj using hKj
  set Kmax : ℝ := ∑ j, (Kj j : ℝ) with hKmax
  have hKjle : ∀ j, (Kj j : ℝ) ≤ Kmax := fun j =>
    Finset.single_le_sum (f := fun j => (Kj j : ℝ)) (fun _ _ => (Kj _).2) (Finset.mem_univ j)
  set lam := β / N with hlam
  set m : ℝ := |lam| * MG + |L| with hm
  set M0 : ℝ := m / (2 * T) with hM0
  set Lφ : ℝ := Real.exp M0 / (2 * T) with hLφ
  set Lθ : ℝ := Real.sqrt (max Cθ 0 / 4) with hLθ
  have hT2 : 0 < 2 * T := by linarith
  have hLφ0 : 0 ≤ Lφ := div_nonneg (Real.exp_pos _).le hT2.le
  have hMG0 : 0 ≤ MG := (abs_nonneg _).trans (hMGx 0)
  -- the transformed capped values
  set u : Config d N → Fin N → ℝ := fun X j => phiT T (min (lam * G (X i - X j)) L) with hu
  have hc_low : ∀ X : Config d N, ∀ j, -m ≤ min (lam * G (X i - X j)) L := fun X j => by
    have h1 : -(|lam| * MG) ≤ lam * G (X i - X j) := by
      have := abs_mul lam (G (X i - X j))
      have h2 : |lam * G (X i - X j)| ≤ |lam| * MG := by
        rw [this]; exact mul_le_mul_of_nonneg_left (hMGx _) (abs_nonneg _)
      linarith [neg_abs_le (lam * G (X i - X j))]
    have h3 : -|L| ≤ L := neg_abs_le L
    have h4 : 0 ≤ |lam| * MG := mul_nonneg (abs_nonneg _) hMG0
    refine le_min ?_ ?_ <;> linarith [abs_nonneg L]
  have hu_lip : ∀ (y y' : Cover d N) (j : Fin N),
      |u (coverProj y) j - u (coverProj y') j| ≤ Lφ * |lam| * Kmax * dist y y' := by
    intro y y' j
    set c := min (lam * G (coverProj y i - coverProj y j)) L
    set c' := min (lam * G (coverProj y' i - coverProj y' j)) L
    have hc1 : -(c / (2 * T)) ≤ M0 := by
      rw [hM0, neg_le, ← neg_div]; exact div_le_div_of_nonneg_right (hc_low _ j) hT2.le
    have hc2 : -(c' / (2 * T)) ≤ M0 := by
      rw [hM0, neg_le, ← neg_div]; exact div_le_div_of_nonneg_right (hc_low _ j) hT2.le
    have hexp := abs_exp_sub_exp_le hc2 hc1
    have hcc : |c - c'| ≤ |lam| * (Kj j * dist y y') := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := (hKj j).dist_le_mul y y'
      rwa [Real.dist_eq] at this
    show |phiT T c - phiT T c'| ≤ _
    unfold phiT
    rw [show 1 - Real.exp (-(c / (2 * T))) - (1 - Real.exp (-(c' / (2 * T)))) =
      Real.exp (-(c' / (2 * T))) - Real.exp (-(c / (2 * T))) by ring]
    refine hexp.trans ?_
    rw [show -(c' / (2 * T)) - -(c / (2 * T)) = (c - c') / (2 * T) by ring, abs_div,
      abs_of_pos hT2]
    calc Real.exp M0 * (|c - c'| / (2 * T)) = Lφ * |c - c'| := by rw [hLφ]; ring
      _ ≤ Lφ * (|lam| * (Kj j * dist y y')) := mul_le_mul_of_nonneg_left hcc hLφ0
      _ = Lφ * |lam| * ((Kj j : ℝ) * dist y y') := by ring
      _ ≤ Lφ * |lam| * (Kmax * dist y y') :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hKjle j) (dist_nonneg : (0 : ℝ) ≤ dist y y'))
            (mul_nonneg hLφ0 (abs_nonneg _))
      _ = Lφ * |lam| * Kmax * dist y y' := by ring
  refine ⟨Real.toNNReal (Lθ * N * (Lφ * |lam| * Kmax)), LipschitzWith.of_dist_le_mul
    fun y y' => ?_⟩
  have hKmax0 : 0 ≤ Kmax := Finset.sum_nonneg fun j _ => (Kj j).2
  have hδ0 : 0 ≤ Lφ * |lam| * Kmax * dist y y' :=
    mul_nonneg (mul_nonneg (mul_nonneg hLφ0 (abs_nonneg _)) hKmax0) dist_nonneg
  have hR := abs_rowAfter_sub_le k (Finset.univ.erase i) (u := u (coverProj y))
    (v := u (coverProj y')) hδ0 fun j _ => hu_lip y y' j
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have hθl := (hθ.lipschitz).dist_le_mul (seedScore G lam L T k (coverProj y) i)
    (seedScore G lam L T k (coverProj y') i)
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hθl
  simp only [Function.comp_apply, seedProb]
  rw [Real.dist_eq] at hθl ⊢
  rw [seedScore_eq G lam L hT, seedScore_eq G lam L hT] at hθl
  have hLθ0 : 0 ≤ Lθ := Real.sqrt_nonneg _
  rw [Real.coe_toNNReal _ (by positivity)]
  calc |θ (seedScore G lam L T k (coverProj y) i) - θ (seedScore G lam L T k (coverProj y') i)|
      = |θ (rowAfter k (Finset.univ.erase i) (u (coverProj y))) -
          θ (rowAfter k (Finset.univ.erase i) (u (coverProj y')))| := by
        rw [seedScore_eq G lam L hT, seedScore_eq G lam L hT]
    _ ≤ Lθ * |rowAfter k (Finset.univ.erase i) (u (coverProj y)) -
          rowAfter k (Finset.univ.erase i) (u (coverProj y'))| := by
        rw [Real.dist_eq] at hθl; exact hθl
    _ ≤ Lθ * (((Finset.univ.erase i).card : ℝ) * (Lφ * |lam| * Kmax * dist y y')) :=
        mul_le_mul_of_nonneg_left hR hLθ0
    _ ≤ Lθ * (N * (Lφ * |lam| * Kmax * dist y y')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hδ0) hLθ0
    _ = Lθ * N * (Lφ * |lam| * Kmax) * dist y y' := by ring

end

end UniformLSI.Lib.SelSeeds

end
