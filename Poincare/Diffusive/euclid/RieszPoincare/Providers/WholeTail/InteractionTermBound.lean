import RieszPoincare.Providers.WholeTail.WholeTailStatement
import RieszPoincare.Providers.WholeTail.OutwardDriftBounds
import RieszPoincare.Providers.WholeTail.PairGradient

/-!
# `prop:whole-tail#outward-drift-ibp` — pointwise bound on the interaction term

Source L2187–L2201: for the softmax field `Y` and `|z| = |xᵢ−xⱼ|`,
`−D_Y βH_N ≤ (1+a) b s c₁^{t−s} · (β/N)∑_{i<j,|z|≤c₁}(pᵢ+pⱼ)|z|^{-t} + 2βbs c₁^{-s-1}`
(close pairs via `|Yᵢ−Yⱼ| ≤ (1+a)(pᵢ+pⱼ)|z|` and `|z|^{-s} ≤ c₁^{t−s}|z|^{-t}`; far pairs via
`|Yᵢ−Yⱼ| ≤ pᵢ+pⱼ`, `|z|^{-s-1} ≤ c₁^{-s-1}` and `∑_{i,j}(pᵢ+pⱼ) = 2N`).  In the Tablet
encoding `coupling = βbs`.
-/

open scoped RealInnerProductSpace
open RieszPoincare.EuclidIBP

namespace RieszPoincare.WholeTail

variable {d N : ℕ}

lemma closePairSum_nonneg (hN : 0 < N) (a t c₁ : ℝ) (X : ParticleConfig d N) :
    0 ≤ closePairSum a t c₁ X := by
  unfold closePairSum
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · have := softmaxWeight_pos hN a (radii X) i
    have := softmaxWeight_pos hN a (radii X) j
    have := Real.rpow_nonneg (norm_nonneg (ParticlePosition X i - ParticlePosition X j)) (-t)
    positivity
  · exact le_rfl

lemma pairInteraction_zero_coupling (s : ℝ) :
    PairInteraction (d := d) (N := N) s 0 0 = fun _ => 0 := by
  funext X; simp [PairInteraction]

theorem neg_pairY_le (hN : 0 < N) {s b β a t c₁ : ℝ} (hs : 0 < s) (hb : 0 < b) (hβ : 0 ≤ β)
    (ha : 0 ≤ a) (hst : s < t) (hc₁ : 0 < c₁) (X : ParticleConfig d N)
    (hX : β = 0 ∨ X ∉ CollisionSet d N) :
    -⟪gradient (PairInteraction (N := N) s (β * b * s) 0) X, softmaxField a X⟫
      ≤ (1 + a) * b * s * c₁ ^ (t - s) * (β / N * closePairSum a t c₁ X)
        + 2 * β * b * s * c₁ ^ (-s - 1) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcp := closePairSum_nonneg hN a t c₁ X
  have hct : 0 < c₁ ^ (t - s) := Real.rpow_pos_of_pos hc₁ _
  have hcf : 0 < c₁ ^ (-s - 1) := Real.rpow_pos_of_pos hc₁ _
  rcases hX with h0 | hX
  · subst h0
    have hg : gradient (fun _ : ParticleConfig d N => (0 : ℝ)) X = 0 := by simp [gradient]
    simp only [zero_mul, pairInteraction_zero_coupling, hg, inner_zero_left, neg_zero,
      zero_div, mul_zero, add_zero, le_refl]
  have hcpl : 0 ≤ β * b * s := by positivity
  refine (neg_inner_gradient_pair_le hs hcpl hX (softmaxField a X)).trans ?_
  set p := softmaxWeight a (radii X)
  have hp : ∀ i, 0 < p i := softmaxWeight_pos hN a (radii X)
  -- termwise bound
  have hT : ∀ i j : Fin N,
      (if i < j then ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 1) *
          ‖ParticlePosition (softmaxField a X) i - ParticlePosition (softmaxField a X) j‖ else 0)
        ≤ (1 + a) * c₁ ^ (t - s) *
            (if i < j ∧ ‖ParticlePosition X i - ParticlePosition X j‖ ≤ c₁ then
              (p i + p j) * ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0)
          + c₁ ^ (-s - 1) * (p i + p j) := by
    intro i j
    have hpij : 0 ≤ p i + p j := (add_pos (hp i) (hp j)).le
    by_cases hij : i < j
    · have hz : 0 < ‖ParticlePosition X i - ParticlePosition X j‖ :=
        norm_pos_iff.mpr fun h => hX ⟨i, j, hij, sub_eq_zero.mp h⟩
      set r := ‖ParticlePosition X i - ParticlePosition X j‖
      have hY1 := norm_softmaxField_sub_le hN ha X i j
      have hY2 := norm_softmaxField_sub_le_add hN a X i j
      set y := ‖ParticlePosition (softmaxField a X) i - ParticlePosition (softmaxField a X) j‖
      have hrs : 0 < r ^ (-s - 1) := Real.rpow_pos_of_pos hz _
      simp only [hij, true_and, if_true]
      by_cases hr : r ≤ c₁
      · simp only [hr, if_true]
        have e1 : r ^ (-s - 1) * r = r ^ (t - s) * r ^ (-t) := by
          rw [← Real.rpow_add_one hz.ne', ← Real.rpow_add hz]; ring_nf
        have hle : r ^ (t - s) ≤ c₁ ^ (t - s) :=
          Real.rpow_le_rpow hz.le hr (by linarith)
        have hrt : 0 < r ^ (-t) := Real.rpow_pos_of_pos hz _
        calc r ^ (-s - 1) * y ≤ r ^ (-s - 1) * ((1 + a) * (p i + p j) * r) :=
              mul_le_mul_of_nonneg_left hY1 hrs.le
          _ = (1 + a) * (p i + p j) * (r ^ (t - s) * r ^ (-t)) := by rw [← e1]; ring
          _ ≤ (1 + a) * (p i + p j) * (c₁ ^ (t - s) * r ^ (-t)) := by gcongr
          _ = (1 + a) * c₁ ^ (t - s) * ((p i + p j) * r ^ (-t)) := by ring
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
      · simp only [hr, if_false, mul_zero, zero_add]
        have hle : r ^ (-s - 1) ≤ c₁ ^ (-s - 1) :=
          Real.rpow_le_rpow_of_nonpos hc₁ (le_of_not_ge hr) (by linarith)
        exact mul_le_mul hle hY2 (norm_nonneg _) hcf.le
    · simp only [hij, if_false, false_and, mul_zero, zero_add]
      positivity
  have hsum : ∑ i : Fin N, ∑ j : Fin N,
      (if i < j then ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 1) *
          ‖ParticlePosition (softmaxField a X) i - ParticlePosition (softmaxField a X) j‖ else 0)
      ≤ (1 + a) * c₁ ^ (t - s) * closePairSum a t c₁ X + c₁ ^ (-s - 1) * (2 * N) := by
    have h2N : ∑ i : Fin N, ∑ j : Fin N, (p i + p j) = 2 * N := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_softmaxWeight hN]; ring
    calc _ ≤ ∑ i : Fin N, ∑ j : Fin N, ((1 + a) * c₁ ^ (t - s) *
            (if i < j ∧ ‖ParticlePosition X i - ParticlePosition X j‖ ≤ c₁ then
              (p i + p j) * ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0)
          + c₁ ^ (-s - 1) * (p i + p j)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hT i j
      _ = _ := by
          rw [← h2N]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, closePairSum, p]
  calc β * b * s / N * _ ≤ β * b * s / N *
        ((1 + a) * c₁ ^ (t - s) * closePairSum a t c₁ X + c₁ ^ (-s - 1) * (2 * N)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp

end RieszPoincare.WholeTail
