module

public import Mathlib
public import UniformLSI.Lib.MobCurv.PairCurv
public import UniformLSI.Lib.Mobile.CoverBlock
public import UniformLSI.Lib.Mobile.WeightBounds
public import UniformLSI.Lib.Mobile.CoverCurv

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

theorem fprof2_nn (t : ℝ) : 0 ≤ fprof2 t := by
  unfold fprof2
  split_ifs with h
  · have : 0 < 1 - t := by linarith
    positivity
  · exact le_rfl

theorem Eblk_continuous_right {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) {A : Torus d → ℝ}
    (hA : IsSmoothTorus A) (u : Eucl d) (p q : Fin d) :
    Continuous fun ρ : Eucl d => Eblk d ℓ A u (u - ρ) p q := by
  have h1 : Continuous fun v : Eucl d => Eblk d ℓ A u v p q :=
    continuous_iff_continuousAt.2 fun v => (Eblk_diff_right hℓ hℓ1 hA u v p q).continuousAt
  exact h1.comp (continuous_const.sub continuous_id)

theorem pair_Eblk (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) (A0 : ℝ) :
    ∃ L0 cg K C2 : ℝ, 1 ≤ L0 ∧ 0 < cg ∧ 0 ≤ K ∧ 0 ≤ C2 ∧
      ∀ (ℓ L : ℝ) (A : Torus d → ℝ) (ε : ℝ≥0), 0 < (ε : ℝ) → (ε : ℝ) ≤ 1 → 0 < ℓ → ℓ ≤ 1 / 4 →
        L0 ≤ L → WeightBound d A A0 ℓ L → (∀ x, A x ≤ 1) → ∀ u ρ : Eucl d, ‖ρ‖ ≤ 1 / 4 →
        -(K * hk d (ε : ℝ) (liftE d ρ) + C2) +
          (if ℓ / 4 ≤ ‖ρ‖ ∧ ‖ρ‖ ≤ ℓ / 2 ∧ Real.sqrt ε ≤ ‖ρ‖ then
            cg * ((A (liftE d u) + A (liftE d (u - ρ))) / 2) * ‖ρ‖ ^ (-(d : ℝ)) else 0) ≤
        ∑ p, ∑ q, Eblk d ℓ A u (u - ρ) p q *
          fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) ρ (EuclideanSpace.single p 1)
            (EuclideanSpace.single q 1) := by
  obtain ⟨C1, hC1, hEb⟩ := Eblk_bound d A0
  obtain ⟨Cch, hCch, hch0⟩ := chart_comparison d hd a ha
  obtain ⟨Cw, hCw, hWh⟩ := W_hess_bound hw
  obtain ⟨L1, c1, hL1, hc1, Hc⟩ := Eblk_curvature d hd a ha A0
  obtain ⟨L2, c2, hL2, hc2, Ha⟩ := Eblk_curvature_annulus d hd a ha A0
  obtain ⟨cd, hcd, hMb⟩ := gaussMass_bounds d (by omega)
  have hch : ∀ ε : ℝ≥0, (ε : ℝ) ≤ 1 → ∀ y : Eucl d, ‖y‖ ≤ 1 / 4 → (ε ≠ 0 ∨ y ≠ 0) →
      ‖fderiv ℝ (fderiv ℝ (fun z => gKernel d hd a ha ε (liftE d z) - newtonHeat d a ε z)) y‖ ≤
        Cch := fun ε h1 y hy h0 => (hch0 ε h1 y hy h0).2.2
  refine ⟨max L1 L2, cd * c2, a * d ^ 2 * C1, d ^ 2 * C1 * (Cch + Cw), le_max_of_le_left hL1,
    mul_pos hcd hc2, by positivity, by positivity, ?_⟩
  intro ℓ L A ε hε hε1 hℓ hℓ1 hL hW hA1 u ρ hρ
  have hLa : L1 ≤ L := le_trans (le_max_left _ _) hL
  have hLb : L2 ≤ L := le_trans (le_max_right _ _) hL
  have hE : ∀ ρ' p q, |Eblk d ℓ A u (u - ρ') p q| ≤ C1 := by
    intro ρ' p q
    have h := hEb ℓ L A hℓ hℓ1 (hL1.trans hLa) hW u (u - ρ') p q
    have h2 : (A (liftE d u) + A (liftE d (u - ρ'))) / 2 ≤ 1 := by
      have := hA1 (liftE d u); have := hA1 (liftE d (u - ρ')); linarith
    calc _ ≤ _ := h
      _ ≤ C1 * 1 := mul_le_mul_of_nonneg_left h2 hC1
      _ = C1 := mul_one _
  have hS : ∀ ρ' : Eucl d, ρ' ≠ 0 → ‖ρ'‖ ≤ 1 / 4 →
      0 ≤ ∑ p, ∑ q, Eblk d ℓ A u (u - ρ') p q * fderiv ℝ (fderiv ℝ (newtonPot d a)) ρ'
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
    intro ρ' h0 h1
    have h := Hc ℓ L A hℓ hℓ1 hLa hW u (u - ρ') (by simpa using norm_pos_iff.2 h0)
      (by simpa using h1)
    rw [show u - (u - ρ') = ρ' by abel] at h
    refine le_trans ?_ h
    have hAu := hW.pos u
    have := hW.pos (u - ρ')
    have := fprof2_nn (‖ρ'‖ ^ 2 / ℓ ^ 2)
    have : 0 ≤ ‖ρ'‖ ^ (-(d : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    have hAn : 0 ≤ (A (liftE d u) + A (liftE d (u - ρ'))) / 2 := by
      have := hW.2.1 (liftE d u); have := hW.2.1 (liftE d (u - ρ')); linarith
    positivity
  have hWpart : |∑ p, ∑ q, Eblk d ℓ A u (u - ρ) p q * fderiv ℝ (fderiv ℝ (Wc d w ε)) ρ
      (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤ d ^ 2 * C1 * Cw := by
    refine sum_bil_bound' d hC1 (fun p q => Eblk d ℓ A u (u - ρ) p q) (hE ρ)
      (fderiv ℝ (fderiv ℝ (Wc d w ε)) ρ) fun p q => ?_
    have := hWh ε ρ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
    rwa [norm_single_one, norm_single_one, mul_one, mul_one] at this
  have hsplit : ∑ p, ∑ q, Eblk d ℓ A u (u - ρ) p q * fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) ρ
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
      (∑ p, ∑ q, Eblk d ℓ A u (u - ρ) p q * fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) ρ
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) +
      ∑ p, ∑ q, Eblk d ℓ A u (u - ρ) p q * fderiv ℝ (fderiv ℝ (Wc d w ε)) ρ
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [D2Gc_split d hd a ha hw ε hε ρ]
    simp only [add_apply]
    ring
  have hγ : gaussE d (ε : ℝ) ρ ≤ hk d (ε : ℝ) (liftE d ρ) := gaussE_le_hk d hε ρ
  have hγ0 : 0 ≤ gaussE d (ε : ℝ) ρ := gaussE_nonneg d hε ρ
  have hCC : 0 ≤ d ^ 2 * C1 * Cch := by positivity
  -- lower bound for the `gt` part
  have hgt : -(a * d ^ 2 * C1 * hk d (ε : ℝ) (liftE d ρ) + d ^ 2 * C1 * Cch) +
      (if ℓ / 4 ≤ ‖ρ‖ ∧ ‖ρ‖ ≤ ℓ / 2 ∧ Real.sqrt ε ≤ ‖ρ‖ then
        cd * c2 * ((A (liftE d u) + A (liftE d (u - ρ))) / 2) * ‖ρ‖ ^ (-(d : ℝ)) else 0) ≤
      ∑ p, ∑ q, Eblk d ℓ A u (u - ρ) p q * fderiv ℝ (fderiv ℝ (gt d hd a ha ε)) ρ
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
    by_cases hρ0 : ρ = 0
    · have hno : ¬ (ℓ / 4 ≤ ‖ρ‖ ∧ ‖ρ‖ ≤ ℓ / 2 ∧ Real.sqrt ε ≤ ‖ρ‖) := by
        rintro ⟨h1, -, -⟩; rw [hρ0] at h1; simp at h1; linarith
      simp only [hno, ite_false, add_zero]
      have := pair_gt_weak d hd a ha hC1 hch ε hε hε1 (fun ρ' => Eblk d ℓ A u (u - ρ'))
        (fun p q => Eblk_continuous_right hℓ hℓ1 hW.1 u p q) hE hS ρ hρ
      have hh : a * d ^ 2 * C1 * gaussE d (ε : ℝ) ρ ≤ a * d ^ 2 * C1 * hk d (ε : ℝ) (liftE d ρ) :=
        mul_le_mul_of_nonneg_left hγ (by positivity)
      have : -(a * d ^ 2 * C1) * gaussE d (ε : ℝ) ρ - d ^ 2 * C1 * Cch ≤ _ := this
      nlinarith
    · have hs := pair_gt_strong d hd a ha hC1 hch ε hε hε1 (Eblk d ℓ A u (u - ρ)) (hE ρ) ρ hρ0 hρ
      have hS1 := hS ρ hρ0 hρ
      have hM0 : 0 ≤ gaussMass d (ε : ℝ) ‖ρ‖ := by
        unfold gaussMass
        exact setIntegral_nonneg Metric.isOpen_ball.measurableSet fun z _ => gaussE_nonneg d hε z
      have hh : a * d ^ 2 * C1 * gaussE d (ε : ℝ) ρ ≤ a * d ^ 2 * C1 * hk d (ε : ℝ) (liftE d ρ) :=
        mul_le_mul_of_nonneg_left hγ (by positivity)
      split_ifs with hc
      · obtain ⟨h1, h2, h3⟩ := hc
        have hεr : (ε : ℝ) ≤ ‖ρ‖ ^ 2 := by
          have := Real.sq_sqrt (NNReal.coe_nonneg ε)
          nlinarith [Real.sqrt_nonneg (ε : ℝ)]
        have hM := (hMb (ε : ℝ) ‖ρ‖ hε hεr (norm_nonneg _)).1
        have hSa := Ha ℓ L A hℓ hℓ1 hLb hW u (u - ρ) (by simpa using h1) (by simpa using h2)
        rw [show u - (u - ρ) = ρ by abel] at hSa
        have : cd * (c2 * ((A (liftE d u) + A (liftE d (u - ρ))) / 2) * ‖ρ‖ ^ (-(d : ℝ))) ≤
            gaussMass d (ε : ℝ) ‖ρ‖ * ∑ p, ∑ q, Eblk d ℓ A u (u - ρ) p q *
              fderiv ℝ (fderiv ℝ (newtonPot d a)) ρ (EuclideanSpace.single p 1)
                (EuclideanSpace.single q 1) :=
          mul_le_mul hM hSa (by
            have hAn : 0 ≤ (A (liftE d u) + A (liftE d (u - ρ))) / 2 := by
              have := hW.2.1 (liftE d u); have := hW.2.1 (liftE d (u - ρ)); linarith
            have : 0 ≤ ‖ρ‖ ^ (-(d : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
            positivity) hM0
        nlinarith
      · have := mul_nonneg hM0 hS1
        nlinarith
  have hW2 := (abs_le.1 hWpart).1
  have hW3 := (abs_le.1 hWpart).2
  rw [hsplit]
  have hKK : a * d ^ 2 * C1 * hk d (ε : ℝ) (liftE d ρ) = a * d ^ 2 * C1 * hk d (ε : ℝ) (liftE d ρ) := rfl
  have : d ^ 2 * C1 * (Cch + Cw) = d ^ 2 * C1 * Cch + d ^ 2 * C1 * Cw := by ring
  rw [this]
  nlinarith


theorem pair_scale (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) :
    ∃ L0 cg K C2 : ℝ, 1 ≤ L0 ∧ 0 < cg ∧ 0 ≤ K ∧ 0 ≤ C2 ∧
      ∀ (m : ℕ) (ℓ L : ℝ) (ε : ℝ≥0), 0 < (ε : ℝ) → (ε : ℝ) ≤ 1 → 0 < ℓ → ℓ ≤ 1 / 4 →
        L0 ≤ L → ∀ (y : Cover d m) (i j : Fin m), i ≠ j →
        -(K * hk d (ε : ℝ) (coverProj y i - coverProj y j) + C2) +
          (if ℓ / 4 ≤ torusDist (coverProj y i - coverProj y j) ∧
              torusDist (coverProj y i - coverProj y j) ≤ ℓ / 2 ∧
              Real.sqrt ε ≤ torusDist (coverProj y i - coverProj y j) then
            cg * ((aW b ℓ L (coverProj y) i j (coverProj y i) +
              aW b ℓ L (coverProj y) i j (coverProj y j)) / 2) *
              torusDist (coverProj y i - coverProj y j) ^ (-(d : ℝ)) else 0) ≤
        ∑ p, ∑ q, Eblock d m b ℓ L y i j p q *
          fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) (posE y i - posE y j)
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
  obtain ⟨A0, hA0, hW⟩ := weight_bounds d hb
  obtain ⟨L0, cg, K, C2, hL0, hcg, hK, hC2, H⟩ := pair_Eblk d hd a ha hw A0
  refine ⟨L0, cg, K, C2, hL0, hcg, hK, hC2, ?_⟩
  intro m ℓ L ε hε hε1 hℓ hℓ1 hL y i j hij
  have hL1 : 1 ≤ L := hL0.trans hL
  set ρ := torusRep d (coverProj y i - coverProj y j) with hρdef
  obtain ⟨hρl, hρn⟩ := torusRep_spec d (coverProj y i - coverProj y j)
  obtain ⟨hE, hl⟩ := Eblock_eq_Eblk_rep b ℓ L y i j
  have hsub : posE y i - (posE y i - ρ) = ρ := by abel
  set r := torusDist (coverProj y i - coverProj y j) with hr
  have hhk : 0 ≤ hk d (ε : ℝ) (coverProj y i - coverProj y j) := (hk_pos hε _).le
  by_cases hfar : ℓ ≤ r
  · have hz : Eblk d ℓ (aW b ℓ L (coverProj y) i j) (posE y i) (posE y i - ρ) = 0 := by
      refine Eblk_zero_of_far hℓ hℓ1 (isSmoothTorus_aW hb ℓ L y i j) _ _ ?_
      rw [hsub, hρl]; exact hfar
    have hno : ¬ (ℓ / 4 ≤ r ∧ r ≤ ℓ / 2 ∧ Real.sqrt ε ≤ r) := by
      rintro ⟨-, h2, -⟩; linarith
    have h0 : ∀ p q, Eblock d m b ℓ L y i j p q = 0 := by
      intro p q; rw [hE, hz]; rfl
    simp only [hno, ite_false, add_zero, h0, zero_mul, Finset.sum_const_zero]
    have := mul_nonneg hK hhk
    linarith
  · have hrl : r < ℓ := not_le.1 hfar
    have hρ1 : ‖ρ‖ ≤ 1 / 4 := by rw [hρn]; linarith
    have hWb := hW m (coverProj y) i j ℓ L hℓ hL1
    have hA1 : ∀ x, aW b ℓ L (coverProj y) i j x ≤ 1 := by
      intro x
      unfold aW
      exact inv_le_one_of_one_le₀ (nW_ge_one hb ℓ L (coverProj y) i j x)
    have key := H ℓ L (aW b ℓ L (coverProj y) i j) ε hε hε1 hℓ hℓ1 hL hWb hA1 (posE y i) ρ hρ1
    rw [hρn, hl, liftE_posE, hρl] at key
    rw [hE, D2Gc_eq_of_liftE d hd a ha w ε (z' := ρ) (by rw [hρl, liftE_sub, liftE_posE, liftE_posE])]
    exact key

end
end UniformLSI.Lib.MobCurv
