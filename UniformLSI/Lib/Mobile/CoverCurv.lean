module

public import Mathlib
public import UniformLSI.Lib.Mobile.CoverBlock
public import UniformLSI.Lib.Mobile.WeightBounds

/-!
# Curvature of the pair block on the configuration space
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
open Matrix

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

theorem liftE_posE {d m : ℕ} (y : Cover d m) (k : Fin m) : liftE d (posE y k) = coverProj y k := rfl

/-- The cover block, read with the minimal-image representative of the difference. -/
theorem Eblock_eq_Eblk_rep {d m : ℕ} (b : Torus d → ℝ) (ℓ L : ℝ) (y : Cover d m) (i j : Fin m) :
    Eblock d m b ℓ L y i j =
      Eblk d ℓ (aW b ℓ L (coverProj y) i j) (posE y i)
        (posE y i - torusRep d (coverProj y i - coverProj y j)) ∧
    liftE d (posE y i - torusRep d (coverProj y i - coverProj y j)) = coverProj y j := by
  have hspec := (torusRep_spec d (coverProj y i - coverProj y j)).1
  have hl : liftE d (posE y i - torusRep d (coverProj y i - coverProj y j)) = coverProj y j := by
    rw [liftE_sub, hspec, liftE_posE]; abel
  refine ⟨?_, hl⟩
  have hn : liftE d ((posE y i - torusRep d (coverProj y i - coverProj y j)) - posE y j) = 0 := by
    rw [liftE_sub, hl, liftE_posE]; abel
  unfold Eblock
  rw [← Eblk_shift ℓ _ (posE y i) (posE y j) _ hn]
  congr 2
  abel

theorem Eell_curvature (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {b : Torus d → ℝ} {Cb : ℝ}
    (hb : ChartQuad d b Cb) :
    ∃ L0 c : ℝ, 1 ≤ L0 ∧ 0 < c ∧ ∀ (m : ℕ) (ℓ L : ℝ), 0 < ℓ → ℓ ≤ 1 / 4 → L0 ≤ L →
      ∀ (y : Cover d m) (i j : Fin m), i ≠ j →
        ∀ r : ℝ, torusDist (coverProj y i - coverProj y j) = r → 0 < r → r ≤ 1 / 4 →
          c * ((aW b ℓ L (coverProj y) i j (coverProj y i) +
              aW b ℓ L (coverProj y) i j (coverProj y j)) / 2) *
              (r ^ 2 / ℓ ^ 2 * fprof2 (r ^ 2 / ℓ ^ 2)) * r ^ (-(d : ℝ)) ≤
            ∑ p, ∑ q, Eblock d m b ℓ L y i j p q *
              fderiv ℝ (fderiv ℝ (newtonPot d a))
                (torusRep d (coverProj y i - coverProj y j)) (EuclideanSpace.single p 1)
                (EuclideanSpace.single q 1) := by
  obtain ⟨A0, hA0, hW⟩ := weight_bounds d hb
  obtain ⟨L0, c, hL0, hc, H⟩ := Eblk_curvature d hd a ha A0
  refine ⟨L0, c, hL0, hc, ?_⟩
  intro m ℓ L hℓ hℓ1 hL y i j _ r hr hr0 hr1
  have hL1 : 1 ≤ L := hL0.trans hL
  obtain ⟨hE, hl⟩ := Eblock_eq_Eblk_rep b ℓ L y i j
  have hsub : posE y i - (posE y i - torusRep d (coverProj y i - coverProj y j)) =
      torusRep d (coverProj y i - coverProj y j) := by abel
  have hnorm : ‖posE y i - (posE y i - torusRep d (coverProj y i - coverProj y j))‖ = r := by
    rw [hsub, (torusRep_spec d _).2, hr]
  have key := H ℓ L (aW b ℓ L (coverProj y) i j) hℓ hℓ1 hL
    (hW m (coverProj y) i j ℓ L hℓ hL1) (posE y i)
    (posE y i - torusRep d (coverProj y i - coverProj y j)) (by rw [hnorm]; exact hr0)
    (by rw [hnorm]; exact hr1)
  rw [hnorm, hl, hsub, liftE_posE] at key
  rw [hE]
  exact key

theorem Eell_curvature_annulus (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {b : Torus d → ℝ}
    {Cb : ℝ} (hb : ChartQuad d b Cb) :
    ∃ L0 c : ℝ, 1 ≤ L0 ∧ 0 < c ∧ ∀ (m : ℕ) (ℓ L : ℝ), 0 < ℓ → ℓ ≤ 1 / 4 → L0 ≤ L →
      ∀ (y : Cover d m) (i j : Fin m), i ≠ j →
        ∀ r : ℝ, torusDist (coverProj y i - coverProj y j) = r → ℓ / 4 ≤ r → r ≤ ℓ / 2 →
          c * ((aW b ℓ L (coverProj y) i j (coverProj y i) +
              aW b ℓ L (coverProj y) i j (coverProj y j)) / 2) * r ^ (-(d : ℝ)) ≤
            ∑ p, ∑ q, Eblock d m b ℓ L y i j p q *
              fderiv ℝ (fderiv ℝ (newtonPot d a))
                (torusRep d (coverProj y i - coverProj y j)) (EuclideanSpace.single p 1)
                (EuclideanSpace.single q 1) := by
  obtain ⟨A0, hA0, hW⟩ := weight_bounds d hb
  obtain ⟨L0, c, hL0, hc, H⟩ := Eblk_curvature_annulus d hd a ha A0
  refine ⟨L0, c, hL0, hc, ?_⟩
  intro m ℓ L hℓ hℓ1 hL y i j _ r hr h1 h2
  have hL1 : 1 ≤ L := hL0.trans hL
  obtain ⟨hE, hl⟩ := Eblock_eq_Eblk_rep b ℓ L y i j
  have hsub : posE y i - (posE y i - torusRep d (coverProj y i - coverProj y j)) =
      torusRep d (coverProj y i - coverProj y j) := by abel
  have hnorm : ‖posE y i - (posE y i - torusRep d (coverProj y i - coverProj y j))‖ = r := by
    rw [hsub, (torusRep_spec d _).2, hr]
  have key := H ℓ L (aW b ℓ L (coverProj y) i j) hℓ hℓ1 hL
    (hW m (coverProj y) i j ℓ L hℓ hL1) (posE y i)
    (posE y i - torusRep d (coverProj y i - coverProj y j)) (by rw [hnorm]; exact h1)
    (by rw [hnorm]; exact h2)
  rw [hnorm, hl, hsub, liftE_posE] at key
  rw [hE]
  exact key

end

end UniformLSI.Lib.Mobile
