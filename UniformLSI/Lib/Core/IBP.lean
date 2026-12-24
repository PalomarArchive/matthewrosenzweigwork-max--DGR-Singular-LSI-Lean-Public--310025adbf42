module

public import Mathlib
public import UniformLSI.Lib.Core.TestPairing

/-!
# The weighted pairing identity for smooth labeled tests

`∫ (g∘rep/ρ) ∂_c h dP = -∫ (∂_c g∘rep/ρ) h dP` for `P = ρ m^{⊗N}`, every smooth labeled test `h`
and every cover test `g` (smooth, compactly supported in the collision-free part of the open
cube), provided `ρ` is bounded below on `π(tsupport g)`.
-/

@[expose] public section

open MeasureTheory

namespace UniformLSI.Lib.Core

open UniformLSI UniformLSI.Lib.Calculus

variable {d N : ℕ}

theorem measurable_labeledGradient_apply (h : Config d N → ℝ) (hs : IsSmoothTest h)
    (c : Fin N × Fin d) : Measurable fun X => (labeledGradient h hs X) c := by
  have hd : ContDiff ℝ 1 (h ∘ coverProj) := hs.of_le (by exact_mod_cast le_top)
  have hcont : Continuous (gradient (h ∘ coverProj)) :=
    (LinearIsometryEquiv.continuous _).comp (hd.continuous_fderiv one_ne_zero)
  exact ((PiLp.continuous_apply 2 _ c).comp hcont).measurable.comp measurable_coverRep

theorem measurable_smoothTest (h : Config d N → ℝ) (hs : IsSmoothTest h) : Measurable h := by
  have : h = (h ∘ coverProj) ∘ coverRep := by
    funext X; simp [Function.comp_apply, coverProj_coverRep]
  rw [this]
  exact hs.continuous.measurable.comp measurable_coverRep

/-- **Pairing identity.** -/
theorem pairing_identity {ρ : Config d N → ℝ} (hρm : Measurable ρ) {g : Cover d N → ℝ}
    (hg : IsCoverTest g) {cK : ℝ} (hcK : 0 < cK)
    (hρ : ∀ᵐ X ∂configHaar d N, X ∈ coverProj '' tsupport g → cK ≤ ρ X)
    (c : Fin N × Fin d) (h : Config d N → ℝ) (hs : IsSmoothTest h) :
    ∫ X, (g (coverRep X) / ρ X) * (labeledGradient h hs X) c
        ∂(configHaar d N).withDensity (fun X => ENNReal.ofReal (ρ X)) =
      -∫ X, (pdir g c (coverRep X) / ρ X) * h X
        ∂(configHaar d N).withDensity (fun X => ENNReal.ofReal (ρ X)) := by
  set v : Cover d N := EuclideanSpace.single c 1 with hv
  set H : Cover d N → ℝ := h ∘ coverProj with hH
  have hHd : ContDiff ℝ 1 H := hs.of_le (by exact_mod_cast le_top)
  have hgd : ContDiff ℝ 1 g := hg.smooth.of_le (by exact_mod_cast le_top)
  have hmg : Measurable fun X => g (coverRep X) := hg.continuous.measurable.comp measurable_coverRep
  have hmpg : Measurable fun X => pdir g c (coverRep X) :=
    (hg.continuous_pdir c).measurable.comp measurable_coverRep
  have hm1 := measurable_labeledGradient_apply h hs c
  have hm0 := measurable_smoothTest h hs
  rw [integral_withDensity_ofReal hρm, integral_withDensity_ofReal hρm]
  -- left side: remove the density
  have hL : ∫ X, max (ρ X) 0 * ((g (coverRep X) / ρ X) * (labeledGradient h hs X) c)
      ∂configHaar d N = ∫ X, (labeledGradient h hs X) c * g (coverRep X) ∂configHaar d N := by
    refine integral_congr_ae ?_
    filter_upwards [max_mul_div_ae (G := g) (subset_tsupport g) hcK hρ] with X hX
    rw [← mul_assoc, hX, mul_comm]
  have hR : ∫ X, max (ρ X) 0 * ((pdir g c (coverRep X) / ρ X) * h X) ∂configHaar d N =
      ∫ X, h X * pdir g c (coverRep X) ∂configHaar d N := by
    refine integral_congr_ae ?_
    filter_upwards [max_mul_div_ae (G := pdir g c) (tsupport_pdir_subset g c |>.trans'
      (subset_tsupport _)) hcK hρ] with X hX
    rw [← mul_assoc, hX, mul_comm]
  rw [hL, hR]
  -- change of variables to the cover
  rw [integral_mul_comp_coverRep (hm1.mul hmg).aestronglyMeasurable hg.support_subset,
    integral_mul_comp_coverRep (hm0.mul hmpg).aestronglyMeasurable (hg.pdir_support_subset c)]
  have hgrad : ∀ y, (labeledGradient h hs (coverProj y)) c = fderiv ℝ H y v := by
    intro y
    rw [labeledGradient_coverProj', gradient_apply]
  simp_rw [hgrad]
  -- integration by parts on the cover
  have hcH : Continuous fun y => fderiv ℝ H y v :=
    (hHd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcg' : Continuous fun y => fderiv ℝ g y v :=
    (hgd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable (fun y => fderiv ℝ H y v * g y) :=
    (hcH.mul hg.continuous).integrable_of_hasCompactSupport hg.compact.mul_left
  have i2 : Integrable (fun y => H y * fderiv ℝ g y v) :=
    (hHd.continuous.mul hcg').integrable_of_hasCompactSupport
      (hg.compact.fderiv_apply (𝕜 := ℝ) v).mul_left
  have i3 : Integrable (fun y => H y * g y) :=
    (hHd.continuous.mul hg.continuous).integrable_of_hasCompactSupport hg.compact.mul_left
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3
    (fun y _ => hHd.differentiable one_ne_zero y) (fun y _ => hgd.differentiable one_ne_zero y)
  have e : ∀ y, h (coverProj y) * pdir g c y = H y * fderiv ℝ g y v := fun y => rfl
  simp_rw [e, hibp, neg_neg]

end UniformLSI.Lib.Core
