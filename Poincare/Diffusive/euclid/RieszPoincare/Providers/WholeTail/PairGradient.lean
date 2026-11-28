import RieszPoincare.Providers.WholeTail.PilotCopy.RieszPowHessian
import RieszPoincare.Providers.EuclidIBP.Corollaries

/-!
# Directional derivative of the Riesz pair energy off collisions

For `X ∉ CollisionSet`, `coupling ≥ 0`, `s > 0` and any direction `v`,
`-D_v H(X) ≤ (coupling/N) ∑_{i<j} |xᵢ−xⱼ|^{-s-1} |vᵢ − vⱼ|`
(used for the interaction term of `prop:whole-tail#outward-drift-ibp`, source L2187–L2201).
-/

open scoped RealInnerProductSpace
open RieszPoincare.EuclidIBP

namespace RieszPoincare.WholeTail

variable {d N : ℕ}

lemma hasFDerivAt_pairTerm {s : ℝ} (hs : 0 < s) {X : ParticleConfig d N} (i j : Fin N)
    (hz : ParticlePosition X i - ParticlePosition X j ≠ 0) :
    HasFDerivAt (fun X : ParticleConfig d N =>
        ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s) / s)
      ((s⁻¹ * ((-s) * ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 2))) •
        (innerSL ℝ (ParticlePosition X i - ParticlePosition X j)).comp
          (posCLM d N i - posCLM d N j)) X := by
  have hL : HasFDerivAt (fun X : ParticleConfig d N => ParticlePosition X i - ParticlePosition X j)
      (posCLM d N i - posCLM d N j) X := (posCLM d N i - posCLM d N j).hasFDerivAt
  have h := (RieszPilot.hasFDerivAt_norm_rpow (-s) hz).comp X hL
  have h2 := h.const_mul s⁻¹
  refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y => ?_)).congr_fderiv ?_
  · simp [div_eq_inv_mul]
  · rw [ContinuousLinearMap.smul_comp, smul_smul]

/-- `-D_v H ≤ (coupling/N) ∑_{i<j} |z|^{-s-1}|vᵢ−vⱼ|` off collisions. -/
theorem neg_inner_gradient_pair_le {s coupling : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    {X : ParticleConfig d N} (hX : X ∉ CollisionSet d N) (v : ParticleConfig d N) :
    -⟪gradient (PairInteraction (N := N) s coupling 0) X, v⟫
      ≤ coupling / N * ∑ i : Fin N, ∑ j : Fin N, if i < j then
          ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 1) *
            ‖ParticlePosition v i - ParticlePosition v j‖ else 0 := by
  have hz : ∀ i j : Fin N, i < j → ParticlePosition X i - ParticlePosition X j ≠ 0 :=
    fun i j hij h => hX ⟨i, j, hij, sub_eq_zero.mp h⟩
  classical
  set D : Fin N → Fin N → (ParticleConfig d N →L[ℝ] ℝ) := fun i j =>
    if i < j then (s⁻¹ * ((-s) * ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s - 2))) •
        (innerSL ℝ (ParticlePosition X i - ParticlePosition X j)).comp
          (posCLM d N i - posCLM d N j) else 0 with hD
  have hterm : ∀ i j : Fin N, HasFDerivAt (fun X : ParticleConfig d N =>
      if i < j then RieszKernel s 0 (ParticlePosition X i - ParticlePosition X j) else 0)
      (D i j) X := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, if_true, hD, RieszKernel]
      exact hasFDerivAt_pairTerm hs i j (hz i j hij)
    · simp only [hij, if_false, hD]
      exact hasFDerivAt_const _ _
  have hP : HasFDerivAt (PairInteraction (N := N) s coupling 0)
      ((coupling / N) • ∑ i : Fin N, ∑ j : Fin N, D i j) X := by
    have hsum : HasFDerivAt (fun X : ParticleConfig d N => ∑ i : Fin N, ∑ j : Fin N,
        if i < j then RieszKernel s 0 (ParticlePosition X i - ParticlePosition X j) else 0)
        (∑ i : Fin N, ∑ j : Fin N, D i j) X :=
      HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => hterm i j
    have := hsum.const_mul (coupling / N)
    unfold PairInteraction
    convert this using 1
  rw [inner_gradient_eq_fderiv, hP.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    smul_eq_mul]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i < j
  · simp only [hD, hij, if_true, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.sub_apply, posCLM_apply, smul_eq_mul]
    set z := ParticlePosition X i - ParticlePosition X j
    set w := ParticlePosition v i - ParticlePosition v j
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr (hz i j hij)
    have hcs : ⟪z, w⟫ ≤ ‖z‖ * ‖w‖ := real_inner_le_norm z w
    have he : ‖z‖ ^ (-s - 2) * ‖z‖ = ‖z‖ ^ (-s - 1) := by
      rw [← Real.rpow_add_one hzpos.ne']; ring_nf
    have hpow : 0 < ‖z‖ ^ (-s - 2) := Real.rpow_pos_of_pos hzpos _
    have : -(s⁻¹ * (-s * ‖z‖ ^ (-s - 2)) * ⟪z, w⟫) = ‖z‖ ^ (-s - 2) * ⟪z, w⟫ := by
      field_simp
    rw [this, ← he, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcs hpow.le
  · simp [hD, hij]

end RieszPoincare.WholeTail
