module

public import Mathlib
public import UniformLSI.Lib.Mobile.Chart

/-!
# Measurability of parametrised derivatives
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

theorem aemeasurable_clm_of_apply {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology (Eucl d →L[ℝ] F)] (T : α → Eucl d →L[ℝ] F) (h : ∀ v, AEMeasurable (fun a => T a v) μ) :
    AEMeasurable T μ := by
  have e : T = fun a => ∑ i : Fin d, ((ContinuousLinearMap.smulRightL ℝ (Eucl d) F)
      (EuclideanSpace.proj i : Eucl d →L[ℝ] ℝ)) (T a (EuclideanSpace.single i 1)) := by
    funext a
    ext v
    simp only [_root_.sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply]
    conv_lhs => rw [show v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) by
      have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
      simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using this.symm]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [map_smul]
  rw [e]
  refine Finset.aemeasurable_fun_sum _ fun i _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℝ (Eucl d) F)
      (EuclideanSpace.proj i : Eucl d →L[ℝ] ℝ)).measurable.comp_aemeasurable (h _)

theorem aemeasurable_fderiv_param {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [SecondCountableTopology (Eucl d →L[ℝ] F)] {U : Set (Eucl d)} (hU : IsOpen U)
    (f : α → Eucl d → F) (hm : ∀ w ∈ U, AEMeasurable (fun a => f a w) μ) {z : Eucl d} (hz : z ∈ U)
    (hd : ∀ᵐ a ∂μ, DifferentiableAt ℝ (f a) z) :
    AEMeasurable (fun a => fderiv ℝ (f a) z) μ := by
  refine aemeasurable_clm_of_apply _ fun v => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨N, hN⟩ := exists_nat_gt (‖v‖ / ε)
  set Nn : ℕ → ℝ := fun n => (n : ℝ) + N + 1 with hNn
  have hNpos : ∀ n, 0 < Nn n := fun n => by simp only [hNn]; positivity
  have hmem : ∀ n, z + (1 / Nn n) • v ∈ U := by
    intro n
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by have := hNpos n; positivity)]
    have h1 : ‖v‖ < ε * N := by
      rwa [div_lt_iff₀ hε, mul_comm] at hN
    have h2 : (N : ℝ) ≤ Nn n := by simp only [hNn]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h3 : ε * N ≤ ε * Nn n := mul_le_mul_of_nonneg_left h2 hε.le
    rw [one_div, inv_mul_lt_iff₀ (hNpos n)]
    linarith
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n a => Nn n • (f a (z + (1 / Nn n) • v) - f a z))
    (fun n => ?_) ?_
  · exact ((hm _ (hmem n)).sub (hm z hz)).const_smul _
  · filter_upwards [hd] with a ha
    have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have h2 : HasFDerivAt (f a) (fderiv ℝ (f a) z) (z + (0 : ℝ) • v) := by
      simpa using ha.hasFDerivAt
    have h3 := (h2.comp_hasDerivAt (0 : ℝ) h1).tendsto_slope
    have h4 : Tendsto (fun n : ℕ => 1 / Nn n) atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · have : Tendsto (fun n : ℕ => Nn n) atTop atTop := by
          simp only [hNn]
          exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
            tendsto_natCast_atTop_atTop)
        have h5 := tendsto_inv_atTop_zero.comp this
        simp only [one_div]
        exact h5
      · have := hNpos n
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        positivity
    refine (h3.comp h4).congr fun n => ?_
    simp only [Function.comp, slope_def_module, sub_zero, one_div, inv_inv, zero_smul, add_zero]

end

end UniformLSI.Lib.Mobile
