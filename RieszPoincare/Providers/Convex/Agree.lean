module

public import RieszPoincare.Providers.Convex.TorusPairing
public import RieszPoincare.Defs.torusProj
public import RieszPoincare.Defs.TorusModulatedLaw
public import RieszPoincare.Defs.TorusLiteralModulatedLaw

@[expose] public section

set_option autoImplicit false

/-!
# Agreement of the expanded and literal torus modulated laws

Provider for the frozen `RieszPoincareDraft.torusModulatedLaw_agree_DRAFT` (source main
L1704–L1745, splitting identity (3.6)).  With `μ = e^m` continuous on the compact torus and
`g = RieszKernel d s a 0` (measurable, `L¹`, even, junk value `g 0 = 0`):
* the literal weight `e^{-βN F_N}` equals the expanded weight
  `e^{-β(H_N - Σ (g*μ)(x_i) + N/2 ∫ μ (g*μ))}` at every configuration (`TorusPairing`);
* the literal weight is `0` on collisions (`β ≠ 0`), a Haar-null set;
* `⊗ (μ dx) = (∏ μ(x_i)) dX`, so both laws are `dX`-densities with the same normalized
  weight.
The convexity hypothesis and the normalization `∫ e^m = 1` are not needed.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RieszPoincare.Providers.Convex

open RieszPoincareDraft

/-- Normalized tilts of `P dX` by a.e.-equal weights agree with the `dX`-density form. -/
theorem withDensity_normalized_eq {Ω : Type*} [MeasurableSpace Ω] (V : Measure Ω)
    (P W w : Ω → ℝ) (hP0 : ∀ x, 0 ≤ P x) (hPm : Measurable fun x => ENNReal.ofReal (P x))
    (hWm : Measurable W) (hw : w =ᵐ[V] W) :
    V.withDensity (fun X => ENNReal.ofReal (W X * P X / ∫ Y, W Y * P Y ∂V)) =
      (V.withDensity fun X => ENNReal.ofReal (P X)).withDensity
        (fun X => ENNReal.ofReal (w X / ∫ Y, w Y ∂(V.withDensity fun X => ENNReal.ofReal (P X)))) := by
  set R := V.withDensity fun X => ENNReal.ofReal (P X) with hR
  have hwR : w =ᵐ[R] W := (withDensity_absolutelyContinuous V _).ae_le hw
  have h1 : (fun X => ENNReal.ofReal (w X / ∫ Y, w Y ∂R)) =ᵐ[R]
      (fun X => ENNReal.ofReal (W X / ∫ Y, W Y ∂R)) := by
    filter_upwards [hwR] with X hX
    rw [hX, integral_congr_ae hwR]
  rw [withDensity_congr_ae h1]
  have hZ : ∫ Y, W Y ∂R = ∫ Y, W Y * P Y ∂V := by
    rw [hR, integral_withDensity_eq_integral_toReal_smul hPm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hP0 Y), mul_comm]
  have hm2 : Measurable fun X => ENNReal.ofReal (W X / ∫ Y, W Y * P Y ∂V) :=
    ENNReal.measurable_ofReal.comp (hWm.div_const _)
  rw [hZ, hR, ← withDensity_mul _ hPm hm2]
  congr 1
  funext X
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hP0 X)]
  congr 1
  ring

/-- Provider for `RieszPoincareDraft.torusModulatedLaw_agree_DRAFT` (identical type). -/
theorem torusModulatedLaw_agree (d : ℕ) (hd : 2 ≤ d) (s a κ : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
    ∀ m : UnitAddTorus (Fin d) → ℝ, Continuous m →
      ∫ x, Real.exp (m x) = 1 →
      ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin d) => m (torusProj d x) + κ / 2 * ‖x‖ ^ 2) →
      TorusModulatedLaw (N := N) (fun x => Real.exp (m x)) s a β =
        TorusLiteralModulatedLaw (N := N) (fun x => Real.exp (m x)) s a β := by
  intro N hN β _hβ m hm _hnorm _hconv
  have hN0 : N ≠ 0 := by omega
  set μ : UnitAddTorus (Fin d) → ℝ := fun x => Real.exp (m x) with hμ_def
  have hμc : Continuous μ := Real.continuous_exp.comp hm
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => (Real.exp_pos _).le
  obtain ⟨hgm, hgi, hge, -⟩ :=
    RieszPoincare.Providers.TorusKernel.rieszKernel_facts d hd s a hs hsd ha
  set g := RieszKernel d s a 0 with hg_def
  have hg0 : g 0 = 0 := by simp [g, RieszKernel]
  -- the expanded weight and its measurability
  set E : Configuration d N → ℝ := fun X => Real.exp (-β * (PairEnergy g X
    - (∑ i : Fin N, BackgroundPotential g μ (X i)) + (N : ℝ) * (BackgroundPairMean g μ / 2)))
    with hE_def
  have hVc : Continuous (BackgroundPotential g μ) := by
    obtain ⟨M, hM⟩ := exists_bound hμc
    exact BddAbove.continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
      ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩ hμc hgi
  have hEm : Measurable E := by
    refine Measurable.exp (measurable_const.mul ?_)
    refine ((RieszPoincare.Providers.TorusKernel.pairEnergy_measurable g hgm).sub ?_).add
      measurable_const
    exact Finset.measurable_fun_sum _ fun i _ => hVc.measurable.comp (measurable_pi_apply i)
  have hPm : Measurable fun X : Configuration d N => ENNReal.ofReal (ProductDensity μ X) :=
    ENNReal.measurable_ofReal.comp
      (Finset.measurable_fun_prod _ fun i _ => hμc.measurable.comp (measurable_pi_apply i))
  -- the literal weight agrees with `E` off the (null) collision set
  have hw : (fun X : Configuration d N => if β = 0 then (1 : ℝ) else
      if ∃ i j : Fin N, i ≠ j ∧ X i = X j then 0 else
        Real.exp (-β * (N : ℝ) * TorusModulatedEnergy μ s a X)) =ᵐ[volume] E := by
    have hnull := volume_collision_null (d := d) (by omega) N
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with X hX
    by_cases hβ0 : β = 0
    · simp [hβ0, E]
    · rw [if_neg hβ0, if_neg hX, neg_mul_energy_eq hg_def hg0 hgm hgi hge hμc hμ0 hN0]
  -- unfold both laws
  unfold TorusModulatedLaw TorusLiteralModulatedLaw NormalizedTilt
  simp only []
  rw [pi_withDensity_ofReal hμc hμ0]
  exact withDensity_normalized_eq volume (ProductDensity μ) E _
    (fun X => Finset.prod_nonneg fun i _ => hμ0 _) hPm hEm hw

end RieszPoincare.Providers.Convex
