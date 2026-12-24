module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Frozen.PairEnergy
public import UniformLSI.Frozen.GibbsWeight
public import UniformLSI.Lib.Port.FourierUniqueness

/-!
# Collision-point independence of the Gibbs weight

Public Lib lemmas (namespace `UniformLSI.Lib.Port`): `configHaar_pairDiagonal`,
`gibbsWeight_ae_congr_off_diagonal`, `withDensity_gibbsWeight_congr`.
-/

@[expose] public section

open MeasureTheory

namespace UniformLSI.Lib.Port

open UniformLSI

instance instIsProbabilityMeasureConfigHaar {d N : ℕ} : IsProbabilityMeasure (configHaar d N) := by
  unfold configHaar; infer_instance

/-- Haar measure on the circle has no atoms. -/
instance instNullSingletonClassHaarAddCircle : NullSingletonClass (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  have h : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  refine ⟨fun x => ?_⟩
  rw [← h]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) bot_le
  calc (volume : Measure UnitAddCircle) {x}
      ≤ volume (Metric.closedBall x ((δ : ℝ) / 2)) :=
        measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by positivity)))
    _ = ENNReal.ofReal (min 1 (2 * ((δ : ℝ) / 2))) := AddCircle.volume_closedBall (T := 1) _
    _ ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal (by
        rw [mul_div_cancel₀ _ two_ne_zero]; exact min_le_right _ _)
    _ = 0 + δ := by simp

theorem torusHaar_nullSingleton {d : ℕ} (hd : 1 ≤ d) : NullSingletonClass (torusHaar d) := by
  unfold torusHaar
  exact Measure.pi_nullSingletonClass ⟨0, hd⟩

/-- Each pair diagonal `{X | X i = X j}`, `i ≠ j`, is `m^{⊗N}`-null. -/
theorem configHaar_pairDiagonal {d N : ℕ} (hd : 1 ≤ d) {i j : Fin N} (hij : i ≠ j) :
    configHaar d N {X | X i = X j} = 0 := by
  have hns := torusHaar_nullSingleton hd
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => UniformLSI.Torus d) (fun k => k = i)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => torusHaar d) (fun k => k = i)
  have hji : ¬ j = i := fun h => hij h.symm
  let S : Set (({k // k = i} → UniformLSI.Torus d) × ({k // ¬ k = i} → UniformLSI.Torus d)) :=
    {p | p.1 ⟨i, rfl⟩ = p.2 ⟨j, hji⟩}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_fst)
      ((measurable_pi_apply _).comp measurable_snd)
  have hpre : {X : UniformLSI.Config d N | X i = X j} = e ⁻¹' S := by
    ext X; rfl
  unfold configHaar
  rw [hpre, hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply hS]
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  rw [show Prod.mk a ⁻¹' S =
      (fun b : {k // ¬ k = i} → UniformLSI.Torus d => b ⟨j, hji⟩) ⁻¹' ({a ⟨i, rfl⟩} : Set (UniformLSI.Torus d)) by
        ext b; simp [S, eq_comm]]
  exact Measure.pi_eval_preimage_null _ (measure_singleton _)

/-- Weights of two kernels agreeing off `0` agree `configHaar`-a.e. -/
theorem gibbsWeight_ae_congr_off_diagonal {d N : ℕ} (hd : 1 ≤ d) (g g' : Torus d → ℝ)
    (hgg' : ∀ x, x ≠ 0 → g x = g' x) (β : ℝ) (q : Fin N → Torus d → ℝ) :
    ∀ᵐ X ∂configHaar d N, gibbsWeight g β q X = gibbsWeight g' β q X := by
  have hnull : ∀ᵐ X ∂configHaar d N, ∀ i j : Fin N, i ≠ j → X i ≠ X j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · have := configHaar_pairDiagonal hd hij
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with X hX _ h
      exact hX h
  filter_upwards [hnull] with X hX
  unfold gibbsWeight pairEnergy
  congr 3
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hlt
  · exact hgg' _ (sub_ne_zero.mpr (hX i j hlt.ne))
  · rfl

/-- The normalized Gibbs density measure does not depend on the kernel's value at `0`. -/
theorem withDensity_gibbsWeight_congr {d N : ℕ} (hd : 1 ≤ d) (g g' : Torus d → ℝ)
    (hgg' : ∀ x, x ≠ 0 → g x = g' x) (β : ℝ) (q : Fin N → Torus d → ℝ) :
    (configHaar d N).withDensity (fun X =>
      ENNReal.ofReal (gibbsWeight g β q X / ∫ Y, gibbsWeight g β q Y ∂configHaar d N)) =
    (configHaar d N).withDensity (fun X =>
      ENNReal.ofReal (gibbsWeight g' β q X / ∫ Y, gibbsWeight g' β q Y ∂configHaar d N)) := by
  have hae := gibbsWeight_ae_congr_off_diagonal hd g g' hgg' β q
  rw [integral_congr_ae hae]
  refine withDensity_congr_ae ?_
  filter_upwards [hae] with X hX
  rw [hX]

end UniformLSI.Lib.Port
