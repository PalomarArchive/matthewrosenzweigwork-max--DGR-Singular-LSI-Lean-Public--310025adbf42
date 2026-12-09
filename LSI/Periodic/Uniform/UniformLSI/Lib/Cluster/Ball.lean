module

public import Mathlib
public import UniformLSI.Lib.PosSplit.Gauss
public import UniformLSI.Lib.PosSplit.ShortProfile

/-!
# Volume of torus balls

`torusHaar {z : torusDist (y - z) ≤ ρ} ≤ (2ρ)^d`, as the bound on `∫ 1[dist ≤ ρ]`.
-/

@[expose] public section

open MeasureTheory Finset UniformLSI UniformLSI.Lib.PosSplit
open scoped ENNReal

namespace UniformLSI.Lib.Cluster

noncomputable section

/-- The normalized Haar measure of an arc of the circle. -/
theorem haar_closedBall_le (y : UnitAddCircle) (ρ : ℝ) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) (Metric.closedBall y ρ) ≤ ENNReal.ofReal (2 * ρ) := by
  have h := AddCircle.volume_closedBall (T := (1:ℝ)) (x := y) ρ
  have h2 : (MeasureTheory.volume : Measure UnitAddCircle) = (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  rw [h2] at h
  rw [h]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

theorem torusHaar_near_le {d : ℕ} (y : Torus d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ z, (if torusDist (y - z) ≤ ρ then (1 : ℝ≥0∞) else 0) ∂torusHaar d ≤
      ENNReal.ofReal ((2 * ρ) ^ d) := by
  have hmeas : MeasurableSet {z : Torus d | torusDist (y - z) ≤ ρ} :=
    measurableSet_le (continuous_torusDist.measurable.comp (measurable_const.sub measurable_id))
      measurable_const
  have e : (fun z : Torus d => if torusDist (y - z) ≤ ρ then (1 : ℝ≥0∞) else 0) =
      {z : Torus d | torusDist (y - z) ≤ ρ}.indicator (fun _ => 1) := by
    funext z; simp [Set.indicator_apply]
  rw [e, lintegral_indicator hmeas, setLIntegral_const, one_mul]
  have hsub : {z : Torus d | torusDist (y - z) ≤ ρ} ⊆
      Set.pi Set.univ (fun j => Metric.closedBall (y j) ρ) := by
    intro z hz j _
    simp only [Set.mem_ofPred_eq] at hz
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    have h1 : ‖(y - z) j‖ ^ 2 ≤ torusDist (y - z) ^ 2 := by
      rw [torusDist_sq]
      exact Finset.single_le_sum (f := fun j => ‖(y - z) j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
    have h2 : ‖(y - z) j‖ ≤ torusDist (y - z) := by
      exact le_of_sq_le_sq h1 (torusDist_nonneg _) |> fun h => by simpa using h
    exact h2.trans hz
  calc torusHaar d {z : Torus d | torusDist (y - z) ≤ ρ}
      ≤ torusHaar d (Set.pi Set.univ (fun j => Metric.closedBall (y j) ρ)) := measure_mono hsub
    _ = ∏ j : Fin d, (AddCircle.haarAddCircle : Measure UnitAddCircle) (Metric.closedBall (y j) ρ) := by
        unfold torusHaar
        rw [Measure.pi_pi]
    _ ≤ ∏ j : Fin d, ENNReal.ofReal (2 * ρ) :=
        Finset.prod_le_prod (fun j _ => haar_closedBall_le (y j) ρ)
    _ = ENNReal.ofReal ((2 * ρ) ^ d) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact (ENNReal.ofReal_pow (by positivity) d).symm

end

end UniformLSI.Lib.Cluster

end
