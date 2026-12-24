module

public import Mathlib
public import UniformLSI.Lib.SmoothTransfer.Weights

/-!
# Mean empirical measures

For a bounded weight `w ≥ 0` with `P(w) > 0`, the probability measure
`r_w(E) = P(w ν_X(E)) / P(w)`, `ν_X = N⁻¹ Σ_i δ_{x_i}`, on the one-particle torus.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.SmoothTransfer

open UniformLSI UniformLSI.Lib.ReplGap

variable {d N : ℕ}

/-- `r_w = (N P(w))⁻¹ Σ_i (x_i)_# (w P)`. -/
noncomputable def empMeasure (P : Measure (Config d N)) (w : Config d N → ℝ) :
    Measure (Torus d) :=
  (ENNReal.ofReal (N * ∫ X, w X ∂P))⁻¹ •
    ∑ i : Fin N, (P.withDensity fun X => ENNReal.ofReal (w X)).map (fun X => X i)

section

variable {P : Measure (Config d N)} [IsFiniteMeasure P] {w : Config d N → ℝ}

theorem isFiniteMeasure_withDensity_bm (hw : BM w) :
    IsFiniteMeasure (P.withDensity fun X => ENNReal.ofReal (w X)) :=
  isFiniteMeasure_withDensity_ofReal hw.integrable.2

theorem isProbabilityMeasure_empMeasure (hN : 0 < N) (hw : BM w) (hw0 : ∀ X, 0 ≤ w X)
    (hpos : 0 < ∫ X, w X ∂P) : IsProbabilityMeasure (empMeasure P w) := by
  constructor
  unfold empMeasure
  have hu : (P.withDensity fun X => ENNReal.ofReal (w X)) Set.univ =
      ENNReal.ofReal (∫ X, w X ∂P) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hw.integrable (ae_of_all _ hw0)]
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp_rw [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ, Set.preimage_univ, hu]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine ENNReal.inv_mul_cancel ?_ ?_
  · exact mul_ne_zero (by exact_mod_cast hN.ne') (ENNReal.ofReal_pos.2 hpos).ne'
  · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top

theorem integral_empMeasure (hw : BM w) (hw0 : ∀ X, 0 ≤ w X) {φ : Torus d → ℝ}
    (hφ : Continuous φ) :
    ∫ x, φ x ∂empMeasure P w = (∫ X, w X * ∑ i, φ (X i) ∂P) / (N * ∫ X, w X ∂P) := by
  have := isFiniteMeasure_withDensity_bm (P := P) hw
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_continuous hφ
  have hint : ∀ i : Fin N, Integrable φ
      ((P.withDensity fun X => ENNReal.ofReal (w X)).map (fun X => X i)) := fun i =>
    Integrable.of_bound hφ.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have hwm : Measurable fun X => ENNReal.ofReal (w X) := ENNReal.measurable_ofReal.comp hw.1
  have hone : ∀ i : Fin N, ∫ x, φ x ∂(P.withDensity fun X => ENNReal.ofReal (w X)).map
      (fun X => X i) = ∫ X, w X * φ (X i) ∂P := fun i => by
    rw [integral_map (measurable_pi_apply i).aemeasurable hφ.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hwm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hw0 X)]
  have hbi : ∀ i : Fin N, Integrable (fun X => w X * φ (X i)) P := fun i =>
    (hw.mul ⟨hφ.measurable.comp (measurable_pi_apply i), M, fun X => hM _⟩).integrable
  unfold empMeasure
  rw [integral_smul_measure, integral_finsetSum_measure fun i _ => hint i]
  simp_rw [hone]
  rw [← integral_finsetSum _ fun i _ => hbi i, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hw0)), smul_eq_mul]
  simp_rw [← Finset.mul_sum]
  rw [inv_mul_eq_div]

end

end UniformLSI.Lib.SmoothTransfer
