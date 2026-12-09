module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Lib.Core.CoverMeasure

/-!
# The smooth periodic surrogate `S(x) = ∑ₖ sin²(π xₖ)` of `|x|²`

`S` is continuous on the torus, `S ≥ 4 ∑ₖ ‖xₖ‖²` (Jordan's inequality), so `S x = 0 ↔ x = 0`,
and the sublevel sets satisfy `m{S ≤ ε} ≤ (√ε)^d`.
-/

@[expose] public section

open MeasureTheory Real

namespace UniformLSI.Lib.Core

open UniformLSI

variable {d : ℕ}

/-- `sin²(π t)`. -/
noncomputable def sinSq (t : ℝ) : ℝ := Real.sin (π * t) ^ 2

theorem sinSq_periodic : Function.Periodic sinSq 1 := by
  intro t
  simp [sinSq, mul_add, Real.sin_add_pi]

theorem sinSq_nonneg (t : ℝ) : 0 ≤ sinSq t := sq_nonneg _

theorem continuous_sinSq : Continuous sinSq :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2

/-- `sin²(π ·)` on the unit circle. -/
noncomputable def circSq : UnitAddCircle → ℝ := sinSq_periodic.lift

theorem circSq_coe (t : ℝ) : circSq (t : UnitAddCircle) = sinSq t :=
  sinSq_periodic.lift_coe t

theorem circSq_nonneg (θ : UnitAddCircle) : 0 ≤ circSq θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H t => rw [circSq_coe]; exact sinSq_nonneg t

theorem continuous_circSq : Continuous circSq :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 continuous_sinSq

/-- Jordan's inequality on the circle: `4 ‖θ‖² ≤ sin²(π θ)`. -/
theorem four_mul_norm_sq_le_circSq (θ : UnitAddCircle) : 4 * ‖θ‖ ^ 2 ≤ circSq θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    change 4 * ‖(t : UnitAddCircle)‖ ^ 2 ≤ circSq (t : UnitAddCircle)
    rw [circSq_coe, UnitAddCircle.norm_eq]
    set u := t - round t with hu
    have hu2 : |u| ≤ 1 / 2 := abs_sub_round t
    have hper : sinSq t = sinSq |u| := by
      have h1 : sinSq t = sinSq u := by
        rw [hu]
        have := sinSq_periodic.sub_int_mul_eq (x := t) (round t)
        simpa using this.symm
      rw [h1]
      rcases abs_choice u with h | h
      · rw [h]
      · rw [h, sinSq, sinSq, mul_neg, Real.sin_neg, neg_sq]
    rw [hper, sinSq]
    have hj := Real.mul_le_sin (x := π * |u|) (by positivity) (by nlinarith [Real.pi_pos])
    have h2 : 2 / π * (π * |u|) = 2 * |u| := by field_simp
    rw [h2] at hj
    have h0 : 0 ≤ 2 * |u| := by positivity
    nlinarith

/-- The surrogate `S` on the torus. -/
noncomputable def sTor (x : Torus d) : ℝ := ∑ k, circSq (x k)

theorem sTor_nonneg (x : Torus d) : 0 ≤ sTor x :=
  Finset.sum_nonneg fun k _ => circSq_nonneg (x k)

theorem continuous_sTor : Continuous (sTor : Torus d → ℝ) :=
  continuous_finsetSum _ fun k _ => continuous_circSq.comp (continuous_apply k)

theorem sTor_zero : sTor (0 : Torus d) = 0 := by
  unfold sTor
  refine Finset.sum_eq_zero fun k _ => ?_
  have : (0 : Torus d) k = ((0 : ℝ) : UnitAddCircle) := by simp
  rw [this, circSq_coe]
  simp [sinSq]

theorem circSq_le_sTor (x : Torus d) (k : Fin d) : circSq (x k) ≤ sTor x :=
  Finset.single_le_sum (f := fun k => circSq (x k)) (fun k _ => circSq_nonneg (x k))
    (Finset.mem_univ k)

theorem eq_zero_of_sTor_eq_zero {x : Torus d} (hx : sTor x = 0) : x = 0 := by
  funext k
  have h1 : circSq (x k) = 0 :=
    le_antisymm ((circSq_le_sTor x k).trans hx.le) (circSq_nonneg _)
  have h2 := four_mul_norm_sq_le_circSq (x k)
  rw [h1] at h2
  have : ‖x k‖ = 0 := by nlinarith [norm_nonneg (x k)]
  simpa using this

theorem sTor_pos_of_ne_zero {x : Torus d} (hx : x ≠ 0) : 0 < sTor x :=
  lt_of_le_of_ne (sTor_nonneg x) fun h => hx (eq_zero_of_sTor_eq_zero h.symm)

/-- Sublevel sets of `sin²(π ·)` on the circle. -/
theorem haar_circSq_le (ε : ℝ) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) {θ | circSq θ ≤ ε} ≤
      ENNReal.ofReal (√ε) := by
  rw [← volume_unitAddCircle]
  have hsub : {θ : UnitAddCircle | circSq θ ≤ ε} ⊆ Metric.closedBall 0 (√ε / 2) := by
    intro θ hθ
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : (2 * ‖θ‖) ^ 2 ≤ ε := by
      have := four_mul_norm_sq_le_circSq θ
      simp only [Set.mem_ofPred_eq] at hθ
      nlinarith
    have h2 := Real.abs_le_sqrt h1
    rw [abs_of_nonneg (by positivity)] at h2
    linarith
  refine (measure_mono hsub).trans ?_
  rw [AddCircle.volume_closedBall]
  exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (le_of_eq (by ring)))

/-- **Sublevel sets of the surrogate:** `m{S ≤ ε} ≤ (√ε)^d`. -/
theorem torusHaar_sTor_le (ε : ℝ) :
    torusHaar d {x | sTor x ≤ ε} ≤ ENNReal.ofReal (√ε) ^ d := by
  have hsub : {x : Torus d | sTor x ≤ ε} ⊆
      Set.univ.pi fun _ : Fin d => {θ : UnitAddCircle | circSq θ ≤ ε} := by
    intro x hx k _
    exact (circSq_le_sTor x k).trans hx
  refine (measure_mono hsub).trans ?_
  unfold torusHaar
  rw [Measure.pi_pi]
  calc ∏ _k : Fin d, (AddCircle.haarAddCircle : Measure UnitAddCircle) {θ | circSq θ ≤ ε}
      ≤ ∏ _k : Fin d, ENNReal.ofReal (√ε) := Finset.prod_le_prod fun k _ => haar_circSq_le ε
    _ = ENNReal.ofReal (√ε) ^ d := by simp

theorem torusHaar_sTor_le_real (ε : ℝ) :
    (torusHaar d {x | sTor x ≤ ε}).toReal ≤ √ε ^ d := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  exact torusHaar_sTor_le ε

end UniformLSI.Lib.Core
