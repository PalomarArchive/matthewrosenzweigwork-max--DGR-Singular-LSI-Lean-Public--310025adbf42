module

public import Mathlib
public import UniformLSI.Lib.ReplGap.Basic
public import UniformLSI.Lib.SmallStrength.Defs
public import UniformLSI.Lib.GlobalPI.Basic

/-!
# Bridge between the Gibbs law `repLaw` and the pinned law with no pins

For `k = N`, `J = 0`, `v = (β/N) g`, the pinned law of `v` is the Gibbs law `repLaw g β q`.
We also record that `repLaw` is a probability measure, for pointwise and for a.e. reference bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.CoreFact

open UniformLSI UniformLSI.Lib.SmallStrength UniformLSI.Lib.ReplGap

noncomputable section

theorem pairEnergy_const_mul {d N : ℕ} (c : ℝ) (g : Torus d → ℝ) (X : Config d N) :
    pairEnergy (fun x => c * g x) X = c * pairEnergy g X := by
  unfold pairEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem gibbsWeight_eq_pinnedWeight {d N : ℕ} (g : Torus d → ℝ) (β : ℝ)
    (q : Fin N → Torus d → ℝ) (pin : Fin 0 → Torus d) (γ : Fin 0 → ℝ) (X : Config d N) :
    gibbsWeight g β q X = pinnedWeight (k := N) (J := 0) (fun x => β / N * g x) γ pin q X := by
  unfold gibbsWeight pinnedWeight pinEnergy
  rw [pairEnergy_const_mul]
  simp

/-- The Gibbs law `repLaw g β q` is the pinned law with no pins and kernel `(β/N) g`. -/
theorem repLaw_eq_pinnedLaw {d N : ℕ} (g : Torus d → ℝ) (hgm : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (β : ℝ) (hβ : 0 ≤ β) (q : Fin N → Torus d → ℝ)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i x, 0 ≤ q i x) (M : ℝ) (hqM : ∀ i x, q i x ≤ M)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1)
    (pin : Fin 0 → Torus d) (γ : Fin 0 → ℝ) :
    repLaw g β q = pinnedLaw (k := N) (J := 0) (fun x => β / N * g x) γ pin q := by
  have hZ := Zp_pos (N := N) hgm hg0 hβ hqm hq0 hqM hq1
  have hb := bm_gibbsWeight (N := N) hgm hg0 hβ hqm hq0 hqM
  have hw : ∀ X : Config d N, pinnedWeight (k := N) (J := 0) (fun x => β / N * g x) γ pin q X =
      gibbsWeight g β q X := fun X => (gibbsWeight_eq_pinnedWeight g β q pin γ X).symm
  have hpm : pinnedMeasure (k := N) (J := 0) (fun x => β / N * g x) γ pin q =
      (configHaar d N).withDensity fun X => ENNReal.ofReal (gibbsWeight g β q X) := by
    unfold pinnedMeasure
    simp only [hw]
  have hun : pinnedMeasure (k := N) (J := 0) (fun x => β / N * g x) γ pin q Set.univ =
      ENNReal.ofReal (Zp g β q) := by
    rw [hpm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hb.integrable
        (Filter.Eventually.of_forall fun X => gibbsWeight_nonneg hq0 X)]
  unfold pinnedLaw
  rw [hun, hpm, ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hZ).ne')]
  unfold repLaw
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  show ENNReal.ofReal (gibbsWeight g β q X / Zp g β q) = _
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv, mul_comm]

theorem repLaw_isProbabilityMeasure {d N : ℕ} (g : Torus d → ℝ) (hgm : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (β : ℝ) (hβ : 0 ≤ β) (q : Fin N → Torus d → ℝ)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i x, 0 ≤ q i x) (M : ℝ) (hqM : ∀ i x, q i x ≤ M)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    IsProbabilityMeasure (repLaw g β q) :=
  repLaw_isProbability' hgm hg0 hβ hqm hq0 hqM hq1

/-- The clamp of a density with a.e. bounds. -/
theorem clamp_facts {d N : ℕ} (q : Fin N → Torus d → ℝ) (hqm : ∀ i, Measurable (q i)) (M : ℝ)
    (hqb : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x ∧ q i x ≤ M)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    ∃ q' : Fin N → Torus d → ℝ, (∀ i, Measurable (q' i)) ∧ (∀ i x, 0 ≤ q' i x) ∧
      (∀ i x, q' i x ≤ max M 0) ∧ (∀ i, q i =ᵐ[torusHaar d] q' i) ∧
      (∀ i, ∫ x, q' i x ∂torusHaar d = 1) := by
  refine ⟨fun i x => max 0 (min (q i x) M), fun i => ?_, fun i x => le_max_left _ _,
    fun i x => ?_, fun i => ?_, fun i => ?_⟩
  · exact measurable_const.max ((hqm i).min measurable_const)
  · exact max_le (le_max_right _ _) ((min_le_right _ _).trans (le_max_left _ _))
  · filter_upwards [hqb i] with x hx
    rw [min_eq_left hx.2, max_eq_right hx.1]
  · rw [← integral_congr_ae (g := fun x => max 0 (min (q i x) M)) ?_, hq1 i]
    filter_upwards [hqb i] with x hx
    rw [min_eq_left hx.2, max_eq_right hx.1]

theorem repLaw_isProbabilityMeasure_ae {d N : ℕ} (g : Torus d → ℝ) (hgm : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (β : ℝ) (hβ : 0 ≤ β) (q : Fin N → Torus d → ℝ)
    (hqm : ∀ i, Measurable (q i)) (M : ℝ)
    (hqb : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x ∧ q i x ≤ M)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    IsProbabilityMeasure (repLaw g β q) := by
  obtain ⟨q', hm, h0, hM, hae, h1⟩ := clamp_facts q hqm M hqb hq1
  rw [GlobalPI.repLaw_congr_ae g β hae]
  exact repLaw_isProbabilityMeasure g hgm hg0 β hβ q' hm h0 (max M 0) hM h1

end

end UniformLSI.Lib.CoreFact

end
