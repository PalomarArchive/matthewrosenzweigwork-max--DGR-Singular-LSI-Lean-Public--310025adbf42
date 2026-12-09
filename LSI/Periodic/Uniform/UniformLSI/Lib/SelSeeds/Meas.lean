module

public import Mathlib
public import UniformLSI.Lib.SelSeeds.Score
public import UniformLSI.Lib.SelSeeds.Grad

/-!
# Measurability of the row quantities

`rowAfter` is Lipschitz in the values, hence the seed scores, seed probabilities, row tails,
mark counts and `M₀` are measurable; the marks of `i` do not depend on `x_i`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.SelSeeds

open UniformLSI UniformLSI.Lib.Seeds UniformLSI.Lib.GroundState

noncomputable section

section Meas

theorem continuous_rowAfter {ι : Type*} [Fintype ι] (k : ℕ) (S : Finset ι) :
    Continuous fun v : ι → ℝ => rowAfter k S v := by
  classical
  have h : LipschitzWith (Real.toNNReal S.card) fun v : ι → ℝ => rowAfter k S v := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (Nat.cast_nonneg _)]
    refine abs_rowAfter_sub_le k S dist_nonneg fun j _ => ?_
    rw [← Real.dist_eq]
    exact dist_le_pi_dist u v j
  exact h.continuous

variable {d N : ℕ} {G : Torus d → ℝ} (hGm : Measurable G)

include hGm in
theorem measurable_pairVal (lam : ℝ) (i j : Fin N) :
    Measurable fun X : Config d N => lam * G (X i - X j) :=
  measurable_const.mul (hGm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))

include hGm in
theorem measurable_seedScore (lam L : ℝ) {T : ℝ} (hT : 0 < T) (k : ℕ) (i : Fin N) :
    Measurable fun X : Config d N => seedScore G lam L T k X i := by
  simp_rw [seedScore_eq G lam L hT]
  refine (continuous_rowAfter k _).measurable.comp (Measurable.of_eval fun j => ?_)
  exact measurable_const.sub (((measurable_pairVal hGm lam i j).min measurable_const).div_const
    _).neg.exp

include hGm in
theorem measurable_seedProb {θ : ℝ → ℝ} (hθ : Continuous θ) (lam L : ℝ) {T : ℝ} (hT : 0 < T)
    (k : ℕ) (i : Fin N) :
    Measurable fun X : Config d N => seedProb θ G lam L T k X i :=
  hθ.measurable.comp (measurable_seedScore hGm lam L hT k i)

include hGm in
theorem measurable_rowTail (lam : ℝ) (k : ℕ) (S : Finset (Fin N)) (i : Fin N) :
    Measurable fun X : Config d N => rowTail G lam k S X i :=
  (continuous_rowAfter k _).measurable.comp
    (Measurable.of_eval fun j => measurable_pairVal hGm lam i j)

include hGm in
theorem measurable_bigRows (lam : ℝ) (k : ℕ) (T₀ : ℝ) :
    Measurable fun X : Config d N => (bigRows G lam k T₀ X : ℝ) := by
  classical
  have e : ∀ X : Config d N, (bigRows G lam k T₀ X : ℝ) =
      ∑ j, if T₀ < rowTail G lam (k - 1) Finset.univ X j then (1 : ℝ) else 0 := fun X => by
    unfold bigRows
    rw [Finset.natCast_card_filter]
  simp_rw [e]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt measurable_const (measurable_rowTail hGm lam (k - 1) _ j)

include hGm in
theorem measurable_card_marked (lam : ℝ) (k : ℕ) (T₀ : ℝ) (i : Fin N) :
    Measurable fun X : Config d N => ((marked G lam k T₀ X i).card : ℝ) := by
  classical
  have e : ∀ X : Config d N, ((marked G lam k T₀ X i).card : ℝ) =
      ∑ j ∈ Finset.univ.erase i,
        if T₀ < rowTail G lam (k - 1) (Finset.univ.erase i) X j then (1 : ℝ) else 0 := fun X => by
    unfold marked
    rw [Finset.natCast_card_filter]
  simp_rw [e]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt measurable_const (measurable_rowTail hGm lam (k - 1) _ j)

/-- The marks of `i` depend only on the exterior of `i`. -/
theorem marked_update (lam : ℝ) (k : ℕ) (T₀ : ℝ) (X : Config d N) (i : Fin N) (z : Torus d) :
    marked G lam k T₀ (Function.update X i z) i = marked G lam k T₀ X i := by
  classical
  unfold marked
  refine Finset.filter_congr fun j hj => ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  unfold rowTail
  rw [rowAfter_congr (k - 1) (w := fun l => lam * G (X j - X l)) fun l hl => ?_]
  have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
  rw [Function.update_of_ne hji, Function.update_of_ne hli]

theorem markPot_update (lam : ℝ) (k : ℕ) (T₀ : ℝ) (X : Config d N) (i : Fin N) (z w : Torus d) :
    markPot G lam k T₀ (Function.update X i z) i w = markPot G lam k T₀ X i w := by
  unfold markPot
  rw [marked_update]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_filter _ hj)
  rw [Function.update_of_ne hji]

/-- The cover gradient of any function is measurable. -/
theorem measurable_covGrad (F : Config d N → ℝ) : Measurable (covGrad F) := by
  unfold covGrad gradient
  exact ((InnerProductSpace.toDual ℝ (Cover d N)).symm.continuous.measurable.comp
    (measurable_fderiv ℝ (F ∘ coverProj))).comp Calculus.measurable_coverRep

end Meas

end

end UniformLSI.Lib.SelSeeds

end
