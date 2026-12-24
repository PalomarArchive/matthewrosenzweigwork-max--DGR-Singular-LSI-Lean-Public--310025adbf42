module

public import Mathlib
public import UniformLSI.Lib.Cluster.Defs
public import UniformLSI.Lib.ReplGap.Basic
public import UniformLSI.Lib.Gibbs.WellDefined

/-!
# One-site factorization of the Gibbs weight (non-even kernels)

For an arbitrary kernel `S` the weight at `X^{k→z}` factors as `restW k X · siteWtO X k z`, where
the ordered site potential uses `S(z - x_j)` for `j > k` and `S(x_j - z)` for `j < k`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Cluster

open UniformLSI UniformLSI.Lib.ReplGap

noncomputable section

variable {d N : ℕ}

theorem inv_facts (c : Torus d) (S : Torus d → ℝ) (hS : Integrable S (torusHaar d)) :
    Integrable (fun z => S (z - c)) (torusHaar d) ∧ Integrable (fun z => S (c - z)) (torusHaar d) ∧
    ∫ z, S (z - c) ∂torusHaar d = ∫ z, S z ∂torusHaar d ∧
    ∫ z, S (c - z) ∂torusHaar d = ∫ z, S z ∂torusHaar d := by
  have : (torusHaar d).IsAddHaarMeasure := by unfold torusHaar; infer_instance
  have : (torusHaar d).Regular := inferInstance
  have : (torusHaar d).IsNegInvariant := inferInstance
  exact ⟨hS.comp_sub_right c, hS.comp_sub_left c, integral_sub_right_eq_self S c,
    integral_sub_left_eq_self S (torusHaar d) c⟩

/-- Ordered one-site potential `λ ∑_{j ≠ k} [S(z - x_j) if k < j else S(x_j - z)]`. -/
def sitePotO (S : Torus d → ℝ) (β : ℝ) (X : Config d N) (k : Fin N) (z : Torus d) : ℝ :=
  β / N * ∑ j ∈ Finset.univ.erase k, (if k < j then S (z - X j) else S (X j - z))

/-- `q_k(z) e^{-U_k^X(z)}`. -/
def siteWtO (S : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (X : Config d N) (k : Fin N)
    (z : Torus d) : ℝ :=
  q k z * Real.exp (-sitePotO S β X k z)

theorem sum_erase_ord (i : Fin N) (F G : Fin N → ℝ) :
    ∑ j ∈ Finset.univ.erase i, (if i < j then F j else G j) =
      (∑ j, if i < j then F j else 0) + ∑ j, if j < i then G j else 0 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [lt_self_iff_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]

theorem pairEnergy_update_ord (S : Torus d → ℝ) (i : Fin N) (X : Config d N) (z : Torus d) :
    pairEnergy S (Function.update X i z) =
      restPE S i X + ∑ j ∈ Finset.univ.erase i, (if i < j then S (z - X j) else S (X j - z)) := by
  have key : ∀ a b : Fin N,
      (if a < b then S (Function.update X i z a - Function.update X i z b) else 0) =
        (if a < b ∧ a ≠ i ∧ b ≠ i then S (X a - X b) else 0) +
          ((if a = i then (if i < b then S (z - X b) else 0) else 0) +
            (if b = i then (if a < i then S (X a - z) else 0) else 0)) := by
    intro a b
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha; subst hb; simp
    · subst ha
      simp [hb]
    · subst hb
      by_cases hab : a < b
      · simp [ha, hab]
      · simp [ha, hab]
    · simp [ha, hb]
  unfold pairEnergy restPE
  simp_rw [key, Finset.sum_add_distrib]
  rw [sum_erase_ord i (fun j => S (z - X j)) (fun j => S (X j - z))]
  congr 1
  have h1 : (∑ a : Fin N, ∑ b : Fin N, if a = i then (if i < b then S (z - X b) else 0) else 0) =
      ∑ b, if i < b then S (z - X b) else 0 := by
    rw [Finset.sum_comm]
    simp
  have h2 : (∑ a : Fin N, ∑ b : Fin N, if b = i then (if a < i then S (X a - z) else 0) else 0) =
      ∑ a, if a < i then S (X a - z) else 0 := by
    simp
  rw [h1, h2]

theorem gibbsWeight_update_ord (S : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (i : Fin N)
    (X : Config d N) (z : Torus d) :
    gibbsWeight S β q (Function.update X i z) = restW S β q i X * siteWtO S β q X i z := by
  unfold gibbsWeight restW siteWtO sitePotO
  rw [pairEnergy_update_ord, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Function.update_self]
  have hp : ∏ k ∈ Finset.univ.erase i, q k (Function.update X i z k) =
      ∏ k ∈ Finset.univ.erase i, q k (X k) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hp, mul_add, Real.exp_add, neg_mul, neg_mul]
  ring

theorem sitePotO_nonneg {S : Torus d → ℝ} (hS0 : ∀ x, 0 ≤ S x) {β : ℝ} (hβ : 0 ≤ β)
    (X : Config d N) (k : Fin N) (z : Torus d) : 0 ≤ sitePotO S β X k z := by
  unfold sitePotO
  refine mul_nonneg (div_nonneg hβ (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ => ?_)
  split_ifs <;> exact hS0 _

theorem siteWtO_nonneg {S : Torus d → ℝ} {β : ℝ} {q : Fin N → Torus d → ℝ}
    (hq0 : ∀ i z, 0 ≤ q i z) (X : Config d N) (k : Fin N) (z : Torus d) :
    0 ≤ siteWtO S β q X k z :=
  mul_nonneg (hq0 k z) (Real.exp_pos _).le

theorem siteWtO_le {S : Torus d → ℝ} (hS0 : ∀ x, 0 ≤ S x) {β : ℝ} (hβ : 0 ≤ β)
    {q : Fin N → Torus d → ℝ} (hq0 : ∀ i z, 0 ≤ q i z) {qp : ℝ} (hqp : ∀ i z, q i z ≤ qp)
    (X : Config d N) (k : Fin N) (z : Torus d) : siteWtO S β q X k z ≤ qp :=
  (mul_le_of_le_one_right (hq0 k z)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (sitePotO_nonneg hS0 hβ X k z)))).trans (hqp k z)

theorem measurable_siteWtO {S : Torus d → ℝ} (hSm : Measurable S) {β : ℝ}
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i)) (X : Config d N) (k : Fin N) :
    Measurable (fun z => siteWtO S β q X k z) := by
  unfold siteWtO sitePotO
  refine (hqm k).mul (measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)).neg.exp
  by_cases h : k < j
  · simp only [h, ite_true]
    exact hSm.comp (measurable_id.sub measurable_const)
  · simp only [h, ite_false]
    exact hSm.comp (measurable_const.sub measurable_id)

end

end UniformLSI.Lib.Cluster

end
