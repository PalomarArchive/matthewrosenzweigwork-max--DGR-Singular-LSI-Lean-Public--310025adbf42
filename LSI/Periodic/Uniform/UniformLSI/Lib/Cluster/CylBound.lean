module

public import Mathlib
public import UniformLSI.Lib.Cluster.CylSite

/-!
# The one-site normalizer is bounded below (Jensen)

`∫ q_k(z) e^{-U_k^X(z)} dz ≥ e^{-B q₊ M}`, by the tangent line of the exponential and
`∫ q_k U_k^X ≤ q₊ ∫ U_k^X ≤ q₊ β ∫ S`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Cluster

open UniformLSI UniformLSI.Lib.ReplGap

noncomputable section

variable {d N : ℕ}

theorem siteSigma_ge {S : Torus d → ℝ} (hSm : Measurable S) (hS0 : ∀ x, 0 ≤ S x)
    (hSi : Integrable S (torusHaar d)) {M : ℝ} (hSM : ∫ x, S x ∂torusHaar d ≤ M)
    {β B : ℝ} (hβ : 0 ≤ β) (hβB : β ≤ B) {q : Fin N → Torus d → ℝ}
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i z, 0 ≤ q i z) {qp : ℝ} (hqp : ∀ i z, q i z ≤ qp)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) (X : Config d N) (k : Fin N) :
    ENNReal.ofReal (Real.exp (-(B * qp * M))) ≤
      ∫⁻ z, ENNReal.ofReal (siteWtO S β q X k z) ∂torusHaar d := by
  set U : Torus d → ℝ := fun z => sitePotO S β X k z with hU
  have hS0' : 0 ≤ ∫ x, S x ∂torusHaar d := integral_nonneg hS0
  have hqp0 : 0 ≤ qp := (hq0 k 0).trans (hqp k 0)
  have hB : 0 ≤ B := hβ.trans hβB
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by subst h; exact k.elim0
  -- integrability and integral of the potential
  have hterm : ∀ j ∈ Finset.univ.erase k,
      Integrable (fun z => if k < j then S (z - X j) else S (X j - z)) (torusHaar d) ∧
      ∫ z, (if k < j then S (z - X j) else S (X j - z)) ∂torusHaar d =
        ∫ x, S x ∂torusHaar d := by
    intro j _
    obtain ⟨h1, h2, h3, h4⟩ := inv_facts (X j) S hSi
    by_cases h : k < j
    · simp only [h, ite_true]; exact ⟨h1, h3⟩
    · simp only [h, ite_false]; exact ⟨h2, h4⟩
  have hUi : Integrable U (torusHaar d) := by
    unfold U sitePotO
    exact (integrable_finsetSum _ fun j hj => (hterm j hj).1).const_mul _
  have hUint : ∫ z, U z ∂torusHaar d ≤ β * ∫ x, S x ∂torusHaar d := by
    have : ∫ z, U z ∂torusHaar d =
        β / N * (((N : ℝ) - 1) * ∫ x, S x ∂torusHaar d) := by
      unfold U sitePotO
      rw [integral_const_mul, integral_finsetSum _ fun j hj => (hterm j hj).1,
        Finset.sum_congr rfl fun j hj => (hterm j hj).2]
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Nat.cast_sub (by omega)]
      simp
    rw [this]
    have hNp : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [div_mul_eq_mul_div, div_le_iff₀ hNp]
    have : β * (((N : ℝ) - 1) * ∫ x, S x ∂torusHaar d) ≤ β * (N * ∫ x, S x ∂torusHaar d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hS0') hβ
    linarith
  set m : ℝ := B * qp * M with hm
  have hqU : ∫ z, q k z * U z ∂torusHaar d ≤ m := by
    have h1 : ∫ z, q k z * U z ∂torusHaar d ≤ ∫ z, qp * U z ∂torusHaar d :=
      integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (hq0 k z)
        (sitePotO_nonneg hS0 hβ X k z)) (hUi.const_mul qp)
        (Eventually.of_forall fun z => mul_le_mul_of_nonneg_right (hqp k z)
          (sitePotO_nonneg hS0 hβ X k z))
    rw [integral_const_mul] at h1
    refine h1.trans ?_
    rw [hm, mul_comm B qp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hUint.trans (mul_le_mul hβB hSM hS0' hB)) hqp0
  have hqi : Integrable (q k) (torusHaar d) :=
    Integrable.of_bound (hqm k).aestronglyMeasurable qp
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (hq0 k z)]; exact hqp k z)
  have hqUi : Integrable (fun z => q k z * U z) (torusHaar d) := by
    refine (hUi.const_mul qp).mono' ((hqm k).aestronglyMeasurable.mul hUi.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (hq0 k z) (sitePotO_nonneg hS0 hβ X k z))]
      exact mul_le_mul_of_nonneg_right (hqp k z) (sitePotO_nonneg hS0 hβ X k z)
  -- tangent line
  have hpt : ∀ z, Real.exp (-m) * ((1 + m) * q k z - q k z * U z) ≤ siteWtO S β q X k z := by
    intro z
    have h1 : 1 + (m - U z) ≤ Real.exp (m - U z) := by linarith [Real.add_one_le_exp (m - U z)]
    have h2 : Real.exp (-U z) = Real.exp (-m) * Real.exp (m - U z) := by
      rw [← Real.exp_add]; ring_nf
    unfold siteWtO
    show Real.exp (-m) * ((1 + m) * q k z - q k z * U z) ≤ q k z * Real.exp (-U z)
    rw [h2]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hq0 k z) (Real.exp_pos (-m)).le)
    nlinarith [this]
  have hfm : Measurable (fun z => siteWtO S β q X k z) := measurable_siteWtO hSm hqm X k
  have hfi : Integrable (fun z => siteWtO S β q X k z) (torusHaar d) :=
    Integrable.of_bound hfm.aestronglyMeasurable qp
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (siteWtO_nonneg hq0 X k z)]
        exact siteWtO_le hS0 hβ hq0 hqp X k z)
  have hlow : Real.exp (-m) ≤ ∫ z, siteWtO S β q X k z ∂torusHaar d := by
    have hgi : Integrable (fun z => Real.exp (-m) * ((1 + m) * q k z - q k z * U z))
        (torusHaar d) := (((hqi.const_mul (1 + m)).sub hqUi)).const_mul _
    have h1 := integral_mono hgi hfi hpt
    refine le_trans ?_ h1
    rw [integral_const_mul, integral_sub (hqi.const_mul (1 + m)) hqUi, integral_const_mul,
      hq1 k]
    have : Real.exp (-m) * 1 ≤ Real.exp (-m) * ((1 + m) * 1 - ∫ z, q k z * U z ∂torusHaar d) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    simpa using this
  rw [← ofReal_integral_eq_lintegral_ofReal hfi
    (Eventually.of_forall fun z => siteWtO_nonneg hq0 X k z)]
  exact ENNReal.ofReal_le_ofReal hlow

end

end UniformLSI.Lib.Cluster

end
