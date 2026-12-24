module

public import Mathlib
public import UniformLSI.Lib.Cluster.Block

/-!
# The exponential-moment estimate for clusters (`prop:large-cluster-moments`)

If every configuration has a family of disjoint anchored clusters of size `≥ K` controlling
`M`, then `P(e^{bM}) ≤ exp(∑_{n=K}^N C(N,n) α_n)` with `α_n = (e^{bc} L)^n v_n^{n-1}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Cluster

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.ReplGap

noncomputable section

variable {d N : ℕ}

/-- all label sets of size between `K` and `N` -/
def bigSets (N K : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.Icc K N).biUnion fun n => Finset.powersetCard n (Finset.univ : Finset (Fin N))

theorem mem_bigSets {A : Finset (Fin N)} {K : ℕ} : A ∈ bigSets N K ↔ K ≤ A.card := by
  unfold bigSets
  simp only [mem_biUnion, mem_Icc, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨n, ⟨hn, _⟩, rfl⟩; exact hn
  · intro h
    exact ⟨A.card, ⟨h, by simpa using A.card_le_univ⟩, rfl⟩

theorem sum_bigSets (N K : ℕ) (f : ℕ → ℝ) :
    ∑ A ∈ bigSets N K, f A.card = ∑ n ∈ Finset.Icc K N, (N.choose n : ℝ) * f n := by
  unfold bigSets
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_congr rfl (fun A hA => by rw [(mem_powersetCard.1 hA).2]), Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro n _ m _ hnm
    exact Finset.disjoint_left.2 fun A hA hB => hnm
      ((mem_powersetCard.1 hA).2.symm.trans (mem_powersetCard.1 hB).2)

/-- The exponential-moment bound. -/
theorem exp_moment_le {L : ℝ} (hL0 : 0 ≤ L) {P : Measure (Config d N)} (hP : MarginalBound L P)
    {K : ℕ} (hK : 1 ≤ K) {r : ℕ → ℝ} {v : ℕ → ℝ} (hv0 : ∀ n, 0 ≤ v n)
    (hv : ∀ n (y : Torus d),
      ∫⁻ z, (if torusDist (y - z) ≤ 2 * r n then (1 : ℝ≥0∞) else 0) ∂torusHaar d ≤
        ENNReal.ofReal (v n))
    {b c : ℝ} (hb : 0 ≤ b) (Mx : Config d N → ℝ)
    (hcov : ∀ X : Config d N, ∃ 𝒜 : Finset (Finset (Fin N)),
      (𝒜 : Set (Finset (Fin N))).PairwiseDisjoint id ∧
      (∀ A ∈ 𝒜, K ≤ A.card ∧ ∀ a ∈ A, ∀ a' ∈ A, torusDist (X a - X a') ≤ 2 * r A.card) ∧
      Mx X ≤ c * ∑ A ∈ 𝒜, (A.card : ℝ)) :
    ∫⁻ X, ENNReal.ofReal (Real.exp (b * Mx X)) ∂P ≤
      ENNReal.ofReal (Real.exp (∑ n ∈ Finset.Icc K N,
        (N.choose n : ℝ) * ((Real.exp (b * c) * L) ^ n * v n ^ (n - 1)))) := by
  classical
  set α : ℕ → ℝ := fun n => (Real.exp (b * c) * L) ^ n * v n ^ (n - 1) with hα
  have hα0 : ∀ n, 0 ≤ α n := fun n => by
    have := hv0 n; simp only [hα]; positivity
  set F := bigSets N K with hF
  set 𝒢 := F.powerset.filter (fun 𝒜 : Finset (Finset (Fin N)) => (𝒜 : Set (Finset (Fin N))).PairwiseDisjoint id) with h𝒢
  let w : Finset (Finset (Fin N)) → ℝ≥0∞ := fun 𝒜 => ∏ A ∈ 𝒜, ENNReal.ofReal (Real.exp (b * c * A.card))
  -- pointwise domination by the sum over collections
  have hpt : ∀ X : Config d N, ENNReal.ofReal (Real.exp (b * Mx X)) ≤
      ∑ 𝒜 ∈ 𝒢, w 𝒜 * ∏ A ∈ 𝒜, clusterInd r X A := by
    intro X
    obtain ⟨𝒜, hd, hA, hM⟩ := hcov X
    have hmem : 𝒜 ∈ 𝒢 := by
      rw [h𝒢, mem_filter, mem_powerset]
      exact ⟨fun A hA' => mem_bigSets.2 (hA A hA').1, hd⟩
    have hne : ∀ A ∈ 𝒜, A.Nonempty := fun A hA' => by
      rw [← Finset.card_pos]; exact lt_of_lt_of_le hK (hA A hA').1
    have h1 : ∏ A ∈ 𝒜, clusterInd r X A = 1 :=
      Finset.prod_eq_one fun A hA' => clusterInd_eq_one r X A (hne A hA') (hA A hA').2
    have h2 : Real.exp (b * Mx X) ≤ ∏ A ∈ 𝒜, Real.exp (b * c * A.card) := by
      rw [← Real.exp_sum]
      apply Real.exp_le_exp.2
      calc b * Mx X ≤ b * (c * ∑ A ∈ 𝒜, (A.card : ℝ)) := mul_le_mul_of_nonneg_left hM hb
        _ = ∑ A ∈ 𝒜, b * c * A.card := by rw [Finset.mul_sum, Finset.mul_sum]; simp [mul_assoc]
    calc ENNReal.ofReal (Real.exp (b * Mx X)) ≤ ENNReal.ofReal (∏ A ∈ 𝒜, Real.exp (b * c * A.card)) :=
          ENNReal.ofReal_le_ofReal h2
      _ = w 𝒜 * ∏ A ∈ 𝒜, clusterInd r X A := by
          rw [h1, mul_one, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      _ ≤ _ := Finset.single_le_sum (f := fun 𝒜 => w 𝒜 * ∏ A ∈ 𝒜, clusterInd r X A)
          (fun _ _ => bot_le) hmem
  have hmeas : ∀ 𝒜 : Finset (Finset (Fin N)),
      Measurable fun X : Config d N => ∏ A ∈ 𝒜, clusterInd r X A := fun 𝒜 =>
    Finset.measurable_prod _ fun A _ => measurable_clusterInd r A
  -- the bound for one collection
  have hone : ∀ 𝒜 ∈ 𝒢, w 𝒜 * ∫⁻ X, ∏ A ∈ 𝒜, clusterInd r X A ∂P ≤
      ∏ A ∈ 𝒜, ENNReal.ofReal (α A.card) := by
    intro 𝒜 h𝒜
    obtain ⟨hsub, hd⟩ := mem_filter.1 h𝒜
    have hsub' : ∀ A ∈ 𝒜, K ≤ A.card := fun A hA' => mem_bigSets.1 (mem_powerset.1 hsub hA')
    have hne : ∀ A ∈ 𝒜, A.Nonempty := fun A hA' => by
      rw [← Finset.card_pos]; exact lt_of_lt_of_le hK (hsub' A hA')
    set U := 𝒜.biUnion id with hU
    have hdep : DepOn U (fun X : Config d N => ∏ A ∈ 𝒜, clusterInd r X A) := by
      intro X X' h
      refine Finset.prod_congr rfl fun A hA' => clusterInd_dep r A X X' (fun i hi => ?_)
      exact h i (mem_biUnion.2 ⟨A, hA', hi⟩)
    have hUc : U.card = ∑ A ∈ 𝒜, A.card := by
      rw [hU, Finset.card_biUnion]
      · rfl
      · intro A hA' B hB hAB
        exact hd hA' hB hAB
    have h1 := lintegral_le_marginal hP U (hmeas 𝒜) hdep
    have h2 := block_bound r (fun n => ENNReal.ofReal (v n)) hv 𝒜 hd hne
    have h3 : ENNReal.ofReal (L ^ U.card) = ∏ A ∈ 𝒜, ENNReal.ofReal (L ^ A.card) := by
      rw [hUc, ← Finset.prod_pow_eq_pow_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hL0 _)]
    calc w 𝒜 * ∫⁻ X, ∏ A ∈ 𝒜, clusterInd r X A ∂P
        ≤ w 𝒜 * (ENNReal.ofReal (L ^ U.card) * ∫⁻ X, ∏ A ∈ 𝒜, clusterInd r X A ∂configHaar d N) :=
          mul_le_mul_right h1 _
      _ ≤ w 𝒜 * ((∏ A ∈ 𝒜, ENNReal.ofReal (L ^ A.card)) *
            ∏ A ∈ 𝒜, ENNReal.ofReal (v A.card) ^ (A.card - 1)) := by
          rw [h3]
          exact mul_le_mul_right (mul_le_mul_right (by simpa using h2) _) _
      _ = ∏ A ∈ 𝒜, ENNReal.ofReal (α A.card) := by
          simp only [w]
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun A _ => ?_
          rw [← ENNReal.ofReal_pow (hv0 _), ← ENNReal.ofReal_mul (pow_nonneg hL0 _),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          simp only [hα]
          rw [mul_pow, ← Real.exp_nat_mul]
          ring_nf
  calc ∫⁻ X, ENNReal.ofReal (Real.exp (b * Mx X)) ∂P
      ≤ ∫⁻ X, ∑ 𝒜 ∈ 𝒢, w 𝒜 * ∏ A ∈ 𝒜, clusterInd r X A ∂P := lintegral_mono hpt
    _ = ∑ 𝒜 ∈ 𝒢, w 𝒜 * ∫⁻ X, ∏ A ∈ 𝒜, clusterInd r X A ∂P := by
        rw [lintegral_finsetSum _ (fun 𝒜 _ => (hmeas 𝒜).const_mul _)]
        exact Finset.sum_congr rfl fun 𝒜 _ => lintegral_const_mul _ (hmeas 𝒜)
    _ ≤ ∑ 𝒜 ∈ 𝒢, ∏ A ∈ 𝒜, ENNReal.ofReal (α A.card) := Finset.sum_le_sum hone
    _ ≤ ∑ 𝒜 ∈ F.powerset, ∏ A ∈ 𝒜, ENNReal.ofReal (α A.card) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∏ A ∈ F, (1 + ENNReal.ofReal (α A.card)) := (Finset.prod_one_add _).symm
    _ = ENNReal.ofReal (∏ A ∈ F, (1 + α A.card)) := by
        rw [ENNReal.ofReal_prod_of_nonneg (fun A _ => by have := hα0 A.card; positivity)]
        refine Finset.prod_congr rfl fun A _ => ?_
        rw [ENNReal.ofReal_add zero_le_one (hα0 _), ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (Real.exp (∑ A ∈ F, α A.card)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Real.exp_sum]
        exact Finset.prod_le_prod₀ (f := fun A : Finset (Fin N) => 1 + α A.card)
          (g := fun A : Finset (Fin N) => Real.exp (α A.card))
          (fun A _ => by have := hα0 A.card; positivity)
          (fun A _ => by linarith [Real.add_one_le_exp (α A.card)])
    _ = _ := by
        rw [hF, sum_bigSets N K α]

end

end UniformLSI.Lib.Cluster

end
