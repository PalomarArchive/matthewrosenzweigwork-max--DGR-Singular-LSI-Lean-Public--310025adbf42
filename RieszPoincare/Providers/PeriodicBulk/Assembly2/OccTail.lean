module

/-
`prop:periodic-bulk#occupation-tail`, probabilistic part (App. A, L4370–L4390).

> Let `Q` be a grid cube of side `r`, and fix distinct labels `i_1, …, i_k`. Successively
> conditioning on the preceding labels gives `P(x_{i_1}, …, x_{i_k} ∈ Q) ≤ (D₀ r^d)^k`. If
> `k = k(r) + 1 ≤ N`, a union over the `k`-element subsets of labels therefore gives
> `P(#{i : x_i ∈ Q} > k(r)) ≤ binom(N, k) (D₀ r^d)^k`.

INTERNAL PROVIDER STATEMENTS, for `P = CanonicalLaw g q β` under the hypotheses of
`tagLaw_le_smul` (`D₀ = q₊ e^{Bc} e^{B K_q}`), any measurable `S ⊆ 𝕋^d` in place of `Q`:
* `prob_all_mem_le`: `P(∀ m ∈ T, x_m ∈ S) ≤ (D₀ m(S))^{|T|}` for every set `T` of labels
  (successive conditioning = induction on `T` with the tower identity
  `lintegral_canonicalLaw_slot`);
* `prob_count_gt_le`: `P(#{l : x_l ∈ S} > k) ≤ binom(N, k+1) (D₀ m(S))^{k+1}` (for `k + 1 > N`
  the binomial vanishes, the source's "when `k > N` it vanishes").
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly2.OneTagBounds

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly2

open MeasureTheory Finset Set
open scoped ENNReal

variable {d N : ℕ}

variable (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g) (hg : ∀ x, g (-x) = g x)
  (hgi : Integrable g (volume : Measure (UnitAddTorus (Fin d)))) (c : ℝ) (hc : 0 ≤ c)
  (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (qh : ℝ) (hqh : ∀ x, q x ≤ qh)
  (hq1 : ∫ x, q x = 1) (Kq : ℝ) (hKq : ∀ y, ∫ x, (g (x - y) + c) * q x ≤ Kq)
  (B β : ℝ) (hβ : 0 ≤ β) (hβB : β ≤ B)

include hgm hg hgi hc hgl hqm hq0 hqh hq1 hKq hβ hβB in
/-- **Successive conditioning** (L4370–L4374): `P(∀ m ∈ T, x_m ∈ S) ≤ (D₀ m(S))^{|T|}`. -/
theorem prob_all_mem_le (S : Set (UnitAddTorus (Fin d))) (hS : MeasurableSet S)
    (T : Finset (Fin N)) :
    CanonicalLaw (N := N) g q β {X | ∀ m ∈ T, X m ∈ S} ≤
      (ENNReal.ofReal (qh * Real.exp (B * c) * Real.exp (B * Kq)) * volume S) ^ T.card := by
  classical
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra h; rw [integral_undef h] at hq1; exact zero_ne_one hq1
  have hq1' : 0 < ∫ x, q x := by rw [hq1]; exact one_pos
  have hProb : IsProbabilityMeasure (CanonicalLaw (N := N) g q β) :=
    (RieszPoincare.Providers.Misc.gibbsWeight_normalizer_of_pos g q hgm c hc hgl hq0 hq1' β
      hβ).2.2
  set D := ENNReal.ofReal (qh * Real.exp (B * c) * Real.exp (B * Kq)) * volume S
  have hmeasE : ∀ T : Finset (Fin N), MeasurableSet {X : Configuration d N | ∀ m ∈ T, X m ∈ S} := by
    intro T
    have : {X : Configuration d N | ∀ m ∈ T, X m ∈ S} = ⋂ m ∈ T, (fun X => X m) ⁻¹' S := by
      ext X; simp
    rw [this]
    exact Finset.measurableSet_biInter T fun m _ => measurable_pi_apply m hS
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T haT ih =>
    rw [card_insert_of_notMem haT, pow_succ]
    set A := {X : Configuration d N | ∀ m ∈ T, X m ∈ S}
    have hA := hmeasE T
    have hE := hmeasE (insert a T)
    rw [← lintegral_indicator_one hE]
    rw [lintegral_canonicalLaw_slot g q hgm hg c hc hgl hqm hq0 hqi hq1' β hβ a _
      (measurable_one.indicator hE)]
    have hin : ∀ X x, ({X : Configuration d N | ∀ m ∈ insert a T, X m ∈ S}.indicator 1
        (Function.update X a x) : ℝ≥0∞) = A.indicator 1 X * S.indicator 1 x := by
      intro X x
      have hiff : Function.update X a x ∈ {X : Configuration d N | ∀ m ∈ insert a T, X m ∈ S} ↔
          (X ∈ A ∧ x ∈ S) := by
        simp only [Set.mem_ofPred_eq, A]
        rw [Finset.forall_mem_insert, Function.update_self]
        have : (∀ m ∈ T, Function.update X a x m ∈ S) ↔ ∀ m ∈ T, X m ∈ S :=
          forall₂_congr fun m hm => by
            rw [Function.update_of_ne (show m ≠ a from fun h => haT (h ▸ hm))]
        rw [this, and_comm]
      by_cases h : X ∈ A ∧ x ∈ S
      · rw [Set.indicator_of_mem (hiff.2 h), Set.indicator_of_mem h.1, Set.indicator_of_mem h.2]
        simp
      · rw [Set.indicator_of_notMem (fun h' => h (hiff.1 h'))]
        by_cases h1 : X ∈ A
        · rw [Set.indicator_of_notMem (fun h2 => h ⟨h1, h2⟩)]; simp
        · rw [Set.indicator_of_notMem h1]; simp
    simp_rw [hin]
    calc ∫⁻ X, ∫⁻ x, A.indicator 1 X * S.indicator 1 x ∂(tagLaw g q β a X) ∂(CanonicalLaw g q β)
        = ∫⁻ X, A.indicator 1 X * tagLaw g q β a X S ∂(CanonicalLaw g q β) := by
          refine lintegral_congr fun X => ?_
          rw [lintegral_const_mul _ (measurable_one.indicator hS), lintegral_indicator_one hS]
      _ ≤ ∫⁻ X, A.indicator 1 X * D ∂(CanonicalLaw g q β) := by
          refine lintegral_mono fun X => ?_
          gcongr
          have := tagLaw_le_smul g q hgm hgi c hc hgl hqm hq0 qh hqh hq1 Kq hKq B β hβ hβB a X
          exact (this S).trans (by rw [Measure.smul_apply, smul_eq_mul])
      _ = CanonicalLaw g q β A * D := by
          rw [lintegral_mul_const _ (measurable_one.indicator hA), lintegral_indicator_one hA]
      _ ≤ D ^ T.card * D := by gcongr

include hgm hg hgi hc hgl hqm hq0 hqh hq1 hKq hβ hβB in
/-- **Occupation tail of one cell** (L4375–L4384):
`P(#{l : x_l ∈ S} > k) ≤ binom(N, k+1) (D₀ m(S))^{k+1}`. -/
theorem prob_count_gt_le (S : Set (UnitAddTorus (Fin d))) [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) (k : ℕ) :
    CanonicalLaw (N := N) g q β {X | k < (Finset.univ.filter fun l => X l ∈ S).card} ≤
      (N.choose (k + 1) : ℝ≥0∞) *
        (ENNReal.ofReal (qh * Real.exp (B * c) * Real.exp (B * Kq)) * volume S) ^ (k + 1) := by
  have hsub : {X : Configuration d N | k < (Finset.univ.filter fun l => X l ∈ S).card} ⊆
      ⋃ T ∈ (univ : Finset (Fin N)).powersetCard (k + 1), {X | ∀ m ∈ T, X m ∈ S} := by
    intro X hX
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ _ from hX)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_powersetCard]
    exact ⟨T, ⟨subset_univ _, hTc⟩, fun m hm => (mem_filter.1 (hT hm)).2⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc ∑ T ∈ (univ : Finset (Fin N)).powersetCard (k + 1),
        CanonicalLaw (N := N) g q β {X | ∀ m ∈ T, X m ∈ S}
      ≤ ∑ T ∈ (univ : Finset (Fin N)).powersetCard (k + 1),
        (ENNReal.ofReal (qh * Real.exp (B * c) * Real.exp (B * Kq)) * volume S) ^ (k + 1) := by
        refine sum_le_sum fun T hT => ?_
        rw [← (mem_powersetCard.1 hT).2]
        exact prob_all_mem_le g q hgm hg hgi c hc hgl hqm hq0 qh hqh hq1 Kq hKq B β hβ hβB S hS T
    _ = _ := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

end RieszPoincare.Providers.PeriodicBulk.Assembly2
