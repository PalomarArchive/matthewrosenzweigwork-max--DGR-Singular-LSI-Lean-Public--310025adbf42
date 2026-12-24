module

/-
Kernel form of the remainder cross-sum (App. A, L4562–L4571): for a measurable kernel
`|K| ≤ 1` on a probability space whose quadratic form satisfies `-ε ‖G‖² ≤ ⟨G, K G⟩ ≤ D ‖G‖²`
on `L²(ν)`, `∑_{i≠j} ⟨F_i, K F_j⟩ ≥ -(Nε + D) ∑_i ‖F_i‖²`.
-/
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- Kernel quadratic form `⟨G, K H⟩ = ∫∫ G(z) K(z,v) H(v)`. -/
noncomputable def kform (K : Ω → Ω → ℝ) (G H : Ω → ℝ) : ℝ :=
  ∫ q, G q.1 * K q.1 q.2 * H q.2 ∂(ν.prod ν)

lemma kform_integrable (K : Ω → Ω → ℝ) (hK : Measurable fun q : Ω × Ω => K q.1 q.2)
    (hK1 : ∀ z v, |K z v| ≤ 1) (G H : Ω → ℝ) (hGm : Measurable G) (hHm : Measurable H)
    (hG : Integrable (fun z => G z ^ 2) ν) (hH : Integrable (fun z => H z ^ 2) ν) :
    Integrable (fun q : Ω × Ω => G q.1 * K q.1 q.2 * H q.2) (ν.prod ν) := by
  have hdom : Integrable (fun q : Ω × Ω => G q.1 ^ 2 * 1 + 1 * H q.2 ^ 2) (ν.prod ν) :=
    (hG.mul_prod (integrable_const (1 : ℝ))).add ((integrable_const (1 : ℝ)).mul_prod hH)
  refine hdom.mono (((hGm.comp measurable_fst).mul hK).mul
    (hHm.comp measurable_snd)).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ G q.1 ^ 2 * 1 + 1 * H q.2 ^ 2)]
  have h1 := hK1 q.1 q.2
  have h2 : |G q.1| * |H q.2| ≤ G q.1 ^ 2 * 1 + 1 * H q.2 ^ 2 := by
    nlinarith [sq_abs (G q.1), sq_abs (H q.2), sq_nonneg (|G q.1| - |H q.2|), abs_nonneg (G q.1),
      abs_nonneg (H q.2)]
  calc |G q.1| * |K q.1 q.2| * |H q.2| ≤ |G q.1| * 1 * |H q.2| := by gcongr
    _ ≤ _ := by rw [mul_one]; exact h2

/-- **Kernel remainder cross sum**. -/
theorem kernel_cross_sum {N : ℕ} (K : Ω → Ω → ℝ) (hK : Measurable fun q : Ω × Ω => K q.1 q.2)
    (hK1 : ∀ z v, |K z v| ≤ 1) (ε D : ℝ) (hε : 0 ≤ ε)
    (hlow : ∀ G : Ω → ℝ, Measurable G → Integrable (fun z => G z ^ 2) ν →
      -ε * ∫ z, G z ^ 2 ∂ν ≤ kform ν K G G)
    (hup : ∀ G : Ω → ℝ, Measurable G → Integrable (fun z => G z ^ 2) ν →
      kform ν K G G ≤ D * ∫ z, G z ^ 2 ∂ν)
    (F : Fin N → Ω → ℝ) (hFm : ∀ i, Measurable (F i))
    (hF : ∀ i, Integrable (fun z => F i z ^ 2) ν) :
    -((N * ε + D) * ∑ i, ∫ z, F i z ^ 2 ∂ν) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, kform ν K (F i) (F j) := by
  set S : Ω → ℝ := fun z => ∑ i, F i z
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ => hFm i
  have hS2dom : ∀ z, S z ^ 2 ≤ N * ∑ i, F i z ^ 2 := by
    intro z
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun i => F i z)
    simpa using this
  have hsumint : Integrable (fun z => (N : ℝ) * ∑ i, F i z ^ 2) ν :=
    (integrable_finsetSum _ fun i _ => hF i).const_mul _
  have hS2 : Integrable (fun z => S z ^ 2) ν :=
    hsumint.mono (hSm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun i _ => sq_nonneg _))]
      exact hS2dom z)
  have hint : ∀ i j, Integrable (fun q : Ω × Ω => F i q.1 * K q.1 q.2 * F j q.2) (ν.prod ν) :=
    fun i j => kform_integrable ν K hK hK1 _ _ (hFm i) (hFm j) (hF i) (hF j)
  -- bilinear expansion
  have hexp : kform ν K S S = ∑ i, ∑ j, kform ν K (F i) (F j) := by
    unfold kform
    have : (fun q : Ω × Ω => S q.1 * K q.1 q.2 * S q.2) =
        fun q => ∑ i, ∑ j, F i q.1 * K q.1 q.2 * F j q.2 := by
      funext q
      simp only [S]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [this, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
  have hsplit : ∑ i, ∑ j ∈ Finset.univ.erase i, kform ν K (F i) (F j) =
      kform ν K S S - ∑ i, kform ν K (F i) (F i) := by
    rw [hexp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  rw [hsplit]
  have h1 := hlow S hSm hS2
  have h2 : ∫ z, S z ^ 2 ∂ν ≤ N * ∑ i, ∫ z, F i z ^ 2 ∂ν := by
    rw [← integral_finsetSum _ fun i _ => hF i, ← integral_const_mul]
    exact integral_mono hS2 hsumint hS2dom
  have h3 : ∑ i, kform ν K (F i) (F i) ≤ D * ∑ i, ∫ z, F i z ^ 2 ∂ν := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hup _ (hFm i) (hF i)
  have h4 : ε * ∫ z, S z ^ 2 ∂ν ≤ ε * (N * ∑ i, ∫ z, F i z ^ 2 ∂ν) :=
    mul_le_mul_of_nonneg_left h2 hε
  nlinarith

end RieszPoincare.Providers.PeriodicBulk
