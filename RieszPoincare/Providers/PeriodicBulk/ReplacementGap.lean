module

/-
Hilbert-space parts of `app:periodicbulk#abstract-replacement-gap` (App. A, L4562–L4644, with
the interface of L2402–L2412).

* `remainder_cross_sum`: with `T ≥ -ε I` and `⟨F, T F⟩ ≤ D ‖F‖²`,
  `∑_{i ≠ j} ⟨F_i, T F_j⟩ ≥ -(N ε + D) ∑ ‖F_i‖²` (L4562–L4571);
* `replacement_L2_bound_abstract`: diagonal bound + nonnegative rectangle terms + remainder
  bound + `∑ ‖F_i‖² ≤ 2 J` give `‖L f‖² ≥ (z₀/2 - 2(Nε + D)) J` (L4572–L4583);
* `replacement_variance_gap`: on `L²(P)`, a bounded symmetric `T = -L ≥ 0` with
  `c ⟨f, T f⟩ ≤ ‖T f‖²` whose null space consists of constants satisfies
  `c Var_P f ≤ ⟨f, T f⟩` (L4634–L4644).
-/
public import RieszPoincare.Providers.Planar.AbstractGap
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory ProbabilityTheory Finset
open scoped InnerProductSpace

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
lemma norm_sum_sq_le_card_mul {N : ℕ} (F : Fin N → E) :
    ‖∑ i, F i‖ ^ 2 ≤ N * ∑ i, ‖F i‖ ^ 2 := by
  have h1 : ‖∑ i, F i‖ ≤ ∑ i, ‖F i‖ := norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun i => ‖F i‖)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  calc ‖∑ i, F i‖ ^ 2 ≤ (∑ i, ‖F i‖) ^ 2 := by gcongr
    _ ≤ _ := h2

/-- **Remainder cross sum** (L4562–L4571). -/
theorem remainder_cross_sum {N : ℕ} (T : E →L[ℝ] E) (ε D : ℝ) (hε : 0 ≤ ε)
    (hlow : ∀ F, -ε * ‖F‖ ^ 2 ≤ ⟪F, T F⟫_ℝ) (hup : ∀ F, ⟪F, T F⟫_ℝ ≤ D * ‖F‖ ^ 2)
    (F : Fin N → E) :
    -((N * ε + D) * ∑ i, ‖F i‖ ^ 2) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, ⟪F i, T (F j)⟫_ℝ := by
  have hsplit : ∑ i, ∑ j ∈ Finset.univ.erase i, ⟪F i, T (F j)⟫_ℝ =
      ⟪∑ i, F i, T (∑ j, F j)⟫_ℝ - ∑ i, ⟪F i, T (F i)⟫_ℝ := by
    rw [map_sum, sum_inner]
    simp_rw [inner_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  rw [hsplit]
  have h1 := hlow (∑ i, F i)
  have h2 := norm_sum_sq_le_card_mul F
  have h3 : ∑ i, ⟪F i, T (F i)⟫_ℝ ≤ D * ∑ i, ‖F i‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hup (F i)
  have h4 : ε * ‖∑ i, F i‖ ^ 2 ≤ ε * (N * ∑ i, ‖F i‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hε
  nlinarith

end Hilbert

/-- **Squared-generator lower bound, abstract assembly** (L4572–L4583): if
`‖L f‖² = ∑_i diag_i + ∑_{i≠j} (rect_{ij} + rem_{ij})` with `∑ diag ≥ (z₀/2) J`,
`rect ≥ 0`, `∑ rem ≥ -(Nε + D) S` and `S ≤ 2 J` (`S = E ∑‖F_i‖²`), then
`‖L f‖² ≥ (z₀/2 - 2(Nε + D)) J`. -/
theorem replacement_L2_bound_abstract {N : ℕ} (normLf2 J S z₀ ε D : ℝ) (diag : Fin N → ℝ)
    (rect rem : Fin N → Fin N → ℝ)
    (hexp : normLf2 = ∑ i, diag i + ∑ i, ∑ j ∈ Finset.univ.erase i, (rect i j + rem i j))
    (hdiag : z₀ / 2 * J ≤ ∑ i, diag i) (hrect : ∀ i j, 0 ≤ rect i j)
    (hrem : -((N * ε + D) * S) ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, rem i j)
    (hS : S ≤ 2 * J) (hcoef : 0 ≤ N * ε + D) :
    (z₀ / 2 - 2 * (N * ε + D)) * J ≤ normLf2 := by
  have hr : 0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, rect i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hrect i j
  have hsplit : ∑ i, ∑ j ∈ Finset.univ.erase i, (rect i j + rem i j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, rect i j + ∑ i, ∑ j ∈ Finset.univ.erase i, rem i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
  have hS' : (N * ε + D) * S ≤ (N * ε + D) * (2 * J) := mul_le_mul_of_nonneg_left hS hcoef
  rw [hexp, hsplit]
  nlinarith

/-- **Variance gap** (`app:periodicbulk#abstract-replacement-gap`, second conclusion;
`eq:periodic-bulk-replacement` with `c = z₀/4`, L4634–L4644). On `L²(P)`, `P` a probability
measure, let `T = -L` be bounded, symmetric and nonnegative with `c ⟨f, T f⟩ ≤ ‖T f‖²`, and
suppose every element of `ker T` is a.e. constant (`prop:periodic-bulk#replacement-ergodicity`).
Then `c Var_P f ≤ ⟨f, T f⟩ = J(f)`. -/
theorem replacement_variance_gap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P)
    (hsym : (T : Lp ℝ 2 P →ₗ[ℝ] Lp ℝ 2 P).IsSymmetric) (hpos : ∀ f, 0 ≤ ⟪f, T f⟫_ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hL2 : ∀ f, c * ⟪f, T f⟫_ℝ ≤ ‖T f‖ ^ 2)
    (hker : ∀ k ∈ LinearMap.ker (T : Lp ℝ 2 P →ₗ[ℝ] Lp ℝ 2 P), ∃ κ : ℝ, (k : Ω → ℝ) =ᵐ[P] fun _ => κ)
    (f : Lp ℝ 2 P) :
    c * Var[(f : Ω → ℝ); P] ≤ ⟪f, T f⟫_ℝ := by
  obtain ⟨k, hk, hfk⟩ :=
    RieszPoincare.Providers.Planar.gap_variance_form T hsym hpos c hc hL2 f
  obtain ⟨κ, hκ⟩ := hker k hk
  have hnorm : ‖f - k‖ ^ 2 = ∫ ω, ((f : Ω → ℝ) ω - κ) ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f k, hκ] with ω h1 h2
    simp only [h1, Pi.sub_apply, h2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hvar : Var[(f : Ω → ℝ); P] ≤ ∫ ω, ((f : Ω → ℝ) ω - κ) ^ 2 ∂P := by
    have hm : AEStronglyMeasurable (f : Ω → ℝ) P := (Lp.aestronglyMeasurable f)
    rw [← variance_sub_const hm κ]
    exact variance_le_expectation_sq (hm.sub aestronglyMeasurable_const)
  calc c * Var[(f : Ω → ℝ); P] ≤ c * ‖f - k‖ ^ 2 := by
        rw [hnorm]; exact mul_le_mul_of_nonneg_left hvar hc
    _ ≤ _ := hfk

end RieszPoincare.Providers.PeriodicBulk
