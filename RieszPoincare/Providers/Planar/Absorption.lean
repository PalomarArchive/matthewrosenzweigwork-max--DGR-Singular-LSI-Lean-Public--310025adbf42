module

/-
Abstract measure-theoretic steps of App. B shared by both alternatives of `th:planar`:
* `th:planar#escape-absorption` (L4904–L4916): bulk bound on `G` + escape bound on `Gᶜ`
  with `θ < 1` gives the variance bound `(C + D)/(1-θ)`;
* `th:planar#count-to-escape` (L5151–L5181): counting estimates at dyadic levels imply the
  escape bound with `θ = 1/2`;
* `prop:periodic-bulk#mixed-increment` (L4486–L4499): the four-exchange identity.
These are stated for an abstract probability space; the probabilistic objects of App. B
enter as hypotheses (they are helper lemmas, not the source nodes in full).
-/
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.Planar

open MeasureTheory ProbabilityTheory Finset

/-- Algebraic core of `prop:periodic-bulk#mixed-increment`: the average of the four
exchanged products of increments is a square. -/
theorem mixed_increment_identity (A B C D : ℝ) :
    ((B - A) * (C - A) + (A - B) * (D - B) + (D - C) * (A - C) + (C - D) * (B - D)) / 4 =
      (D - B - C + A) ^ 2 / 4 := by
  ring

/-- **Absorption step** (`th:planar#escape-absorption`, abstract form). -/
theorem escape_absorption_abstract {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → ℝ) (hf : MemLp f 2 P) (G : Set Ω) (hG : MeasurableSet G)
    (c E Cb D θ : ℝ) (hθ : θ < 1)
    (hbulk : ∫ x in G, (f x - c) ^ 2 ∂P ≤ Cb * E)
    (hesc : ∫ x in Gᶜ, (f x - c) ^ 2 ∂P ≤ D * E + θ * ∫ x, (f x - c) ^ 2 ∂P) :
    variance f P ≤ (Cb + D) / (1 - θ) * E := by
  have hfc : MemLp (fun x => f x - c) 2 P := hf.sub (memLp_const c)
  have hint : Integrable (fun x => (f x - c) ^ 2) P := hfc.integrable_sq
  have hvar : variance f P ≤ ∫ x, (f x - c) ^ 2 ∂P := by
    have h1 := variance_sub_const hf.aestronglyMeasurable c (μ := P)
    have h2 := variance_le_expectation_sq (μ := P) (hfc.aestronglyMeasurable)
    rw [← h1]
    simpa [Pi.pow_apply] using h2
  have hsplit := integral_add_compl hG hint
  have h1θ : 0 < 1 - θ := by linarith
  have : (1 - θ) * ∫ x, (f x - c) ^ 2 ∂P ≤ (Cb + D) * E := by nlinarith
  calc variance f P ≤ ∫ x, (f x - c) ^ 2 ∂P := hvar
    _ ≤ (Cb + D) / (1 - θ) * E := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1θ]; linarith

/-- One dyadic level of `th:planar#count-to-escape`: if on `V` one has
`n > max M (K N r^τ)` with `M ≥ 2/η`, then
`∫_V F ≤ 2/(K N r^τ) · ∫ F (n - 1/η)_+`. -/
theorem level_escape_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F n : Ω → ℝ) (hF : ∀ x, 0 ≤ F x) (V : Set Ω) (hV : MeasurableSet V)
    (η M K N r τ : ℝ) (hFn : Integrable (fun x => F x * max (n x - 1 / η) 0) P) (hη : 0 < η) (hM : 2 / η ≤ M) (hpos : 0 < K * N * r ^ τ)
    (hviol : ∀ x ∈ V, max M (K * N * r ^ τ) < n x) :
    ∫ x in V, F x ∂P ≤ 2 / (K * N * r ^ τ) * ∫ x, F x * max (n x - 1 / η) 0 ∂P := by
  rw [← integral_indicator hV, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_) (hFn.const_mul _)
    (Filter.Eventually.of_forall fun x => ?_)
  · by_cases hx : x ∈ V <;> simp [hx, hF x]
  · by_cases hx : x ∈ V
    · simp only [Set.indicator_of_mem hx]
      have hv := hviol x hx
      have hM' := (le_max_left M _).trans_lt hv
      have hK' := (le_max_right M _).trans_lt hv
      have h1 : 1 / η ≤ n x / 2 := by
        have : 1 / η = (2 / η) / 2 := by ring
        rw [this]; linarith
      have h2 : n x / 2 ≤ max (n x - 1 / η) 0 := le_max_of_le_left (by linarith)
      have h3 : 1 ≤ 2 / (K * N * r ^ τ) * max (n x - 1 / η) 0 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith
      nlinarith [hF x]
    · simp only [Set.indicator_of_notMem hx]
      have h0 : 0 ≤ max (n x - 1 / η) 0 := le_max_right _ _
      have h1 : 0 ≤ 2 / (K * N * r ^ τ) := by positivity
      exact mul_nonneg h1 (mul_nonneg (hF x) h0)

/-- **Count-to-escape** (`th:planar#count-to-escape`, abstract form). Levels `j ∈ T`
(`j ≥ 1`, side `r_j = 2^{-j}`) carry violation events `V j` on which
`n j > max M (K N r_j^τ)`, and the homogeneous counting estimate
`∫ F (n_j - 1/η)_+ ≤ C r_j^{1-η} (N m + √(N m Ê))` holds with `m = ∫ F`.
If `0 < η < 1 - τ`, `M ≥ 2/η`, and `K` is so large that `3 C S / K ≤ 1/2`, where
`S = ∑_{j≥1} 2^{-j(1-η-τ)}`, then `∫_{⋃ V} F ≤ (C S / K) Ê / N + m / 2`. -/
theorem count_to_escape_abstract {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Ω → ℝ) (hF : ∀ x, 0 ≤ F x) (hFi : Integrable F P)
    (T : Finset ℕ) (hT : ∀ j ∈ T, 1 ≤ j)
    (n : ℕ → Ω → ℝ) (V : ℕ → Set Ω) (hV : ∀ j, MeasurableSet (V j))
    (η τ M K C Ehat : ℝ)
    (hFn : ∀ j ∈ T, Integrable (fun x => F x * max (n j x - 1 / η) 0) P) (N : ℕ) (hN : 1 ≤ N) (hη : 0 < η) (hητ : η + τ < 1)
    (hM : 2 / η ≤ M) (hK : 0 < K) (hC : 0 ≤ C) (hE : 0 ≤ Ehat)
    (hviol : ∀ j ∈ T, ∀ x ∈ V j, max M (K * N * ((2 : ℝ) ^ (-(j : ℝ))) ^ τ) < n j x)
    (hcount : ∀ j ∈ T, ∫ x, F x * max (n j x - 1 / η) 0 ∂P ≤
      C * ((2 : ℝ) ^ (-(j : ℝ))) ^ (1 - η) *
        (N * ∫ x, F x ∂P + Real.sqrt (N * (∫ x, F x ∂P) * Ehat)))
    (hKbig : 3 * C * (1 / ((2 : ℝ) ^ (1 - η - τ) - 1)) / K ≤ 1 / 2) :
    ∫ x in ⋃ j ∈ T, V j, F x ∂P ≤
      C * (1 / ((2 : ℝ) ^ (1 - η - τ) - 1)) / K * (Ehat / N) + (∫ x, F x ∂P) / 2 := by
  set m := ∫ x, F x ∂P with hm
  have hm0 : 0 ≤ m := integral_nonneg hF
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set α := 1 - η - τ with hα
  have hαpos : 0 < α := by linarith
  set S := 1 / ((2 : ℝ) ^ α - 1) with hS
  have h2α : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hαpos
  have hSpos : 0 < S := by rw [hS]; exact one_div_pos.2 (by linarith)
  -- per-level bound
  have hlevel : ∀ j ∈ T, ∫ x in V j, F x ∂P ≤
      2 * C / K * ((2 : ℝ) ^ α)⁻¹ ^ (j : ℝ) * (3 / 2 * m + Ehat / (2 * N)) := by
    intro j hj
    set r := (2 : ℝ) ^ (-(j : ℝ)) with hr
    have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hrτ : 0 < r ^ τ := Real.rpow_pos_of_pos hr0 _
    have hpos : 0 < K * N * r ^ τ := by positivity
    have h1 := level_escape_le P F (n j) hF (V j) (hV j) η M K N r τ (hFn j hj) hη hM hpos
      (hviol j hj)
    have h2 := hcount j hj
    -- √(N m Ê) ≤ N (m + Ê/N)/2
    have hsq : Real.sqrt (N * m * Ehat) ≤ N * (m + Ehat / N) / 2 := by
      have hNm : N * m * Ehat = (N * m) * (N * (Ehat / N)) := by field_simp
      rw [hNm, Real.sqrt_mul' _ (by positivity)]
      nlinarith [Real.sq_sqrt (show 0 ≤ (N : ℝ) * m by positivity),
        Real.sq_sqrt (show 0 ≤ (N : ℝ) * (Ehat / N) by positivity),
        sq_nonneg (Real.sqrt (N * m) - Real.sqrt (N * (Ehat / N))),
        Real.sqrt_nonneg (N * m), Real.sqrt_nonneg (N * (Ehat / N))]
    have hpow : r ^ (1 - η) / r ^ τ = ((2 : ℝ) ^ α)⁻¹ ^ (j : ℝ) := by
      rw [← Real.rpow_sub hr0, hr, ← Real.rpow_mul (by norm_num),
        Real.inv_rpow (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    calc ∫ x in V j, F x ∂P ≤ 2 / (K * N * r ^ τ) * ∫ x, F x * max (n j x - 1 / η) 0 ∂P := h1
      _ ≤ 2 / (K * N * r ^ τ) * (C * r ^ (1 - η) * (N * m + N * (m + Ehat / N) / 2)) := by
          gcongr
          refine h2.trans ?_
          have : 0 ≤ C * r ^ (1 - η) := mul_nonneg hC (Real.rpow_nonneg hr0.le _)
          gcongr
      _ = 2 * C / K * (r ^ (1 - η) / r ^ τ) * (3 / 2 * m + Ehat / (2 * N)) := by
          field_simp; ring
      _ = _ := by rw [hpow]
  -- union bound
  have hunion : ∫ x in ⋃ j ∈ T, V j, F x ∂P ≤ ∑ j ∈ T, ∫ x in V j, F x ∂P := by
    rw [← integral_indicator (Finset.measurableSet_biUnion T fun j _ => hV j)]
    simp_rw [← integral_indicator (hV _)]
    rw [← integral_finsetSum _ fun j _ => hFi.indicator (hV j)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
      (integrable_finsetSum _ fun j _ => hFi.indicator (hV j)) (Filter.Eventually.of_forall fun x => ?_)
    · exact Set.indicator_nonneg (fun y _ => hF y) x
    · by_cases hx : x ∈ ⋃ j ∈ T, V j
      · rw [Set.indicator_of_mem hx]
        obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
        refine le_trans (le_of_eq (Set.indicator_of_mem hxj F).symm) ?_
        exact Finset.single_le_sum (f := fun j => (V j).indicator F x)
          (fun k _ => Set.indicator_nonneg (fun y _ => hF y) x) hj
      · rw [Set.indicator_of_notMem hx]
        exact Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun y _ => hF y) x
  -- geometric sum
  have hgeom : ∑ j ∈ T, ((2 : ℝ) ^ α)⁻¹ ^ (j : ℝ) ≤ S := by
    have hq0 : 0 ≤ ((2 : ℝ) ^ α)⁻¹ := by positivity
    have hq1 : ((2 : ℝ) ^ α)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2α
    simp_rw [Real.rpow_natCast]
    have hsumm : Summable fun j : ℕ => ((2 : ℝ) ^ α)⁻¹ ^ j := summable_geometric_of_lt_one hq0 hq1
    calc ∑ j ∈ T, ((2 : ℝ) ^ α)⁻¹ ^ j ≤ ∑ j ∈ T, ((2 : ℝ) ^ α)⁻¹ ^ j := le_rfl
      _ = ∑ j ∈ T, (((2 : ℝ) ^ α)⁻¹ * ((2 : ℝ) ^ α)⁻¹ ^ (j - 1)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [← pow_succ', Nat.sub_add_cancel (hT j hj)]
      _ = ((2 : ℝ) ^ α)⁻¹ * ∑ j ∈ T, ((2 : ℝ) ^ α)⁻¹ ^ (j - 1) := by rw [Finset.mul_sum]
      _ ≤ ((2 : ℝ) ^ α)⁻¹ * ∑' k : ℕ, ((2 : ℝ) ^ α)⁻¹ ^ k := by
          gcongr
          rw [← Finset.sum_image (g := fun j => j - 1) (f := fun k => ((2 : ℝ) ^ α)⁻¹ ^ k)]
          · exact hsumm.sum_le_tsum _ (fun k _ => by positivity)
          · intro a ha b hb hab; have := hT a ha; have := hT b hb; simp at hab; omega
      _ = S := by
          rw [tsum_geometric_of_lt_one hq0 hq1, hS]
          field_simp
  have hcoef : 0 ≤ 3 / 2 * m + Ehat / (2 * N) := by positivity
  calc ∫ x in ⋃ j ∈ T, V j, F x ∂P ≤ ∑ j ∈ T, ∫ x in V j, F x ∂P := hunion
    _ ≤ ∑ j ∈ T, 2 * C / K * ((2 : ℝ) ^ α)⁻¹ ^ (j : ℝ) * (3 / 2 * m + Ehat / (2 * N)) :=
        Finset.sum_le_sum hlevel
    _ = 2 * C / K * (∑ j ∈ T, ((2 : ℝ) ^ α)⁻¹ ^ (j : ℝ)) * (3 / 2 * m + Ehat / (2 * N)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ 2 * C / K * S * (3 / 2 * m + Ehat / (2 * N)) := by
        have : 0 ≤ 2 * C / K := by positivity
        gcongr
    _ = C * S / K * (Ehat / N) + 3 * C * S / K * m := by field_simp; ring
    _ ≤ C * S / K * (Ehat / N) + m / 2 := by
        have : 3 * C * S / K * m ≤ 1 / 2 * m := mul_le_mul_of_nonneg_right hKbig hm0
        linarith

end RieszPoincare.Providers.Planar
