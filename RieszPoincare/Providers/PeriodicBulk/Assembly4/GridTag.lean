module

/-
`eq:periodic-bulk-grid` for the one-tag law `ν_Y` of the periodic Riesz law
(App. A, L4780–L4821):

> `Var_{ν_Y} f ≤ C l^{-d-2} ∑_{C∼C'} ∫_C ∫_{C'} |f(x) - f(z)|² dν_Y(x) dν_Y(z)`.

INTERNAL PROVIDER STATEMENT (no frozen counterpart). Encoding as in `CellLower.lean`: grid of
mesh `l = h_N/D_1 = 2^{-(J+m)}`, `n = 2^{J+m} = 1/l` cells per side; the cell index
`cellN j x = (circIdx j (x_a) - 1)_a ∈ [0, 2^j)^d` (the cells are the level-`j` dyadic cells);
`ν_Y = tagLaw g q β i X` with admissible exterior `X_{-i}` (`N = n + 1`). The pairs `C ∼ C'` are
`C = C'` and the non-wrapping oriented neighbours (`grid_variance`). The test function is a bounded
measurable `φ` on `𝕋^d` (the source suppresses the exterior argument of `f`).

* `cellN`, `measurable_cellN`, `cellN_lt`, `cellN_preimage`, `exists_cellN_eq`;
* `isProbabilityMeasure_tagLaw`;
* `periodic_bulk_grid`: the Riesz instance with `C` uniform in `n, J, β, q, X, i, φ`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly4.CellLower
public import RieszPoincare.Providers.PeriodicBulk.Assembly4.GridVariance

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly4

open MeasureTheory Finset ProbabilityTheory
open scoped ENNReal
open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.PeriodicBulk.Assembly2
  RieszPoincare.Providers.PeriodicBulk.Assembly3

variable {d : ℕ}

/-- The level-`j` cell index in `[0, 2^j)^d`. -/
noncomputable def cellN (j : ℕ) (x : UnitAddTorus (Fin d)) : Fin d → ℕ :=
  fun a => (circIdx j (x a) - 1).toNat

lemma circIdx_mem (j : ℕ) (θ : UnitAddCircle) : 1 ≤ circIdx j θ ∧ circIdx j θ ≤ 2 ^ j := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hr := circRep_mem θ
  have hn := Int.ceil_eq_iff.1 (rfl : ⌈(2 : ℝ) ^ j * circRep θ⌉ = circIdx j θ)
  constructor
  · have hpos : (0 : ℝ) < circIdx j θ := lt_of_lt_of_le (mul_pos h2 hr.1) hn.2
    have : (0 : ℤ) < circIdx j θ := by exact_mod_cast hpos
    omega
  · have h1 : (circIdx j θ : ℝ) - 1 < 2 ^ j := lt_of_lt_of_le hn.1 (by nlinarith [hr.2])
    have h1' : (circIdx j θ : ℝ) < ((2 ^ j : ℕ) : ℝ) + 1 := by push_cast; linarith
    have : circIdx j θ < ((2 ^ j : ℕ) : ℤ) + 1 := by exact_mod_cast h1'
    have : circIdx j θ ≤ ((2 ^ j : ℕ) : ℤ) := by omega
    simpa using this

lemma measurable_cellN (j : ℕ) : Measurable (cellN (d := d) j) := by
  have h : cellN (d := d) j = (fun κ : Fin d → ℤ => fun a => (κ a - 1).toNat) ∘ torusIdx d j := rfl
  rw [h]
  exact (measurable_of_countable _).comp (measurable_torusIdx d j)

lemma cellN_lt (j : ℕ) (x : UnitAddTorus (Fin d)) (a : Fin d) : cellN j x a < 2 ^ j := by
  have h := circIdx_mem j (x a)
  unfold cellN
  have : (circIdx j (x a) - 1).toNat < ((2 ^ j : ℕ) : ℤ) := by
    have h2 : (2 : ℤ) ^ j = ((2 ^ j : ℕ) : ℤ) := by push_cast; ring
    omega
  exact_mod_cast this

lemma cellN_preimage (j : ℕ) (x₀ : UnitAddTorus (Fin d)) :
    cellN j ⁻¹' {cellN j x₀} = torusIdx d j ⁻¹' {torusIdx d j x₀} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, cellN, torusIdx, funext_iff]
  refine forall_congr' fun a => ?_
  have h1 := (circIdx_mem j (x a)).1
  have h2 := (circIdx_mem j (x₀ a)).1
  omega

lemma exists_cellN_eq (j : ℕ) (κ : Fin d → ℕ) (hκ : ∀ a, κ a < 2 ^ j) :
    ∃ x₀ : UnitAddTorus (Fin d), cellN j x₀ = κ := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  refine ⟨fun a => (((κ a : ℝ) + 1 / 2) / 2 ^ j : ℝ), ?_⟩
  funext a
  have hlt : ((κ a : ℝ) + 1 / 2) < 2 ^ j := by
    have : (κ a : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast hκ a
    linarith
  have hy0 : 0 < ((κ a : ℝ) + 1 / 2) / 2 ^ j := by positivity
  have hy1 : ((κ a : ℝ) + 1 / 2) / 2 ^ j ≤ 1 := (div_le_one h2).2 hlt.le
  have hyI : ((κ a : ℝ) + 1 / 2) / 2 ^ j ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨hy0, by linarith⟩
  have hc : circIdx j (((((κ a : ℝ) + 1 / 2) / 2 ^ j : ℝ)) : UnitAddCircle) = κ a + 1 := by
    simp only [circIdx, circRep]
    rw [AddCircle.equivIoc_coe_eq hyI]
    simp only
    rw [mul_div_cancel₀ _ h2.ne', Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  simp only [cellN, hc]
  omega

/-- The one-tag law is a probability measure. -/
lemma isProbabilityMeasure_tagLaw {N : ℕ} (g q : UnitAddTorus (Fin d) → ℝ) (hgm : Measurable g)
    (c : ℝ) (hc : 0 ≤ c) (hgl : ∀ x, -c ≤ g x) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∫ x, q x = 1) (β : ℝ) (hβ : 0 ≤ β) (i : Fin N) (X : Configuration d N) :
    IsProbabilityMeasure (tagLaw g q β i X) := by
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra h; rw [integral_undef h] at hq1; exact zero_ne_one hq1
  have hZ := tagZ_pos g q hgm c hc hgl hqm hq0 β hβ hqi (by rw [hq1]; exact one_pos) i X
  have hT := integrable_tagWeight g q hgm c hc hgl hqm hq0 β hβ hqi i X
  constructor
  unfold tagLaw NormalizedTilt
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hT.div_const _)
      (Filter.Eventually.of_forall fun x =>
        div_nonneg (tagWeight_nonneg g q hq0 β i X x) hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- **`eq:periodic-bulk-grid`** (L4780–L4821), Riesz instance: for `d ≥ 2`, `0 < s < u`,
`s < d`, `K ≥ 0`, `D_1 = 2^m` (`m ≥ 1`), `0 < q₋ ≤ q ≤ q₊`, there is `C` such that for all
`N = n + 1`, `h_N = 2^{-J}` with `N^{-1/s} ≤ h_N < 2N^{-1/s}`, `0 ≤ β ≤ B`, probability
densities `q`, tags `i`, `X` with admissible exterior `X_{-i}`, and bounded measurable `φ`:
`Var_{ν_Y} φ ≤ C l^{-d-2} (∑_C ∫_C∫_C |Δφ|² + ∑_C ∑_a ∫_C∫_{C+e_a} |Δφ|²)`, `l = 2^{-(J+m)}`. -/
theorem periodic_bulk_grid (hd : 2 ≤ d) {s κ u K : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (hκ : 0 < κ) (hsu : s < u) (hK : 0 ≤ K) (M m : ℕ) (hm : 1 ≤ m) (B ql qh : ℝ)
    (hql : 0 < ql) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n J : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ (-(1 / s)) ≤ ((2 : ℝ) ^ J)⁻¹ →
      ((2 : ℝ) ^ J)⁻¹ < 2 * ((n + 1 : ℕ) : ℝ) ^ (-(1 / s)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → (∀ x, ql ≤ q x ∧ q x ≤ qh) →
      ∫ x, q x = 1 →
      ∀ (i : Fin (n + 1)) (X : Configuration d (n + 1)),
      torusAdm d J K M (n + 1) u n (fun l => X (i.succAbove l)) →
      ∀ φ : UnitAddTorus (Fin d) → ℝ, Measurable φ → ∀ Mf : ℝ, (∀ x, |φ x| ≤ Mf) →
        Var[φ; tagLaw (RieszKernel d s κ 0) q β i X] ≤
          C * ((2 ^ (J + m) : ℕ) : ℝ) ^ (d + 2) *
            (∑ x : Fin d → Fin (2 ^ (J + m)),
                cellDouble (tagLaw (RieszKernel d s κ 0) q β i X) (cellN (J + m)) φ
                  (fun a => (x a : ℕ)) (fun a => (x a : ℕ)) +
              ∑ x : Fin d → Fin (2 ^ (J + m)), ∑ a,
                edgeDouble (2 ^ (J + m)) (tagLaw (RieszKernel d s κ 0) q β i X) (cellN (J + m))
                  φ (fun b => (x b : ℕ)) a) := by
  obtain ⟨c, D₀, hc, hD₀, hcell⟩ := cell_mass_bounds hd hs hsd hκ hsu hK M m hm B ql qh hql
  obtain ⟨c₀, hc₀, hgl, -⟩ := riesz_conv_le hd hs.le hsd hκ
  have hgm := RieszPoincare.Providers.PeriodicBulk.Assembly.measurable_rieszKernel hd κ hs.le hsd hκ
  refine ⟨1 / (2 * c) + 2 ^ d * D₀ ^ 2 / c ^ 2, by positivity,
    fun n J hJ hJ' β hβ hβB q hqm hq hq1 i X hY φ hφ Mf hφb => ?_⟩
  have hq0 : ∀ x, 0 ≤ q x := fun x => hql.le.trans (hq x).1
  have := isProbabilityMeasure_tagLaw (RieszKernel d s κ 0) q hgm c₀ hc₀ hgl hqm hq0 hq1 β hβ i X
  set ν := tagLaw (RieszKernel d s κ 0) q β i X
  set nn : ℕ := 2 ^ (J + m) with hnn
  have hn1 : 1 ≤ nn := Nat.one_le_two_pow
  have hncast : ((nn : ℕ) : ℝ) = (2 : ℝ) ^ (J + m) := by rw [hnn]; push_cast; ring
  have hp : ∀ κ' : Fin d → ℕ, (∀ a, κ' a < nn) →
      c / (nn : ℝ) ^ d ≤ ν.real (cellN (J + m) ⁻¹' {κ'}) ∧
        ν.real (cellN (J + m) ⁻¹' {κ'}) ≤ D₀ / (nn : ℝ) ^ d := by
    intro κ' hκ'
    obtain ⟨x₀, rfl⟩ := exists_cellN_eq (J + m) κ' hκ'
    rw [cellN_preimage]
    obtain ⟨hlo, hup⟩ := hcell n J hJ hJ' β hβ hβB q hqm hq hq1 i X hY x₀
    have e : ∀ C : ℝ, C / (nn : ℝ) ^ d = C * (((2 : ℝ) ^ (J + m))⁻¹) ^ d := by
      intro C; rw [hncast, inv_pow, div_eq_mul_inv]
    rw [e, e]
    constructor
    · exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hlo
    · exact ENNReal.toReal_le_of_le_ofReal (by positivity) hup
  have := grid_variance ν (cellN (J + m)) (measurable_cellN (J + m)) hn1
    (fun ω a => cellN_lt (J + m) ω a) hc hp hφ hφb
  exact this

end RieszPoincare.Providers.PeriodicBulk.Assembly4
