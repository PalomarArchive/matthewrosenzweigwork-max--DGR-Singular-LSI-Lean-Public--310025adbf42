module

/-
`eq:periodic-bulk-grid` for an abstract probability measure partitioned into grid cells
(App. A, L4780–L4821):

> `Var_{ν_Y} f ≤ C l^{-d-2} ∑_{C∼C'} ∫_C ∫_{C'} |f(x) - f(z)|² dν_Y(x) dν_Y(z)`.

INTERNAL PROVIDER STATEMENT (no frozen counterpart). Encoding: a probability measure `ν` on `Ω`,
a measurable cell index `π : Ω → (Fin d → ℕ)` with values in the box `[0, n)^d` (`n = 1/l`), cells
`π⁻¹{κ}`, cell masses `c n^{-d} ≤ ν(π⁻¹{κ}) ≤ D n^{-d}` on the box, and a bounded measurable `f`.
The pairs `C ∼ C'` are `C = C'` and the oriented non-wrapping neighbours `C' = C + e_a`, a subset of
the source's pairs (so the right side is at most the source's).

* `sum_setIntegral_cells`: `∑_C ∫_C g = ∫ g` (the cells partition `Ω`);
* `sq_setIntegral_le`: `(∫_C f)² ≤ ν(C) ∫_C f²`;
* `cellPair_eq_double`: `cellPair = ∫_C ∫_{C'} |f(x) - f(z)|²`;
* `grid_variance`: `Var[f; ν] ≤ (1/(2c) + 2^d D²/c²) n^{d+2} (∑_C ∫_C∫_C |Δf|² + ∑_C ∑_a ∫_C∫_{C+e_a} |Δf|²)`.
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly4.GridAlgebra
public import Mathlib.Probability.Moments.Variance

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly4

open MeasureTheory Finset ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The double cell integral `∫_{π⁻¹κ} ∫_{π⁻¹κ'} |f(x) - f(z)|² dν(z) dν(x)`. -/
noncomputable def cellDouble (ν : Measure Ω) (π : Ω → (Fin d → ℕ)) (f : Ω → ℝ)
    (κ κ' : Fin d → ℕ) : ℝ :=
  ∫ x in π ⁻¹' {κ}, ∫ z in π ⁻¹' {κ'}, (f x - f z) ^ 2 ∂ν ∂ν

/-- The edge-indexed double integral, zero for neighbours outside the box. -/
noncomputable def edgeDouble (n : ℕ) (ν : Measure Ω) (π : Ω → (Fin d → ℕ)) (f : Ω → ℝ)
    (κ : Fin d → ℕ) (a : Fin d) : ℝ :=
  if κ a + 1 < n then cellDouble ν π f κ (Function.update κ a (κ a + 1)) else 0

section

variable (ν : Measure Ω) [IsProbabilityMeasure ν] (π : Ω → (Fin d → ℕ)) (hπ : Measurable π)
  (n : ℕ) (hπn : ∀ ω a, π ω a < n)

omit [IsProbabilityMeasure ν] in
include hπn in
/-- The cells partition `Ω`: `∑_{x ∈ [0,n)^d} ∫_{π⁻¹x} g = ∫ g`. -/
lemma sum_setIntegral_cells (hπm : Measurable π) {g : Ω → ℝ} (hg : Integrable g ν) :
    ∑ x : Fin d → Fin n, ∫ ω in π ⁻¹' {fun a => (x a : ℕ)}, g ω ∂ν = ∫ ω, g ω ∂ν := by
  have hm : ∀ x : Fin d → Fin n, MeasurableSet (π ⁻¹' {fun a => (x a : ℕ)}) :=
    fun x => hπm (measurableSet_singleton _)
  have hpt : ∀ ω, ∑ x : Fin d → Fin n, (π ⁻¹' {fun a => (x a : ℕ)}).indicator g ω = g ω := by
    intro ω
    set x₀ : Fin d → Fin n := fun a => ⟨π ω a, hπn ω a⟩
    rw [Finset.sum_eq_single x₀]
    · rw [Set.indicator_of_mem]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, x₀]
    · intro x _ hx
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      intro h
      apply hx
      funext a
      apply Fin.ext
      have := congrFun h a
      simp only [x₀]
      exact this.symm
    · intro h; exact absurd (mem_univ x₀) h
  calc ∑ x : Fin d → Fin n, ∫ ω in π ⁻¹' {fun a => (x a : ℕ)}, g ω ∂ν
      = ∑ x : Fin d → Fin n, ∫ ω, (π ⁻¹' {fun a => (x a : ℕ)}).indicator g ω ∂ν :=
        Finset.sum_congr rfl fun x _ => (integral_indicator (hm x)).symm
    _ = ∫ ω, ∑ x : Fin d → Fin n, (π ⁻¹' {fun a => (x a : ℕ)}).indicator g ω ∂ν :=
        (integral_finsetSum _ fun x _ => (hg.indicator (hm x))).symm
    _ = ∫ ω, g ω ∂ν := integral_congr_ae (Filter.Eventually.of_forall hpt)

end

/-- **Cauchy–Schwarz on a set**: `(∫_C f)² ≤ ν(C) ∫_C f²` for `f, f²` integrable on `C`. -/
lemma sq_setIntegral_le (ν : Measure Ω) [IsFiniteMeasure ν] {C : Set Ω} {f : Ω → ℝ}
    (hf : IntegrableOn f C ν) (hf2 : IntegrableOn (fun x => f x ^ 2) C ν) :
    (∫ x in C, f x ∂ν) ^ 2 ≤ ν.real C * ∫ x in C, f x ^ 2 ∂ν := by
  rcases (measureReal_nonneg (μ := ν) (s := C)).eq_or_lt with h0 | hpos
  · have hC : ν C = 0 := by
      rw [measureReal_def] at h0
      exact (ENNReal.toReal_eq_zero_iff _).1 h0.symm |>.resolve_right (measure_ne_top _ _)
    rw [Measure.restrict_eq_zero.2 hC, integral_zero_measure]
    simp
  · set I := ∫ x in C, f x ∂ν
    set S := ∫ x in C, f x ^ 2 ∂ν
    set p := ν.real C
    set m := I / p
    have h0 : 0 ≤ ∫ x in C, (f x - m) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
    have hexp : ∫ x in C, (f x - m) ^ 2 ∂ν = S - 2 * m * I + m ^ 2 * p := by
      have e : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - 2 * m * f x + m ^ 2 := by
        funext x; ring
      have i1 : IntegrableOn (fun x => f x ^ 2 - 2 * m * f x) C ν := hf2.sub (hf.const_mul _)
      have i2 : IntegrableOn (fun x => 2 * m * f x) C ν := hf.const_mul _
      rw [e, integral_add i1 (integrableOn_const (measure_ne_top _ _)),
        integral_sub hf2 i2, integral_const_mul, setIntegral_const, smul_eq_mul]
      ring
    rw [hexp] at h0
    have : S - I ^ 2 / p ≥ 0 := by
      have e : S - 2 * m * I + m ^ 2 * p = S - I ^ 2 / p := by
        simp only [m]; field_simp; ring
      linarith
    rw [ge_iff_le, sub_nonneg, div_le_iff₀ hpos] at this
    linarith

/-- **The double integral of a cell pair**:
`∫_C ∫_{C'} |f(x) - f(z)|² = ν(C') ∫_C f² - 2 ∫_C f ∫_{C'} f + ν(C) ∫_{C'} f²`. -/
lemma cellPair_eq_double (ν : Measure Ω) [IsFiniteMeasure ν] {C C' : Set Ω} {f : Ω → ℝ}
    (hf : Integrable f ν) (hf2 : Integrable (fun x => f x ^ 2) ν) :
    ∫ x in C, ∫ z in C', (f x - f z) ^ 2 ∂ν ∂ν =
      ν.real C' * ∫ x in C, f x ^ 2 ∂ν - 2 * ((∫ x in C, f x ∂ν) * ∫ z in C', f z ∂ν) +
        ν.real C * ∫ z in C', f z ^ 2 ∂ν := by
  have hin : ∀ x, ∫ z in C', (f x - f z) ^ 2 ∂ν =
      ν.real C' * f x ^ 2 - 2 * (∫ z in C', f z ∂ν) * f x + ∫ z in C', f z ^ 2 ∂ν := by
    intro x
    have e : (fun z => (f x - f z) ^ 2) = fun z => (f x ^ 2 - 2 * f x * f z) + f z ^ 2 := by
      funext z; ring
    have i1 : IntegrableOn (fun z => f x ^ 2 - 2 * f x * f z) C' ν :=
      (integrableOn_const (measure_ne_top _ _)).sub (hf.integrableOn.const_mul _)
    have i2 : IntegrableOn (fun z => 2 * f x * f z) C' ν := hf.integrableOn.const_mul _
    have i0 : IntegrableOn (fun _ : Ω => f x ^ 2) C' ν := integrableOn_const (measure_ne_top _ _)
    rw [e, integral_add i1 hf2.integrableOn, integral_sub i0 i2,
      integral_const_mul, setIntegral_const, smul_eq_mul]
    ring
  simp_rw [hin]
  have i1 : IntegrableOn (fun x => ν.real C' * f x ^ 2 - (2 * ∫ z in C', f z ∂ν) * f x) C ν :=
    (hf2.integrableOn.const_mul _).sub (hf.integrableOn.const_mul _)
  have i2 : IntegrableOn (fun x => ν.real C' * f x ^ 2) C ν := hf2.integrableOn.const_mul _
  have i3 : IntegrableOn (fun x => (2 * ∫ z in C', f z ∂ν) * f x) C ν :=
    hf.integrableOn.const_mul _
  rw [integral_add i1 (integrableOn_const (measure_ne_top _ _)), integral_sub i2 i3,
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
  ring

/-- **`eq:periodic-bulk-grid`, abstract form** (L4780–L4821): for a probability measure `ν`,
a measurable cell index `π` into the box `[0,n)^d` (`n ≥ 1`) with
`c n^{-d} ≤ ν(π⁻¹κ) ≤ D n^{-d}` on the box, and bounded measurable `f`,
`Var[f; ν] ≤ (1/(2c) + 2^d D²/c²) n^{d+2} (∑_C ∫_C∫_C |Δf|² + ∑_C ∑_a ∫_C∫_{C+e_a} |Δf|²)`. -/
theorem grid_variance (ν : Measure Ω) [IsProbabilityMeasure ν] (π : Ω → (Fin d → ℕ))
    (hπm : Measurable π) {n : ℕ} (hn : 1 ≤ n) (hπn : ∀ ω a, π ω a < n) {c D : ℝ} (hc : 0 < c)
    (hp : ∀ κ : Fin d → ℕ, (∀ a, κ a < n) →
      c / (n : ℝ) ^ d ≤ ν.real (π ⁻¹' {κ}) ∧ ν.real (π ⁻¹' {κ}) ≤ D / (n : ℝ) ^ d)
    {f : Ω → ℝ} (hf : Measurable f) {Mf : ℝ} (hfb : ∀ ω, |f ω| ≤ Mf) :
    Var[f; ν] ≤ (1 / (2 * c) + 2 ^ d * D ^ 2 / c ^ 2) * (n : ℝ) ^ (d + 2) *
      (∑ x : Fin d → Fin n, cellDouble ν π f (fun a => (x a : ℕ)) (fun a => (x a : ℕ)) +
        ∑ x : Fin d → Fin n, ∑ a, edgeDouble n ν π f (fun b => (x b : ℕ)) a) := by
  have hfi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable Mf
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hfb ω)
  have hf2i : Integrable (fun x => f x ^ 2) ν := Integrable.of_bound
    (hf.pow_const 2).aestronglyMeasurable (Mf ^ 2) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfb ω) 2)
  have hfL : MemLp f 2 ν := MemLp.of_bound hf.aestronglyMeasurable Mf
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hfb ω)
  set p : (Fin d → ℕ) → ℝ := fun κ => ν.real (π ⁻¹' {κ}) with hpdef
  set I : (Fin d → ℕ) → ℝ := fun κ => ∫ x in π ⁻¹' {κ}, f x ∂ν with hIdef
  set S : (Fin d → ℕ) → ℝ := fun κ => ∫ x in π ⁻¹' {κ}, f x ^ 2 ∂ν with hSdef
  have hdbl : ∀ κ κ', cellDouble ν π f κ κ' = cellPair p I S κ κ' := by
    intro κ κ'
    unfold cellDouble cellPair
    rw [cellPair_eq_double ν hfi hf2i]
  have hCS : ∀ κ : Fin d → ℕ, (∀ a, κ a < n) → I κ ^ 2 ≤ p κ * S κ :=
    fun κ _ => sq_setIntegral_le ν hfi.integrableOn hf2i.integrableOn
  have hp1 : ∑ x : Fin d → Fin n, p (fun a => (x a : ℕ)) = 1 := by
    have := sum_setIntegral_cells ν π n hπn hπm (g := fun _ => (1 : ℝ)) (integrable_const _)
    simp only [smul_eq_mul, mul_one, integral_const, measureReal_restrict_apply_univ] at this
    rw [probReal_univ] at this
    exact this
  have hS : ∑ x : Fin d → Fin n, S (fun a => (x a : ℕ)) = ∫ x, f x ^ 2 ∂ν :=
    sum_setIntegral_cells ν π n hπn hπm hf2i
  have hI : ∑ x : Fin d → Fin n, I (fun a => (x a : ℕ)) = ∫ x, f x ∂ν :=
    sum_setIntegral_cells ν π n hπn hπm hfi
  have halg := grid_algebra hn p I S hc hp hCS hp1
  rw [hS, hI] at halg
  have hvar : Var[f; ν] = ∫ x, f x ^ 2 ∂ν - (∫ x, f x ∂ν) ^ 2 := by
    rw [variance_eq_sub hfL]
    rfl
  rw [hvar]
  refine halg.trans (le_of_eq ?_)
  congr 2
  · exact Finset.sum_congr rfl fun x _ => (hdbl _ _).symm
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
    unfold edgePair edgeDouble
    split_ifs
    · exact (hdbl _ _).symm
    · rfl

end RieszPoincare.Providers.PeriodicBulk.Assembly4
