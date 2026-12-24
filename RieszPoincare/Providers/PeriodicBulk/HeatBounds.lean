module

/-
Heat-kernel estimates on `𝕋^d` used for the positive-definiteness of the periodic Riesz kernel
(`prop:periodic-bulk#kernel-facts`, App. A L4357–L4358; heat-subordination route):

* `gaussLattice_summable`: `∑_{k ∈ ℤ^d} e^{-c|k|²} < ∞`;
* `heat_term_eq_re`: the series terms are `e^{-4π² t|k|²} Re e_k(x)`;
* `heat_sub_one_le`: `|H_t(x) - 1| ≤ e^{-4π²(t-1)} θ` for `t ≥ 1`;
* `measurable_heatPos`: `(t, x) ↦ 1{t>0} H_t(x)` is jointly measurable.
-/
public import Tablet.HeatKernelFacts
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Filter Topology

lemma gaussInt_summable (c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hn : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    apply Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr hc)
    intro n
    exact_mod_cast (show n ≤ n ^ 2 by nlinarith)
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa using hn
  · simpa using hn

lemma gaussLattice_summable (d : ℕ) (c : ℝ) (hc : 0 < c) :
    Summable (fun k : Fin d → ℤ => Real.exp (-c * ∑ j, (k j : ℝ) ^ 2)) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    have hs := (gaussInt_summable c hc).mul_of_nonneg ih
      (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
    apply (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).summable_iff.mp
    convert hs using 1
    ext k
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    rw [mul_add, Real.exp_add]

/-- The cosine factor is the real part of the character `e_k`. -/
lemma heat_cos_eq_re (d : ℕ) (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    Real.cos (2 * Real.pi * ∑ j, (k j : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 (x j) : ℝ)) =
      (UnitAddTorus.mFourier k x).re := by
  classical
  have hx : x = fun j => ((AddCircle.equivIco (1 : ℝ) 0 (x j) : ℝ) : AddCircle (1 : ℝ)) := by
    ext j
    exact AddCircle.coe_equivIco.symm
  have hchar : UnitAddTorus.mFourier k x = Complex.exp
      ((2 * Real.pi * ∑ j, (k j : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 (x j) : ℝ) : ℝ) *
        Complex.I) := by
    conv_lhs => rw [hx]
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, div_one]
    rw [← Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  rw [hchar, Complex.exp_re]
  simp

/-- Heat series term. -/
noncomputable def heatTerm (d : ℕ) (t : ℝ) (x : UnitAddTorus (Fin d)) (k : Fin d → ℤ) : ℝ :=
  Real.exp (-4 * Real.pi ^ 2 * t * ∑ j, (k j : ℝ) ^ 2) *
    Real.cos (2 * Real.pi * ∑ j, (k j : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 (x j) : ℝ))

lemma heatKernel_eq_tsum (d : ℕ) (t : ℝ) (x : UnitAddTorus (Fin d)) :
    HeatKernel d t x = ∑' k, heatTerm d t x k := rfl

lemma abs_heatTerm_le (d : ℕ) (t : ℝ) (x : UnitAddTorus (Fin d)) (k : Fin d → ℤ) :
    |heatTerm d t x k| ≤ Real.exp (-(4 * Real.pi ^ 2 * t) * ∑ j, (k j : ℝ) ^ 2) := by
  unfold heatTerm
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-4 * Real.pi ^ 2 * t * ∑ j, (k j : ℝ) ^ 2) * |Real.cos _|
      ≤ Real.exp (-4 * Real.pi ^ 2 * t * ∑ j, (k j : ℝ) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ = _ := by rw [mul_one]; ring_nf

lemma heatTerm_summable (d : ℕ) (t : ℝ) (ht : 0 < t) (x : UnitAddTorus (Fin d)) :
    Summable (heatTerm d t x) :=
  Summable.of_norm_bounded (gaussLattice_summable d (4 * Real.pi ^ 2 * t) (by positivity))
    (fun k => by rw [Real.norm_eq_abs]; exact abs_heatTerm_le d t x k)

lemma sum_sq_ge_one {d : ℕ} (k : Fin d → ℤ) (hk : k ≠ 0) : 1 ≤ ∑ j, (k j : ℝ) ^ 2 := by
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra h; push_neg at h; exact hk (funext h)
  have h1 : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ k j ^ 2 := by
      have := Int.one_le_abs hj
      nlinarith [sq_abs (k j)]
    exact_mod_cast this
  calc (1 : ℝ) ≤ (k j : ℝ) ^ 2 := h1
    _ ≤ ∑ i, (k i : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)

/-- `θ = ∑_k e^{-4π²|k|²}`. -/
noncomputable def heatTheta (d : ℕ) : ℝ :=
  ∑' k : Fin d → ℤ, Real.exp (-(4 * Real.pi ^ 2) * ∑ j, (k j : ℝ) ^ 2)

lemma heatTerm_zero (d : ℕ) (t : ℝ) (x : UnitAddTorus (Fin d)) : heatTerm d t x 0 = 1 := by
  unfold heatTerm
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero,
    Real.cos_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.exp_zero]

lemma heatTerm_off_le (d : ℕ) (t : ℝ) (ht : 1 ≤ t) (x : UnitAddTorus (Fin d))
    (k : Fin d → ℤ) :
    ‖(if k = 0 then 0 else heatTerm d t x k)‖ ≤
      Real.exp (-(4 * Real.pi ^ 2) * (t - 1)) *
        Real.exp (-(4 * Real.pi ^ 2) * ∑ j, (k j : ℝ) ^ 2) := by
  by_cases hk : k = 0
  · rw [if_pos hk, norm_zero]; positivity
  · rw [if_neg hk, Real.norm_eq_abs]
    refine (abs_heatTerm_le d t x k).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := sum_sq_ge_one k hk
    have hc : 0 ≤ 4 * Real.pi ^ 2 := by positivity
    nlinarith [mul_nonneg (mul_nonneg hc (sub_nonneg.2 ht)) (sub_nonneg.2 h1)]

/-- **Large-time bound**: `|H_t(x) - 1| ≤ e^{-4π²(t-1)} θ` for `t ≥ 1`. -/
theorem heat_sub_one_le (d : ℕ) (t : ℝ) (ht : 1 ≤ t) (x : UnitAddTorus (Fin d)) :
    |HeatKernel d t x - 1| ≤ Real.exp (-(4 * Real.pi ^ 2) * (t - 1)) * heatTheta d := by
  classical
  have hsum := heatTerm_summable d t (by linarith) x
  have hsplit := hsum.tsum_eq_add_tsum_ite 0
  rw [heatTerm_zero] at hsplit
  have hG := gaussLattice_summable d (4 * Real.pi ^ 2) (by positivity)
  have hsum' : Summable (fun k : Fin d → ℤ => Real.exp (-(4 * Real.pi ^ 2) * (t - 1)) *
      Real.exp (-(4 * Real.pi ^ 2) * ∑ j, (k j : ℝ) ^ 2)) := hG.mul_left _
  have hb := tsum_of_norm_bounded hsum'.hasSum (heatTerm_off_le d t ht x)
  rw [tsum_mul_left] at hb
  rw [heatKernel_eq_tsum, hsplit, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact hb

lemma heatTheta_nonneg (d : ℕ) : 0 ≤ heatTheta d :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

/-- Continuity of `(t, x) ↦ H_{max t τ}(x)` for `τ > 0` (uniform convergence). -/
lemma continuous_heat_max (d : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    Continuous fun p : ℝ × UnitAddTorus (Fin d) => HeatKernel d (max p.1 τ) p.2 := by
  simp only [heatKernel_eq_tsum]
  refine continuous_tsum (u := fun k : Fin d → ℤ =>
      Real.exp (-(4 * Real.pi ^ 2 * τ) * ∑ j, (k j : ℝ) ^ 2)) (fun k => ?_)
    (gaussLattice_summable d _ (by positivity)) (fun k p => ?_)
  · have : (fun p : ℝ × UnitAddTorus (Fin d) => heatTerm d (max p.1 τ) p.2 k) =
        fun p => Real.exp (-4 * Real.pi ^ 2 * max p.1 τ * ∑ j, (k j : ℝ) ^ 2) *
          (UnitAddTorus.mFourier k p.2).re := by
      funext p; simp only [heatTerm, heat_cos_eq_re]
    rw [this]
    fun_prop
  · rw [Real.norm_eq_abs]
    refine (abs_heatTerm_le d _ p.2 k).trans (Real.exp_le_exp.2 ?_)
    have hS : 0 ≤ ∑ j, (k j : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have : τ ≤ max p.1 τ := le_max_right _ _
    have hpi : 0 ≤ 4 * Real.pi ^ 2 := by positivity
    nlinarith [mul_nonneg (mul_nonneg hpi (sub_nonneg.2 this)) hS]

/-- `1{t>0} H_t(x)`. -/
noncomputable def heatPos (d : ℕ) (p : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  if 0 < p.1 then HeatKernel d p.1 p.2 else 0

/-- Joint measurability of the heat kernel on `t > 0`. -/
theorem measurable_heatPos (d : ℕ) : Measurable (heatPos d) := by
  let f : ℕ → ℝ × UnitAddTorus (Fin d) → ℝ := fun n p =>
    if 0 < p.1 then HeatKernel d (max p.1 (1 / ((n : ℝ) + 1))) p.2 else 0
  have hf : ∀ n, Measurable (f n) := fun n =>
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (continuous_heat_max d _ (by positivity)).measurable measurable_const
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.2 fun p => ?_)
  by_cases hp : 0 < p.1
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    simp only [f, heatPos, hp, if_true, max_eq_left (le_of_lt (lt_of_le_of_lt hle hn))]
  · simp only [f, heatPos, hp, if_false]
    exact tendsto_const_nhds

end RieszPoincare.Providers.PeriodicBulk
