module

/-
`prop:periodic-bulk#remainder-kernel` (App. A, L4505–L4561), measure-theoretic parts.

* `remainder_ratio_tendsto`: for `G ≥ 0` integrable, `R(a)/a → 0` as `a ↓ 0`, where
  `R(a) = ∫ (aG - (1 - e^{-aG}))` (L4516–L4527; dominated convergence with bound `G`);
* `kform_cells_nonneg`: the saturated-cell kernel `H(z,v) = ∑_Q 1_Q(z) 1_Q(v)` has
  `⟨F, H F⟩ = ∑_Q (∫_Q F)² ≥ 0` (L4547–L4552);
* `schur_kform`: Schur's bound `|⟨F, k F⟩| ≤ M ‖F‖²` from row and column masses `≤ M`
  (L4528–L4538).
-/
public import RieszPoincare.Providers.PeriodicBulk.KernelCross
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Filter Topology Set
open scoped ENNReal

section Ratio

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

lemma remainder_pointwise (a g : ℝ) (ha : 0 ≤ a) (hg : 0 ≤ g) :
    0 ≤ a * g - (1 - Real.exp (-(a * g))) ∧ a * g - (1 - Real.exp (-(a * g))) ≤ a * g := by
  have h1 := Real.one_sub_le_exp_neg (a * g)
  have h2 : Real.exp (-(a * g)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  constructor <;> linarith

/-- **`R(a) = o(a)`**: `(1/a) ∫ (aG - (1 - e^{-aG})) → 0` as `a ↓ 0`. -/
theorem remainder_ratio_tendsto (G : α → ℝ) (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G μ) :
    Tendsto (fun a : ℝ => (∫ x, (a * G x - (1 - Real.exp (-(a * G x)))) ∂μ) / a)
      (𝓝[>] 0) (𝓝 0) := by
  have hmeas : ∀ a : ℝ, Measurable fun x => (a * G x - (1 - Real.exp (-(a * G x)))) / a :=
    fun a => ((measurable_const.mul hGm).sub (measurable_const.sub
      (Real.measurable_exp.comp (measurable_const.mul hGm).neg))).div_const a
  have key := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[>] (0 : ℝ))
    (F := fun a x => (a * G x - (1 - Real.exp (-(a * G x)))) / a) (f := fun _ => (0 : ℝ)) G
    (Eventually.of_forall fun a => (hmeas a).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      refine Eventually.of_forall fun x => ?_
      obtain ⟨h0, h1⟩ := remainder_pointwise a (G x) ha.le (hG0 x)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 ha.le), div_le_iff₀ ha]
      linarith [mul_comm a (G x)])
    hGi
    (Eventually.of_forall fun x => by
      -- pointwise: `0 ≤ φ_a(x) ≤ a G(x)²` once `a G(x) ≤ 1`
      have hlim : Tendsto (fun a : ℝ => a * G x ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun a : ℝ => a * G x ^ 2) (𝓝 0) (𝓝 (0 * G x ^ 2)) :=
          tendsto_id.mul_const _
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
        exact div_nonneg (remainder_pointwise a (G x) ha.le (hG0 x)).1 ha.le
      · have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), a * G x ≤ 1 := by
          have : Tendsto (fun a : ℝ => a * G x) (𝓝[>] 0) (𝓝 0) := by
            have h : Tendsto (fun a : ℝ => a * G x) (𝓝 0) (𝓝 (0 * G x)) :=
              tendsto_id.mul_const _
            rw [zero_mul] at h; exact h.mono_left nhdsWithin_le_nhds
          exact this.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1))
        filter_upwards [self_mem_nhdsWithin, hsmall] with a (ha : 0 < a) hs
        have hu : |(-(a * G x))| ≤ 1 := by
          rw [abs_neg, abs_of_nonneg (mul_nonneg ha.le (hG0 x))]; exact hs
        have hb := Real.abs_exp_sub_one_sub_id_le hu
        rw [div_le_iff₀ ha]
        have : a * G x - (1 - Real.exp (-(a * G x))) = Real.exp (-(a * G x)) - 1 - -(a * G x) := by
          ring
        rw [this]
        calc Real.exp (-(a * G x)) - 1 - -(a * G x) ≤ |Real.exp (-(a * G x)) - 1 - -(a * G x)| :=
              le_abs_self _
          _ ≤ (-(a * G x)) ^ 2 := hb
          _ = a * G x ^ 2 * a := by ring)
  simp only [integral_zero] at key
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  rw [integral_div]

end Ratio

section Cells

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- **Positivity of the saturated-cell kernel**: for finitely many measurable cells `Q_k`,
`⟨F, H F⟩ = ∑_k (∫_{Q_k} F)² ≥ 0`, `H(z,v) = ∑_k 1_{Q_k}(z) 1_{Q_k}(v)`. -/
theorem kform_cells_nonneg {m : ℕ} (Q : Fin m → Set Ω) (hQ : ∀ k, MeasurableSet (Q k))
    (F : Ω → ℝ) (hF : Integrable F ν) :
    kform ν (fun z v => ∑ k, (Q k).indicator 1 z * (Q k).indicator 1 v) F F =
      ∑ k, (∫ z in Q k, F z ∂ν) ^ 2 ∧
    0 ≤ kform ν (fun z v => ∑ k, (Q k).indicator 1 z * (Q k).indicator 1 v) F F := by
  have hterm : ∀ k, Integrable (fun q : Ω × Ω =>
      ((Q k).indicator F q.1) * ((Q k).indicator F q.2)) (ν.prod ν) :=
    fun k => (hF.indicator (hQ k)).mul_prod (hF.indicator (hQ k))
  have hpt : ∀ q : Ω × Ω, F q.1 * (∑ k, (Q k).indicator 1 q.1 * (Q k).indicator 1 q.2) * F q.2 =
      ∑ k, (Q k).indicator F q.1 * (Q k).indicator F q.2 := by
    intro q
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : q.1 ∈ Q k <;> by_cases h2 : q.2 ∈ Q k <;> simp [h1, h2]
  have heq : kform ν (fun z v => ∑ k, (Q k).indicator 1 z * (Q k).indicator 1 v) F F =
      ∑ k, (∫ z in Q k, F z ∂ν) ^ 2 := by
    rw [kform]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ => hterm k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_prod_mul ((Q k).indicator F) ((Q k).indicator F), integral_indicator (hQ k), sq]
  refine ⟨heq, ?_⟩
  rw [heq]; exact Finset.sum_nonneg fun k _ => sq_nonneg _

include ν in
/-- **Schur's bound** for the kernel quadratic form: with row and column masses
`∫ |k(x,·)| ≤ M`, `∫ |k(·,y)| ≤ M`, `F(x) k(x,y) F(y)` is integrable and
`|⟨F, k F⟩| ≤ M ∫ F²`. -/
theorem schur_kform (k : Ω → Ω → ℝ) (hk : Measurable fun q : Ω × Ω => k q.1 q.2) (M : ℝ)
    (hM : 0 ≤ M)
    (hrow : ∀ x, ∫⁻ y, ENNReal.ofReal |k x y| ∂ν ≤ ENNReal.ofReal M)
    (hcol : ∀ y, ∫⁻ x, ENNReal.ofReal |k x y| ∂ν ≤ ENNReal.ofReal M)
    (F : Ω → ℝ) (hFm : Measurable F) (hF2 : Integrable (fun x => F x ^ 2) ν) :
    Integrable (fun q : Ω × Ω => F q.1 * k q.1 q.2 * F q.2) (ν.prod ν) ∧
      |kform ν k F F| ≤ M * ∫ x, F x ^ 2 ∂ν := by
  set I := ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂ν
  have hI : I = ENNReal.ofReal (∫ x, F x ^ 2 ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hF2 (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have hkm : Measurable fun q : Ω × Ω => ENNReal.ofReal |k q.1 q.2| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hk)
  have hF1m : Measurable fun q : Ω × Ω => ENNReal.ofReal (F q.1 ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hFm.comp measurable_fst).pow_const 2)
  have hF2m : Measurable fun q : Ω × Ω => ENNReal.ofReal (F q.2 ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hFm.comp measurable_snd).pow_const 2)
  have A1 : ∫⁻ q, ENNReal.ofReal |k q.1 q.2| * ENNReal.ofReal (F q.1 ^ 2) ∂(ν.prod ν) ≤
      ENNReal.ofReal M * I := by
    show _ ≤ ENNReal.ofReal M * ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂ν
    rw [lintegral_prod (fun q : Ω × Ω => ENNReal.ofReal |k q.1 q.2| * ENNReal.ofReal (F q.1 ^ 2))
      (by exact (hkm.mul hF1m).aemeasurable), ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    simp only
    rw [lintegral_mul_const' _ (fun y => ENNReal.ofReal |k x y|) ENNReal.ofReal_ne_top]
    gcongr
    exact hrow x
  have A2 : ∫⁻ q, ENNReal.ofReal |k q.1 q.2| * ENNReal.ofReal (F q.2 ^ 2) ∂(ν.prod ν) ≤
      ENNReal.ofReal M * I := by
    show _ ≤ ENNReal.ofReal M * ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂ν
    rw [lintegral_prod_symm (fun q : Ω × Ω => ENNReal.ofReal |k q.1 q.2| * ENNReal.ofReal (F q.2 ^ 2))
      (by exact (hkm.mul hF2m).aemeasurable), ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    simp only
    rw [lintegral_mul_const' _ (fun x => ENNReal.ofReal |k x y|) ENNReal.ofReal_ne_top]
    gcongr
    exact hcol y
  have hpt : ∀ q : Ω × Ω, 2 * ENNReal.ofReal ‖F q.1 * k q.1 q.2 * F q.2‖ ≤
      ENNReal.ofReal |k q.1 q.2| * ENNReal.ofReal (F q.1 ^ 2) +
        ENNReal.ofReal |k q.1 q.2| * ENNReal.ofReal (F q.2 ^ 2) := by
    intro q
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (mul_nonneg (abs_nonneg _) (sq_nonneg _)),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hk0 := abs_nonneg (k q.1 q.2)
    nlinarith [mul_nonneg hk0 (sq_nonneg (|F q.1| - |F q.2|)), sq_abs (F q.1), sq_abs (F q.2)]
  have htot : 2 * ∫⁻ q, ENNReal.ofReal ‖F q.1 * k q.1 q.2 * F q.2‖ ∂(ν.prod ν) ≤
      2 * (ENNReal.ofReal M * I) := by
    rw [← lintegral_const_mul' _ _ (by simp), two_mul (ENNReal.ofReal M * I)]
    calc ∫⁻ q, 2 * ENNReal.ofReal ‖F q.1 * k q.1 q.2 * F q.2‖ ∂(ν.prod ν)
        ≤ ∫⁻ q, (ENNReal.ofReal |k q.1 q.2| * ENNReal.ofReal (F q.1 ^ 2) +
          ENNReal.ofReal |k q.1 q.2| * ENNReal.ofReal (F q.2 ^ 2)) ∂(ν.prod ν) :=
          lintegral_mono hpt
      _ = _ := lintegral_add_left (hkm.mul hF1m) _
      _ ≤ _ := add_le_add A1 A2
  have hfin : ∫⁻ q, ENNReal.ofReal ‖F q.1 * k q.1 q.2 * F q.2‖ ∂(ν.prod ν) ≤
      ENNReal.ofReal M * I := by
    have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2' : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    exact (ENNReal.mul_le_mul_iff_right h2 h2').1 htot
  have hlt : ENNReal.ofReal M * I < ∞ := by rw [hI]; exact ENNReal.mul_lt_top (by simp) (by simp)
  have hmeasF : Measurable fun q : Ω × Ω => F q.1 * k q.1 q.2 * F q.2 :=
    ((hFm.comp measurable_fst).mul hk).mul (hFm.comp measurable_snd)
  refine ⟨⟨hmeasF.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_norm]
    exact hfin.trans_lt hlt
  · have := norm_integral_le_lintegral_norm (μ := ν.prod ν)
      (fun q : Ω × Ω => F q.1 * k q.1 q.2 * F q.2)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    have h3 := ENNReal.toReal_mono hlt.ne hfin
    rw [hI, ← ENNReal.ofReal_mul hM, ENNReal.toReal_ofReal
      (mul_nonneg hM (integral_nonneg fun _ => sq_nonneg _))] at h3
    exact h3

end Cells

end RieszPoincare.Providers.PeriodicBulk
