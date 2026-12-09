module

public import Mathlib

/-!
# Gaussian observation kernels

The density `g_μ(y) = Π_j (2π)^{-1/2} e^{-(y_j - μ_j)²/2}` of a standard Gaussian vector centred
at `μ`, its zeroth, first and second moments, and a Fubini criterion for functions of `(y, ω)`
dominated by `g_{μ(ω)}(y) (1 + |y - μ(ω)|²)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace UniformLSI.Lib.SmoothTransfer

/-- One-dimensional standard Gaussian density centred at `m`. -/
noncomputable def gpdf (m x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - m) ^ 2 / 2)

theorem gpdf_eq (m x : ℝ) : gpdf m x = gaussianPDFReal m 1 x := by
  simp [gpdf, gaussianPDFReal_def]

theorem gpdf_pos (m x : ℝ) : 0 < gpdf m x := by
  unfold gpdf; positivity

theorem continuous_gpdf : Continuous fun p : ℝ × ℝ => gpdf p.1 p.2 := by
  unfold gpdf; fun_prop

theorem integrable_gpdf (m : ℝ) : Integrable (gpdf m) := by
  have : gpdf m = gaussianPDFReal m 1 := funext (gpdf_eq m)
  rw [this]; exact integrable_gaussianPDFReal m 1

theorem integral_gpdf (m : ℝ) : ∫ x, gpdf m x = 1 := by
  simp_rw [gpdf_eq]; exact integral_gaussianPDFReal_eq_one m one_ne_zero

theorem integral_gpdf_mul_sq (m : ℝ) : ∫ x, gpdf m x * (x - m) ^ 2 = 1 := by
  have h1 : ∫ x, (x - m) ^ 2 ∂gaussianReal m 1 = 1 := by
    have hv := variance_id_gaussianReal (μ := m) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simp only [id_eq] at hv
    rw [integral_id_gaussianReal] at hv
    simpa using hv
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h1
  simpa [gpdf_eq, smul_eq_mul] using h1

theorem integrable_gpdf_mul_sq (m : ℝ) : Integrable fun x => gpdf m x * (x - m) ^ 2 :=
  Integrable.of_integral_ne_zero (by rw [integral_gpdf_mul_sq]; exact one_ne_zero)

theorem integrable_gpdf_mul (m : ℝ) : Integrable fun x => gpdf m x * (x - m) := by
  refine ((integrable_gpdf m).add (integrable_gpdf_mul_sq m)).mono'
    ((continuous_gpdf.comp (continuous_const.prodMk continuous_id)).mul
      (continuous_id.sub continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hg := (gpdf_pos m x).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg, Pi.add_apply]
  have : |x - m| ≤ 1 + (x - m) ^ 2 := by
    nlinarith [abs_nonneg (x - m), sq_abs (x - m)]
  nlinarith

theorem integral_gpdf_mul (m : ℝ) : ∫ x, gpdf m x * (x - m) = 0 := by
  have h1 : ∫ x, (x - m) ∂gaussianReal m 1 = 0 := by
    have hi : Integrable (fun x : ℝ => x) (gaussianReal m 1) :=
      (memLp_id_gaussianReal (μ := m) (v := 1) 1).integrable le_rfl
    rw [integral_sub hi (integrable_const m), integral_id_gaussianReal]
    simp
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h1
  simpa [gpdf_eq, smul_eq_mul] using h1

/-! ### Products -/

variable {ι : Type*} [Fintype ι]

/-- `g_μ(y) = Π_j gpdf(μ_j, y_j)`. -/
noncomputable def gk (μ y : ι → ℝ) : ℝ := ∏ j, gpdf (μ j) (y j)

theorem gk_pos (μ y : ι → ℝ) : 0 < gk μ y := Finset.prod_pos fun _ _ => gpdf_pos _ _

theorem measurable_gpdf_comp {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => gpdf (f a) (g a) := by
  unfold gpdf
  exact measurable_const.mul (((hg.sub hf).pow_const 2).neg.div_const 2).exp

theorem measurable_gk_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Ω → ι → ℝ} (hμ : Measurable μ) :
    Measurable fun p : (ι → ℝ) × Ω => gk (μ p.2) p.1 := by
  unfold gk
  exact Finset.measurable_prod _ fun j _ => measurable_gpdf_comp
    ((measurable_pi_apply j).comp (hμ.comp measurable_snd))
    ((measurable_pi_apply j).comp measurable_fst)

theorem gk_mul_prod (μ y : ι → ℝ) (e : ι → ℝ → ℝ) :
    gk μ y * ∏ j, e j (y j) = ∏ j, gpdf (μ j) (y j) * e j (y j) := by
  unfold gk; rw [Finset.prod_mul_distrib]

theorem integrable_gk_mul_prod (μ : ι → ℝ) (e : ι → ℝ → ℝ)
    (he : ∀ j, Integrable fun t => gpdf (μ j) t * e j t) :
    Integrable fun y : ι → ℝ => gk μ y * ∏ j, e j (y j) := by
  simp_rw [gk_mul_prod]
  exact Integrable.fintype_prod (f := fun j t => gpdf (μ j) t * e j t) he

theorem integral_gk_mul_prod (μ : ι → ℝ) (e : ι → ℝ → ℝ) :
    ∫ y : ι → ℝ, gk μ y * ∏ j, e j (y j) = ∏ j, ∫ t, gpdf (μ j) t * e j t := by
  simp_rw [gk_mul_prod]
  exact integral_fintype_prod_volume_eq_prod (fun j t => gpdf (μ j) t * e j t)

/-- The factor `t ↦ (t - m)^{[j = l]}`. -/
noncomputable def sel [DecidableEq ι] (μ : ι → ℝ) (l j : ι) (t : ℝ) : ℝ :=
  if j = l then t - μ j else 1

theorem prod_sel [DecidableEq ι] (μ y : ι → ℝ) (l : ι) :
    ∏ j, sel μ l j (y j) = y l - μ l := by
  unfold sel; simp

omit [Fintype ι] in
theorem integrable_gpdf_sel [DecidableEq ι] (μ : ι → ℝ) (l j : ι) :
    Integrable fun t => gpdf (μ j) t * sel μ l j t := by
  unfold sel; split_ifs
  · exact integrable_gpdf_mul _
  · simpa using integrable_gpdf _

omit [Fintype ι] in
theorem integrable_gpdf_sel_sel [DecidableEq ι] (μ : ι → ℝ) (l l' j : ι) :
    Integrable fun t => gpdf (μ j) t * (sel μ l j t * sel μ l' j t) := by
  unfold sel; split_ifs with h1 h2 h2
  · have : (fun t => gpdf (μ j) t * ((t - μ j) * (t - μ j))) =
        fun t => gpdf (μ j) t * (t - μ j) ^ 2 := funext fun t => by ring
    rw [this]; exact integrable_gpdf_mul_sq _
  · simpa using integrable_gpdf_mul _
  · simpa using integrable_gpdf_mul _
  · simpa using integrable_gpdf _

theorem integral_gk (μ : ι → ℝ) : ∫ y, gk μ y = 1 := by
  have h := integral_gk_mul_prod μ (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  exact Finset.prod_eq_one fun j _ => integral_gpdf _

theorem integrable_gk (μ : ι → ℝ) : Integrable (gk μ) := by
  have h := integrable_gk_mul_prod μ (fun _ _ => 1) fun j => by simpa using integrable_gpdf _
  simpa using h

theorem integrable_gk_mul_sub [DecidableEq ι] (μ : ι → ℝ) (l : ι) :
    Integrable fun y : ι → ℝ => gk μ y * (y l - μ l) := by
  have h := integrable_gk_mul_prod μ (sel μ l) (integrable_gpdf_sel μ l)
  simpa only [prod_sel] using h

theorem integral_gk_mul_sub [DecidableEq ι] (μ : ι → ℝ) (l : ι) :
    ∫ y, gk μ y * (y l - μ l) = 0 := by
  have h := integral_gk_mul_prod μ (sel μ l)
  simp only [prod_sel] at h
  rw [h]
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  simp [sel, integral_gpdf_mul]

theorem prod_sel_sel [DecidableEq ι] (μ y : ι → ℝ) (l l' : ι) :
    ∏ j, (sel μ l j (y j) * sel μ l' j (y j)) = (y l - μ l) * (y l' - μ l') := by
  rw [Finset.prod_mul_distrib, prod_sel, prod_sel]

theorem integrable_gk_mul_sub_mul [DecidableEq ι] (μ : ι → ℝ) (l l' : ι) :
    Integrable fun y : ι → ℝ => gk μ y * ((y l - μ l) * (y l' - μ l')) := by
  have h := integrable_gk_mul_prod μ (fun j t => sel μ l j t * sel μ l' j t)
    (integrable_gpdf_sel_sel μ l l')
  simpa only [prod_sel_sel] using h

theorem integral_gk_mul_sub_mul [DecidableEq ι] (μ : ι → ℝ) (l l' : ι) :
    ∫ y, gk μ y * ((y l - μ l) * (y l' - μ l')) = if l = l' then 1 else 0 := by
  have h := integral_gk_mul_prod μ (fun j t => sel μ l j t * sel μ l' j t)
  simp only [prod_sel_sel] at h
  rw [h]
  split_ifs with hll
  · subst hll
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hj : j = l
    · subst hj
      simp only [sel, ↓reduceIte]
      have : (fun t => gpdf (μ j) t * ((t - μ j) * (t - μ j))) =
          fun t => gpdf (μ j) t * (t - μ j) ^ 2 := funext fun t => by ring
      rw [this, integral_gpdf_mul_sq]
    · simp [sel, hj, integral_gpdf]
  · refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    have hne : l ≠ l' := hll
    simp [sel, hne, integral_gpdf_mul]

theorem integrable_gk_mul_sq [DecidableEq ι] (μ : ι → ℝ) (l : ι) :
    Integrable fun y : ι → ℝ => gk μ y * (y l - μ l) ^ 2 := by
  have h := integrable_gk_mul_sub_mul μ l l
  simpa only [← sq] using h

theorem integral_gk_mul_sq [DecidableEq ι] (μ : ι → ℝ) (l : ι) :
    ∫ y, gk μ y * (y l - μ l) ^ 2 = 1 := by
  have h := integral_gk_mul_sub_mul μ l l
  simpa only [← sq, ↓reduceIte] using h

theorem integrable_gk_poly [DecidableEq ι] (μ : ι → ℝ) :
    Integrable fun y : ι → ℝ => gk μ y * (1 + ∑ j, (y j - μ j) ^ 2) := by
  simp_rw [mul_add, mul_one, Finset.mul_sum]
  exact (integrable_gk μ).add (integrable_finsetSum _ fun j _ => integrable_gk_mul_sq μ j)

theorem integral_gk_poly [DecidableEq ι] (μ : ι → ℝ) :
    ∫ y, gk μ y * (1 + ∑ j, (y j - μ j) ^ 2) = 1 + Fintype.card ι := by
  simp_rw [mul_add, mul_one, Finset.mul_sum]
  rw [integral_add (integrable_gk μ) (integrable_finsetSum _ fun j _ => integrable_gk_mul_sq μ j),
    integral_finsetSum _ fun j _ => integrable_gk_mul_sq μ j, integral_gk]
  simp [integral_gk_mul_sq]

/-- **Fubini criterion.** A measurable `H(y, ω)` dominated by `C g_{μ(ω)}(y)(1 + |y - μ(ω)|²)`
is integrable for `dy ⊗ P`. -/
theorem integrable_gauss_prod [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {μ : Ω → ι → ℝ} {H : (ι → ℝ) × Ω → ℝ} (hH : Measurable H) {C : ℝ}
    (hb : ∀ y ω, |H (y, ω)| ≤ C * (gk (μ ω) y * (1 + ∑ j, (y j - μ ω j) ^ 2))) :
    Integrable H ((volume : Measure (ι → ℝ)).prod P) := by
  rw [integrable_prod_iff' hH.aestronglyMeasurable]
  have hy : ∀ ω, Integrable (fun y => H (y, ω)) := fun ω =>
    ((integrable_gk_poly (μ ω)).const_mul C).mono'
      (hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y ω)
  refine ⟨Filter.Eventually.of_forall hy, ?_⟩
  refine Integrable.of_bound (C := C * (1 + Fintype.card ι))
    (hH.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
  calc ∫ y, ‖H (y, ω)‖ ≤ ∫ y, C * (gk (μ ω) y * (1 + ∑ j, (y j - μ ω j) ^ 2)) :=
        integral_mono (hy ω).norm ((integrable_gk_poly (μ ω)).const_mul C) fun y => by
          rw [Real.norm_eq_abs]; exact hb y ω
    _ = C * (1 + Fintype.card ι) := by rw [integral_const_mul, integral_gk_poly]

end UniformLSI.Lib.SmoothTransfer
