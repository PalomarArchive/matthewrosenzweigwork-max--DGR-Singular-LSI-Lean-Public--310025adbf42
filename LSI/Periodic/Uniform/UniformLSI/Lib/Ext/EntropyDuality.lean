module

public import Mathlib
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Lib.Port.Entropy

/-!
# Entropy duality, part 1: the variational lower bound and the `P(M f²)` inequality

Namespace `UniformLSI.Lib.Ext`; statements about the frozen `UniformLSI.entropyExt`.
* `entropyExt_ge_integral_mul`: `∫ F h ≤ Ent_μ(F)` for bounded `h` with `∫ e^h ≤ 1`.
* `integral_mul_sq_le_entropy`: `∫ M f² ≤ Ent_μ(f²) + log (∫ e^M) ∫ f²` (no boundedness of `M`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Ext

open UniformLSI

/-- Pointwise Young-type inequality `a b ≤ a log (a/m) - a + m e^b` for `a ≥ 0`, `m > 0`. -/
theorem young_aux {m a b : ℝ} (hm : 0 < m) (ha : 0 ≤ a) :
    a * b ≤ a * Real.log a - Real.log m * a - a + m * Real.exp b := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using (mul_pos hm (Real.exp_pos b)).le
  · have h1 := Real.add_one_le_exp (b - Real.log a + Real.log m)
    have h2 : Real.exp (b - Real.log a + Real.log m) = Real.exp b * m / a := by
      rw [Real.exp_add, Real.exp_sub, Real.exp_log ha, Real.exp_log hm]
      ring
    rw [h2] at h1
    have h3 : a * (b - Real.log a + Real.log m + 1) ≤ a * (Real.exp b * m / a) :=
      mul_le_mul_of_nonneg_left h1 ha.le
    have h4 : a * (Real.exp b * m / a) = m * Real.exp b := by field_simp
    have h5 : a * (b - Real.log a + Real.log m + 1) =
        a * b - a * Real.log a + Real.log m * a + a := by ring
    linarith

theorem entropyExt_of_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ≥0) (hFm : AEMeasurable F μ)
    (hFlog : Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ) :
    entropyExt μ F hFm = ENNReal.ofReal (∫ x, (F x : ℝ) * Real.log (F x) ∂μ -
      (∫ x, (F x : ℝ) ∂μ) * Real.log (∫ x, (F x : ℝ) ∂μ)) := by
  unfold entropyExt
  simp only [hFlog, ↓reduceIte]

theorem entropyExt_of_not_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ≥0) (hFm : AEMeasurable F μ)
    (hFlog : ¬ Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ) :
    entropyExt μ F hFm = ⊤ := by
  unfold entropyExt
  simp only [hFlog, ↓reduceIte]

/-- `entropyExt` only depends on the a.e.-class of `F`. -/
theorem entropyExt_congr_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F F' : Ω → ℝ≥0) (hFm : AEMeasurable F μ)
    (hFm' : AEMeasurable F' μ) (h : F =ᵐ[μ] F') :
    entropyExt μ F hFm = entropyExt μ F' hFm' := by
  have hG : (fun x => (F x : ℝ)) =ᵐ[μ] fun x => (F' x : ℝ) :=
    h.mono fun x hx => by simp [hx]
  have hL : (fun x => (F x : ℝ) * Real.log (F x)) =ᵐ[μ]
      fun x => (F' x : ℝ) * Real.log (F' x) := h.mono fun x hx => by simp [hx]
  by_cases hI : Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ
  · have hI' : Integrable (fun x => (F' x : ℝ) * Real.log (F' x)) μ := (integrable_congr hL).mp hI
    rw [entropyExt_of_integrable μ F hFm hI, entropyExt_of_integrable μ F' hFm' hI',
      integral_congr_ae hL, integral_congr_ae hG]
  · have hI' : ¬ Integrable (fun x => (F' x : ℝ) * Real.log (F' x)) μ :=
      fun h' => hI ((integrable_congr hL).mpr h')
    rw [entropyExt_of_not_integrable μ F hFm hI, entropyExt_of_not_integrable μ F' hFm' hI']

/-- Core Gibbs-type bound (no boundedness): for `G ≥ 0` integrable with `G log G` integrable and
`m = ∫ G > 0`, `∫ G h ≤ ∫ G log G - m log m - m + m ∫ e^h`. -/
theorem integral_mul_le_core {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G h : Ω → ℝ}
    (hG0 : ∀ x, 0 ≤ G x) (hGi : Integrable G μ)
    (hGl : Integrable (fun x => G x * Real.log (G x)) μ) (hm : 0 < ∫ x, G x ∂μ)
    (hGh : Integrable (fun x => G x * h x) μ) (hE : Integrable (fun x => Real.exp (h x)) μ) :
    ∫ x, G x * h x ∂μ ≤ ∫ x, G x * Real.log (G x) ∂μ -
      (∫ x, G x ∂μ) * Real.log (∫ x, G x ∂μ) - ∫ x, G x ∂μ +
      (∫ x, G x ∂μ) * ∫ x, Real.exp (h x) ∂μ := by
  set m := ∫ x, G x ∂μ with hmdef
  have h1 : Integrable (fun x => G x * Real.log (G x) - Real.log m * G x) μ :=
    hGl.sub (hGi.const_mul _)
  have h2 : Integrable (fun x => G x * Real.log (G x) - Real.log m * G x - G x) μ := h1.sub hGi
  have hR : Integrable (fun x => G x * Real.log (G x) - Real.log m * G x - G x +
      m * Real.exp (h x)) μ := h2.add (hE.const_mul _)
  calc ∫ x, G x * h x ∂μ
      ≤ ∫ x, (G x * Real.log (G x) - Real.log m * G x - G x + m * Real.exp (h x)) ∂μ :=
        integral_mono hGh hR fun x => young_aux hm (hG0 x)
    _ = ∫ x, G x * Real.log (G x) ∂μ - Real.log m * m - m + m * ∫ x, Real.exp (h x) ∂μ := by
        rw [integral_add h2 (hE.const_mul _), integral_sub h1 hGi, integral_sub hGl (hGi.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = _ := by ring

theorem entropyExt_ge_integral_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ≥0) (hFm : AEMeasurable F μ)
    (hFlog : Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ)
    (h : Ω → ℝ) (hhm : Measurable h) (hhb : ∃ C, ∀ x, |h x| ≤ C)
    (hh1 : ∫ x, Real.exp (h x) ∂μ ≤ 1) :
    ∫ x, (F x : ℝ) * h x ∂μ ≤ (entropyExt μ F hFm).toReal := by
  obtain ⟨hFi, hnn⟩ := Port.entropy_formula_nonneg' μ F hFm hFlog
  rw [entropyExt_of_integrable μ F hFm hFlog, ENNReal.toReal_ofReal hnn]
  obtain ⟨C, hC⟩ := hhb
  have hGm : AEStronglyMeasurable (fun x => (F x : ℝ)) μ := hFm.coe_nnreal_real.aestronglyMeasurable
  have hGh : Integrable (fun x => (F x : ℝ) * h x) μ := by
    refine Integrable.mono' (hFi.const_mul C) (hGm.mul hhm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg (F x)),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (F x).2
  have hE : Integrable (fun x => Real.exp (h x)) μ := by
    refine Integrable.mono' (integrable_const (Real.exp C))
      (Real.continuous_exp.measurable.comp hhm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x))
  have hm0 : 0 ≤ ∫ x, (F x : ℝ) ∂μ := integral_nonneg fun x => (F x).2
  rcases hm0.eq_or_lt with hm | hm
  · have hz : (fun x => (F x : ℝ)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => (F x).2) hFi).mp hm.symm
    have : ∫ x, (F x : ℝ) * h x ∂μ = 0 := by
      refine integral_eq_zero_of_ae (hz.mono fun x hx => ?_)
      simp [hx]
    rw [this]; exact hnn |>.trans (le_of_eq rfl) |> fun h' => by linarith
  · have := integral_mul_le_core (μ := μ) (G := fun x => (F x : ℝ)) (h := h) (fun x => (F x).2)
      hFi hFlog hm hGh hE
    have h2 := mul_le_mul_of_nonneg_left hh1 hm.le
    linarith

theorem integral_mul_sq_le_entropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f M : Ω → ℝ) (hf : Measurable f) (_hM : Measurable M)
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hf2l : Integrable (fun x => f x ^ 2 * Real.log (f x ^ 2)) μ)
    (hME : Integrable (fun x => Real.exp (M x)) μ)
    (hMf : Integrable (fun x => M x * f x ^ 2) μ) :
    ∫ x, M x * f x ^ 2 ∂μ ≤
      (entropyExt μ (fun x => (f x ^ 2).toNNReal)
        ((hf.pow_const 2).real_toNNReal.aemeasurable)).toReal +
      Real.log (∫ x, Real.exp (M x) ∂μ) * ∫ x, f x ^ 2 ∂μ := by
  set F : Ω → ℝ≥0 := fun x => (f x ^ 2).toNNReal with hF
  have hFx : ∀ x, (F x : ℝ) = f x ^ 2 := fun x => Real.coe_toNNReal _ (sq_nonneg _)
  have hFlog : Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ := by
    simpa only [hFx] using hf2l
  obtain ⟨hFi, hnn⟩ := Port.entropy_formula_nonneg' μ F ((hf.pow_const 2).real_toNNReal.aemeasurable)
    hFlog
  rw [entropyExt_of_integrable μ F _ hFlog, ENNReal.toReal_ofReal hnn]
  simp only [hFx] at hnn ⊢
  have hm0 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rcases hm0.eq_or_lt with hm | hm
  · have hz : (fun x => f x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hf2).mp hm.symm
    have : ∫ x, M x * f x ^ 2 ∂μ = 0 := by
      refine integral_eq_zero_of_ae (hz.mono fun x hx => ?_)
      simp only [Pi.zero_apply] at hx ⊢
      rw [hx, mul_zero]
    have hm' : ∫ x, f x ^ 2 ∂μ = 0 := hm.symm
    rw [this, hm']
    rw [hm'] at hnn
    linarith
  · set Z := ∫ x, Real.exp (M x) ∂μ with hZ
    have hZpos : 0 < Z := integral_exp_pos hME
    have hGh : Integrable (fun x => f x ^ 2 * (M x - Real.log Z)) μ := by
      have := hMf.sub (hf2.const_mul (Real.log Z))
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]; ring
    have hE : Integrable (fun x => Real.exp (M x - Real.log Z)) μ := by
      have := hME.div_const Z
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only; rw [Real.exp_sub, Real.exp_log hZpos]
    have key := integral_mul_le_core (μ := μ) (G := fun x => f x ^ 2) (h := fun x => M x - Real.log Z)
      (fun x => sq_nonneg _) hf2 hf2l hm hGh hE
    have hI : ∫ x, Real.exp (M x - Real.log Z) ∂μ = 1 := by
      have : (fun x => Real.exp (M x - Real.log Z)) = fun x => Real.exp (M x) / Z := by
        funext x; rw [Real.exp_sub, Real.exp_log hZpos]
      rw [this, integral_div, ← hZ, div_self hZpos.ne']
    have hL : ∫ x, f x ^ 2 * (M x - Real.log Z) ∂μ =
        ∫ x, M x * f x ^ 2 ∂μ - Real.log Z * ∫ x, f x ^ 2 ∂μ := by
      have : (fun x => f x ^ 2 * (M x - Real.log Z)) =
          fun x => M x * f x ^ 2 - Real.log Z * f x ^ 2 := by funext x; ring
      rw [this, integral_sub hMf (hf2.const_mul _), integral_const_mul]
    simp only [hI] at key
    rw [hL] at key
    linarith

end UniformLSI.Lib.Ext
