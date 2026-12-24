module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Frozen.PairEnergy
public import UniformLSI.Frozen.Kernel
public import UniformLSI.Frozen.GibbsWeight
public import UniformLSI.Frozen.GibbsLaw
public import UniformLSI.Lib.Kernel.LowerBound

/-!
# Well-definedness of the law (1.2)

With `g` measurable and bounded below by `-L`, the pair energy is `≥ -N²L`, so for `β ≥ 0` the
Boltzmann factor is in `(0, e^{βNL}]`. The product density `∏ qᵢ(xᵢ)` is integrable with
integral `1`. Hence the weight is integrable, `Z > 0`, and `P = Z⁻¹ W m^{⊗N}` is a probability
measure.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace UniformLSI.Lib.Gibbs

open UniformLSI

variable {d N : ℕ}

theorem pairEnergy_ge {g : Torus d → ℝ} {L : ℝ} (hL : 0 ≤ L) (hg : ∀ x, -L ≤ g x)
    (X : Config d N) : -((N : ℝ) * N * L) ≤ pairEnergy g X := by
  unfold pairEnergy
  have h : ∀ i j : Fin N, -L ≤ (if i < j then g (X i - X j) else 0) := fun i j => by
    split_ifs
    · exact hg _
    · linarith
  calc -((N : ℝ) * N * L) = ∑ _i : Fin N, ∑ _j : Fin N, (-L) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

theorem measurable_pairEnergy {g : Torus d → ℝ} (hg : Measurable g) :
    Measurable (pairEnergy (N := N) g) := by
  unfold pairEnergy
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  by_cases h : i < j
  · simp only [h, ↓reduceIte]
    exact hg.comp ((continuous_apply i).sub (continuous_apply j)).measurable
  · simp only [h, ↓reduceIte]
    exact measurable_const

theorem measurable_gibbsWeight {g : Torus d → ℝ} (hg : Measurable g) (β : ℝ)
    {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i)) :
    Measurable (gibbsWeight g β q) := by
  unfold gibbsWeight
  exact (Real.measurable_exp.comp (measurable_const.mul (measurable_pairEnergy hg))).mul
    (Finset.measurable_prod _ fun i _ => (hqm i).comp (measurable_pi_apply i))

/-- Well-definedness for a general measurable interaction bounded below. -/
theorem gibbs_wellDefined_of_lowerBound {g : Torus d → ℝ} (hg : Measurable g) {L : ℝ}
    (hL : 0 ≤ L) (hgL : ∀ x, -L ≤ g x) {β : ℝ} (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ}
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    Integrable (gibbsWeight g β q) (configHaar d N) ∧
      0 < ∫ X, gibbsWeight g β q X ∂configHaar d N ∧
      IsProbabilityMeasure ((configHaar d N).withDensity fun X =>
        ENNReal.ofReal (gibbsWeight g β q X / ∫ Y, gibbsWeight g β q Y ∂configHaar d N)) := by
  set P : Config d N → ℝ := fun X => ∏ i, q i (X i) with hP_def
  have hqi : ∀ i, Integrable (q i) (torusHaar d) := fun i => by
    by_contra h
    have := hq1 i
    rw [integral_undef h] at this
    exact zero_ne_one this
  have hPi : Integrable P (configHaar d N) := Integrable.fintype_prod (f := q) hqi
  have hP1 : ∫ X, P X ∂configHaar d N = 1 := by
    have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (f := fun i => q i)
      (μ := fun _ : Fin N => torusHaar d)
    refine this.trans ?_
    exact Finset.prod_eq_one fun i _ => hq1 i
  have hP0 : 0 ≤ᵐ[configHaar d N] P := by
    have h : ∀ᵐ X ∂configHaar d N, ∀ i, 0 ≤ q i (X i) :=
      ae_all_iff.mpr fun i =>
        (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => torusHaar d) (i := i)).eventually
          (hq0 i)
    filter_upwards [h] with X hX
    exact Finset.prod_nonneg fun i _ => hX i
  set K : ℝ := Real.exp (β / N * (N * N * L)) with hK_def
  have hexp : ∀ X : Config d N, Real.exp (-(β / N) * pairEnergy g X) ≤ K := fun X => by
    rw [Real.exp_le_exp]
    have h1 := pairEnergy_ge hL hgL X
    have h2 : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg N)
    have := mul_le_mul_of_nonneg_left (neg_le.mp h1) h2
    linarith
  have hW : ∀ X, gibbsWeight g β q X = Real.exp (-(β / N) * pairEnergy g X) * P X := fun X => rfl
  have hWi : Integrable (gibbsWeight g β q) (configHaar d N) := by
    refine (hPi.norm.const_mul K).mono' (measurable_gibbsWeight hg β hqm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => ?_)
    rw [hW, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hexp X) (norm_nonneg _)
  have hW0 : 0 ≤ᵐ[configHaar d N] gibbsWeight g β q := by
    filter_upwards [hP0] with X hX
    rw [hW]
    exact mul_nonneg (Real.exp_pos _).le hX
  have hsupp : Function.support (gibbsWeight g β q) = Function.support P := by
    ext X
    simp only [Function.mem_support, hW, ne_eq, mul_eq_zero, (Real.exp_pos _).ne', false_or]
  have hZ : 0 < ∫ X, gibbsWeight g β q X ∂configHaar d N := by
    rw [integral_pos_iff_support_of_nonneg_ae hW0 hWi, hsupp,
      ← integral_pos_iff_support_of_nonneg_ae hP0 hPi, hP1]
    exact one_pos
  refine ⟨hWi, hZ, ⟨?_⟩⟩
  set Z := ∫ X, gibbsWeight g β q X ∂configHaar d N with hZ_def
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := ofReal_integral_eq_lintegral_ofReal (hWi.div_const Z)
    (hW0.mono fun X hX => div_nonneg hX hZ.le)
  rw [← h, integral_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- **Well-definedness of (1.2)** for the kernel `g_ε`. -/
theorem gibbsLaw_wellDefined' {d N : ℕ} (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) (β : ℝ) (hβ : 0 ≤ β) (q : Fin N → Torus d → ℝ)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    Integrable (gibbsWeight (kernel d s a hd hs hsd ha ε) β q) (configHaar d N) ∧
    0 < ∫ X, gibbsWeight (kernel d s a hd hs hsd ha ε) β q X ∂configHaar d N ∧
    IsProbabilityMeasure (gibbsLaw s a hd hs hsd ha ε β hβ q hqm hq0 hq1) := by
  obtain ⟨L, hL, hgL⟩ := Lib.Kernel.kernel_lower_bound d s a hd hs hsd ha
  exact gibbs_wellDefined_of_lowerBound (Lib.Kernel.measurable_kernel d s a hd hs hsd ha ε) hL
    (hgL ε) hβ hqm hq0 hq1

end UniformLSI.Lib.Gibbs
