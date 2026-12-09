module

public import Mathlib
public import UniformLSI.Lib.Poincare.Plumbing
public import UniformLSI.Lib.Poincare.TorusFourier

/-!
# Poincaré inequality on `ι → 𝕋` with constant `1/(4π²)`

For `u`, `v c` bounded measurable with `τ ↦ u (x + shift c τ)` differentiable with derivative
`v c (x + shift c τ)`, `Var(u) ≤ (1/(4π²)) ∑_c ∫ (v c)²` (Parseval + `ĉ_k(v c) = 2π i k_c ĉ_k(u)`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Real

namespace UniformLSI.Lib.Poincare

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem integrable_of_bdd {u : (ι → UnitAddCircle) → ℝ} (hum : Measurable u)
    (hub : ∃ B, ∀ x, |u x| ≤ B) : Integrable u (torusMeasure ι) := by
  obtain ⟨B, hB⟩ := hub
  exact Integrable.mono' (integrable_const B) hum.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using hB x)

omit [DecidableEq ι] in
theorem integrable_sq_of_bdd {u : (ι → UnitAddCircle) → ℝ} (hum : Measurable u)
    (hub : ∃ B, ∀ x, |u x| ≤ B) : Integrable (fun x => u x ^ 2) (torusMeasure ι) := by
  obtain ⟨B, hB⟩ := hub
  refine Integrable.mono' (integrable_const (B ^ 2)) (hum.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2

omit [DecidableEq ι] in
/-- Parseval for a bounded measurable real function on `ι → 𝕋`. -/
theorem hasSum_sq_coeff {u : (ι → UnitAddCircle) → ℝ} (hum : Measurable u)
    (hub : ∃ B, ∀ x, |u x| ≤ B) :
    HasSum (fun k : ι → ℤ => ‖UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k‖ ^ 2)
      (∫ x, u x ^ 2 ∂torusMeasure ι) := by
  obtain ⟨B, hB⟩ := hub
  have hmem : MemLp (fun x => (u x : ℂ)) 2 (torusMeasure ι) :=
    MemLp.of_bound (Complex.measurable_ofReal.comp hum).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => by simpa using hB x)
  let f := hmem.toLp (fun x => (u x : ℂ))
  have hP := UnitAddTorus.hasSum_sq_mFourierCoeff (d := ι) f
  have hco : ∀ k, UnitAddTorus.mFourierCoeff (f : (ι → UnitAddCircle) → ℂ) k =
      UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k := by
    intro k
    rw [mFourierCoeff_eq, mFourierCoeff_eq]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hmem] with x hx
    rw [hx]
  have hint : ∫ t, ‖f t‖ ^ 2 ∂torusMeasure ι = ∫ x, u x ^ 2 ∂torusMeasure ι := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hmem] with x hx
    rw [hx]; simp
  have hP2 : HasSum (fun i : ι → ℤ => ‖UnitAddTorus.mFourierCoeff (f : (ι → UnitAddCircle) → ℂ) i‖ ^ 2)
      (∫ t, ‖f t‖ ^ 2 ∂torusMeasure ι) := hP
  rw [hint] at hP2
  simpa only [hco] using hP2

/-- **Poincaré inequality on `ι → 𝕋`** with the sharp constant `1/(4π²)`. -/
theorem poincare_torus (u : (ι → UnitAddCircle) → ℝ) (v : ι → (ι → UnitAddCircle) → ℝ)
    (hum : Measurable u) (hvm : ∀ c, Measurable (v c)) (hub : ∃ B, ∀ x, |u x| ≤ B)
    (hvb : ∀ c, ∃ B, ∀ x, |v c x| ≤ B)
    (hd : ∀ c x t, HasDerivAt (fun τ : ℝ => u (x + shift c τ)) (v c (x + shift c t)) t) :
    ∫ x, (u x - ∫ y, u y ∂torusMeasure ι) ^ 2 ∂torusMeasure ι ≤
      (1 / (4 * π ^ 2)) * ∑ c, ∫ x, v c x ^ 2 ∂torusMeasure ι := by
  set m : ℝ := ∫ y, u y ∂torusMeasure ι with hm
  set a : (ι → ℤ) → ℝ := fun k => ‖UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k‖ ^ 2 with ha
  have hS := hasSum_sq_coeff hum hub
  -- the zero coefficient
  have ha0 : a 0 = m ^ 2 := by
    have : UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) 0 = (m : ℂ) := by
      rw [mFourierCoeff_eq]
      simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, smul_eq_mul,
        one_mul]
      rw [integral_complex_ofReal]
    simp only [ha, this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- variance identity
  have hvar : ∫ x, (u x - m) ^ 2 ∂torusMeasure ι = ∫ x, u x ^ 2 ∂torusMeasure ι - m ^ 2 := by
    have h1 := integrable_of_bdd hum hub
    have h2 := integrable_sq_of_bdd hum hub
    have : (fun x => (u x - m) ^ 2) = fun x => u x ^ 2 - 2 * m * u x + m ^ 2 := by
      funext x; ring
    have e1 : ∫ x, (u x ^ 2 - 2 * m * u x + m ^ 2) ∂torusMeasure ι =
        ∫ x, (u x ^ 2 - 2 * m * u x) ∂torusMeasure ι + ∫ _x, m ^ 2 ∂torusMeasure ι :=
      integral_add (h2.sub (h1.const_mul _)) (integrable_const _)
    have e2 : ∫ x, (u x ^ 2 - 2 * m * u x) ∂torusMeasure ι =
        ∫ x, u x ^ 2 ∂torusMeasure ι - ∫ x, 2 * m * u x ∂torusMeasure ι :=
      integral_sub h2 (h1.const_mul _)
    have e3 : ∫ x, 2 * m * u x ∂torusMeasure ι = 2 * m * m := by
      rw [integral_const_mul, ← hm]
    rw [this, e1, e2, e3]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  -- derivative coefficients
  have hcoef : ∀ c k, ‖UnitAddTorus.mFourierCoeff (fun x => (v c x : ℂ)) k‖ ^ 2 =
      (2 * π * (k c)) ^ 2 * a k := by
    intro c k
    rw [mFourierCoeff_deriv u (v c) c hum (hvm c) hub (hvb c) (hd c) k, norm_mul]
    have : ‖(2 * π * Complex.I * (k c : ℂ))‖ = 2 * π * |(k c : ℝ)| := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
      simp [abs_of_pos Real.pi_pos]
    rw [this, mul_pow, ha]
    simp only
    rw [mul_pow, sq_abs]
    ring
  have hB : HasSum (fun k : ι → ℤ => ∑ c, ‖UnitAddTorus.mFourierCoeff (fun x => (v c x : ℂ)) k‖ ^ 2)
      (∑ c, ∫ x, v c x ^ 2 ∂torusMeasure ι) :=
    hasSum_sum fun c _ => hasSum_sq_coeff (hvm c) (hvb c)
  have hA : HasSum (fun k : ι → ℤ => 4 * π ^ 2 * (a k - if k = 0 then a 0 else 0))
      (4 * π ^ 2 * (∫ x, u x ^ 2 ∂torusMeasure ι - a 0)) :=
    (hS.sub (hasSum_ite_eq (0 : ι → ℤ) (a 0))).mul_left _
  have hle : ∀ k : ι → ℤ, 4 * π ^ 2 * (a k - if k = 0 then a 0 else 0) ≤
      ∑ c, ‖UnitAddTorus.mFourierCoeff (fun x => (v c x : ℂ)) k‖ ^ 2 := by
    intro k
    simp only [hcoef]
    have hnn : 0 ≤ a k := by simp only [ha]; positivity
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte, sub_zero]
      have h1 : 1 ≤ ∑ c, ((k c : ℤ) : ℝ) ^ 2 := by
        obtain ⟨c, hc⟩ := Function.ne_iff.mp hk
        have hc' : (1 : ℝ) ≤ ((k c : ℤ) : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ (k c) ^ 2 := by
            have := sq_pos_of_ne_zero (show k c ≠ 0 from hc)
            omega
          exact_mod_cast this
        exact hc'.trans (Finset.single_le_sum (f := fun c => ((k c : ℤ) : ℝ) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ c))
      have h2 : ∑ c, (2 * π * (k c)) ^ 2 * a k = 4 * π ^ 2 * a k * ∑ c, ((k c : ℤ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_; ring
      rw [h2]
      have h3 : 0 ≤ 4 * π ^ 2 * a k := by positivity
      nlinarith
  have key := hasSum_le hle hA hB
  have hpi : 0 < 4 * π ^ 2 := by positivity
  rw [ha0] at key
  rw [hvar, one_div, ← div_eq_inv_mul, le_div_iff₀ hpi]
  linarith

end UniformLSI.Lib.Poincare
