module

public import Mathlib
public import UniformLSI.Lib.Poincare.Plumbing

/-!
# Fourier coefficients of directional derivatives on `ι → 𝕋`

If `u` and `v` are bounded measurable and `τ ↦ u (x + shift c τ)` has derivative `v (x + shift c τ)`
for all `x, τ`, then `ĉ_k(v) = 2π i k_c ĉ_k(u)` (differentiation under the integral applied to the
translation identity `ĉ_k(u(· + shift c τ)) = e^{2π i k_c τ} ĉ_k(u)`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Real

namespace UniformLSI.Lib.Poincare

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Translation of the `c`-th coordinate by `t ∈ ℝ`. -/
noncomputable def shift (c : ι) (t : ℝ) : ι → UnitAddCircle := Pi.single c ((t : ℝ) : UnitAddCircle)

omit [Fintype ι] in
theorem shift_neg (c : ι) (t : ℝ) : -shift c t = shift c (-t) := by
  ext j
  by_cases h : j = c
  · subst h; simp [shift]
  · simp [shift, h]

omit [DecidableEq ι] in
theorem mFourierCoeff_eq (f : (ι → UnitAddCircle) → ℂ) (k : ι → ℤ) :
    UnitAddTorus.mFourierCoeff f k = ∫ x, UnitAddTorus.mFourier (-k) x • f x ∂torusMeasure ι := rfl

omit [DecidableEq ι] in
theorem mFourier_add_apply (n : ι → ℤ) (x y : ι → UnitAddCircle) :
    UnitAddTorus.mFourier n (x + y) = UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem mFourier_shift (n : ι → ℤ) (c : ι) (t : ℝ) :
    UnitAddTorus.mFourier n (shift c t) = Complex.exp (2 * π * Complex.I * (n c) * t) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single c]
  · simp only [shift, Pi.single_eq_same]
    rw [fourier_coe_apply]
    simp
  · intro j _ hj
    simp [shift, Pi.single_eq_of_ne hj]
  · simp

theorem mFourierCoeff_shift (u : (ι → UnitAddCircle) → ℝ) (c : ι) (t : ℝ) (k : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => (u (x + shift c t) : ℂ)) k =
      Complex.exp (2 * π * Complex.I * (k c) * t) *
        UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k := by
  rw [mFourierCoeff_eq, mFourierCoeff_eq]
  set s := shift c t with hs
  have h1 : ∀ x, UnitAddTorus.mFourier (-k) x • (u (x + s) : ℂ) =
      (fun y => UnitAddTorus.mFourier (-k) (y - s) • (u y : ℂ)) (x + s) := by
    intro x; simp
  simp_rw [h1]
  rw [integral_add_right_eq_self (μ := torusMeasure ι)
    (fun y => UnitAddTorus.mFourier (-k) (y - s) • (u y : ℂ)) s, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h2 : UnitAddTorus.mFourier (-k) (y - s) =
      UnitAddTorus.mFourier (-k) y * Complex.exp (2 * π * Complex.I * (k c) * t) := by
    rw [sub_eq_add_neg, mFourier_add_apply, hs, shift_neg, mFourier_shift]
    simp
  simp only [smul_eq_mul, h2]
  ring

omit [DecidableEq ι] in
theorem norm_mFourier_apply' (n : ι → ℤ) (x : ι → UnitAddCircle) :
    ‖UnitAddTorus.mFourier n x‖ = 1 := by
  have h : UnitAddTorus.mFourier n x = ∏ i, fourier (n i) (x i) := rfl
  rw [h, norm_prod]
  exact Finset.prod_eq_one fun i _ => Circle.norm_coe _

theorem mFourierCoeff_deriv (u v : (ι → UnitAddCircle) → ℝ) (c : ι) (hum : Measurable u)
    (hvm : Measurable v) (hub : ∃ B, ∀ x, |u x| ≤ B) (hvb : ∃ B, ∀ x, |v x| ≤ B)
    (hd : ∀ x t, HasDerivAt (fun τ : ℝ => u (x + shift c τ)) (v (x + shift c t)) t) (k : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => (v x : ℂ)) k =
      (2 * π * Complex.I * (k c)) * UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k := by
  obtain ⟨Bu, hBu⟩ := hub
  obtain ⟨Bv, hBv⟩ := hvb
  let F : ℝ → (ι → UnitAddCircle) → ℂ := fun τ x =>
    UnitAddTorus.mFourier (-k) x * (u (x + shift c τ) : ℂ)
  let F' : ℝ → (ι → UnitAddCircle) → ℂ := fun τ x =>
    UnitAddTorus.mFourier (-k) x * (v (x + shift c τ) : ℂ)
  have hFm : ∀ τ, AEStronglyMeasurable (F τ) (torusMeasure ι) := fun τ =>
    ((UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable).mul
      (Complex.measurable_ofReal.comp (hum.comp (measurable_add_const _))).aestronglyMeasurable
  have hF'm : ∀ τ, AEStronglyMeasurable (F' τ) (torusMeasure ι) := fun τ =>
    ((UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable).mul
      (Complex.measurable_ofReal.comp (hvm.comp (measurable_add_const _))).aestronglyMeasurable
  have hFint : Integrable (F 0) (torusMeasure ι) := by
    refine Integrable.mono' (integrable_const Bu) (hFm 0) (Filter.Eventually.of_forall fun x => ?_)
    simp only [F, norm_mul, norm_mFourier_apply', one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hBu _
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := torusMeasure ι) (F := F)
    (F' := F') (x₀ := 0) (bound := fun _ => Bv)
    (Filter.univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 0) (Filter.Eventually.of_forall hFm)
    hFint (hF'm 0)
    (Filter.Eventually.of_forall fun x τ _ => by
      simp only [F', norm_mul, norm_mFourier_apply', one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hBv _)
    (integrable_const _)
    (Filter.Eventually.of_forall fun x τ _ =>
      ((hd x τ).ofReal_comp).const_mul (UnitAddTorus.mFourier (-k) x))).2
  have hcoef : (fun τ : ℝ => ∫ x, F τ x ∂torusMeasure ι) = fun τ : ℝ =>
      Complex.exp (2 * π * Complex.I * (k c) * (τ : ℂ)) *
        UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k := by
    funext τ
    rw [← mFourierCoeff_shift u c τ k, mFourierCoeff_eq]
    simp [F]
  rw [hcoef] at key
  have h2 : HasDerivAt (fun τ : ℝ => Complex.exp (2 * π * Complex.I * (k c) * (τ : ℂ)) *
      UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k)
      ((2 * π * Complex.I * (k c)) * UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k) 0 := by
    have h3 : HasDerivAt (fun τ : ℝ => (2 * π * Complex.I * (k c) : ℂ) * (τ : ℂ))
        (2 * π * Complex.I * (k c)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (2 * π * Complex.I * (k c) : ℂ)
    have h4 := (h3.cexp).mul_const (UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h4
  have h5 := key.unique h2
  rw [mFourierCoeff_eq]
  simpa [F', shift] using h5

end UniformLSI.Lib.Poincare
