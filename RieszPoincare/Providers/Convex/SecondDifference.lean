module

public import RieszPoincare.Defs.torusProj
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

set_option autoImplicit false

/-!
# Second differences against the tent kernel

Tools for graph node `eq:semiconvex#lift-equivalence`.  For a smooth compactly supported test
function `φ` and a direction `w`, the second difference `φ(x+w) - 2φ(x) + φ(x-w)` is the average
of the second directional derivative `∂²_w φ(x + t w)` against the tent `max 0 (1 - |t|)`.
Pairing with a continuous function `f` and using Fubini gives
`∫ f (Δ_w φ) = ∫ tent(t) ∫ f(x) ∂²_w φ(x + t w) dx dt`.
-/

open MeasureTheory Set
open scoped ContDiff

namespace RieszPoincare.Providers.Convex

/-- The tent kernel `max 0 (1 - |t|)` on `ℝ`. -/
noncomputable def tent (t : ℝ) : ℝ := max 0 (1 - |t|)

theorem tent_nonneg (t : ℝ) : 0 ≤ tent t := le_max_left _ _

theorem continuous_tent : Continuous tent := by
  unfold tent; fun_prop

theorem tent_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : tent t = 0 := by
  unfold tent; exact max_eq_left (by linarith)

theorem tent_eq_of_abs_le {t : ℝ} (ht : |t| ≤ 1) : tent t = 1 - |t| := by
  unfold tent; exact max_eq_right (by linarith)

theorem hasCompactSupport_tent : HasCompactSupport tent :=
  HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht => by
    apply tent_eq_zero_of_one_le_abs
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- Integrals against the tent reduce to `[-1,1]`. -/
theorem integral_tent_mul (F : ℝ → ℝ) :
    ∫ t, tent t * F t = ∫ t in (-1 : ℝ)..1, (1 - |t|) * F t := by
  rw [intervalIntegral.integral_of_le (by norm_num),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-1 : ℝ) 1)]
  · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [tent_eq_of_abs_le (abs_le.2 ⟨ht.1.le, ht.2⟩)]
  · intro t ht
    rw [tent_eq_zero_of_one_le_abs, zero_mul]
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- One-dimensional identity: `∫_{-1}^{1} (1 - |t|) u''(t) dt = u(1) - 2u(0) + u(-1)`. -/
theorem integral_tent_mul_deriv2 {u u' u'' : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (u'' t) t)
    (hc : Continuous u'') :
    ∫ t in (-1 : ℝ)..1, (1 - |t|) * u'' t = u 1 - 2 * u 0 + u (-1) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => (1 - |t|) * u'' t) volume a b :=
    fun a b => (by fun_prop : Continuous fun t => (1 - |t|) * u'' t).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hint _ _) (hint _ _)]
  have h1 : ∫ t in (-1 : ℝ)..0, (1 - |t|) * u'' t = u' 0 - u 0 + u (-1) := by
    have : ∫ t in (-1 : ℝ)..0, (1 - |t|) * u'' t = ∫ t in (-1 : ℝ)..0, (1 + t) * u'' t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num)] at ht
      simp only [abs_of_nonpos ht.2, sub_neg_eq_add]
    rw [this, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (1 + t) * u' t - u t)]
    · norm_num
    · intro t _
      have : HasDerivAt (fun t => (1 + t) * u' t - u t)
          (1 * u' t + (1 + t) * u'' t - u' t) t :=
        (((hasDerivAt_id' t).const_add 1).mul (hu' t)).sub (hu t)
      exact this.congr_deriv (by ring)
    · exact (by fun_prop : Continuous fun t => (1 + t) * u'' t).intervalIntegrable _ _
  have h2 : ∫ t in (0 : ℝ)..1, (1 - |t|) * u'' t = u 1 - u' 0 - u 0 := by
    have : ∫ t in (0 : ℝ)..1, (1 - |t|) * u'' t = ∫ t in (0 : ℝ)..1, (1 - t) * u'' t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num)] at ht
      simp only [abs_of_nonneg ht.1]
    rw [this, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (1 - t) * u' t + u t)]
    · norm_num; ring
    · intro t _
      have : HasDerivAt (fun t => (1 - t) * u' t + u t)
          (-1 * u' t + (1 - t) * u'' t + u' t) t :=
        (((hasDerivAt_id' t).const_sub 1).mul (hu' t)).add (hu t)
      exact this.congr_deriv (by ring)
    · exact (by fun_prop : Continuous fun t => (1 - t) * u'' t).intervalIntegrable _ _
  rw [h1, h2]; ring

theorem integral_tent : ∫ t, tent t = 1 := by
  have h := integral_tent_mul (fun _ => 1)
  simp only [mul_one] at h
  have h' := integral_tent_mul_deriv2 (u := fun t => t ^ 2 / 2) (u' := fun t => t)
    (u'' := fun _ => 1) (fun t => by simpa using (hasDerivAt_pow 2 t).div_const 2)
    (fun t => hasDerivAt_id t) continuous_const
  simp only [mul_one] at h'
  rw [h, h']; norm_num

theorem integrable_tent : Integrable tent :=
  continuous_tent.integrable_of_hasCompactSupport hasCompactSupport_tent

section Euclid

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The second directional derivative `∂²_w φ(x) = D²φ(x)(w,w)` in the encoding of the frozen
statements. -/
noncomputable def dir2 (φ : E → ℝ) (w : E) (x : E) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ φ y w) x w

theorem contDiff_fderiv_apply {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (w : E) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ φ y w) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem continuous_dir2 {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (w : E) : Continuous (dir2 φ w) := by
  have := (contDiff_fderiv_apply hφ w).continuous_fderiv (by simp)
  unfold dir2
  fun_prop

theorem hasCompactSupport_dir2 {φ : E → ℝ} (hφc : HasCompactSupport φ) (w : E) :
    HasCompactSupport (dir2 φ w) :=
  (hφc.fderiv_apply (𝕜 := ℝ) w).fderiv_apply (𝕜 := ℝ) w

/-- The line identity: `∫ tent(t) ∂²_w φ(x + t w) dt = φ(x+w) - 2φ(x) + φ(x-w)`. -/
theorem integral_tent_mul_dir2 {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (w x : E) :
    ∫ t, tent t * dir2 φ w (x + t • w) = φ (x + w) - 2 * φ x + φ (x - w) := by
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hd2 : Differentiable ℝ (fun y => fderiv ℝ φ y w) :=
    (contDiff_fderiv_apply hφ w).differentiable (by simp)
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • w) w t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  rw [integral_tent_mul, integral_tent_mul_deriv2 (u := fun t => φ (x + t • w))
    (u' := fun t => fderiv ℝ φ (x + t • w) w)]
  · simp [sub_eq_add_neg]
  · intro t
    exact (hd1 _).hasFDerivAt.comp_hasDerivAt t (hline t)
  · intro t
    exact (hd2 _).hasFDerivAt.comp_hasDerivAt t (hline t)
  · exact (continuous_dir2 hφ w).comp (by fun_prop)

/-- Continuity of `r ↦ ∫ f(x) ψ(x + r v) dx` for continuous `f` and compactly supported `ψ`. -/
theorem continuous_integral_mul_comp_add {f ψ : E → ℝ} (hf : Continuous f) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (v : E) :
    Continuous fun r : ℝ => ∫ x, f x * ψ (x + r • v) := by
  have key : ∀ r : ℝ, ∫ x, f x * ψ (x + r • v) = ∫ x in tsupport ψ, f (x - r • v) * ψ x := by
    intro r
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])]
    rw [← integral_sub_right_eq_self (fun x => f x * ψ (x + r • v)) (r • v)]
    simp
  simp_rw [key]
  exact continuous_parametric_integral_of_continuous (f := fun r x => f (x - r • v) * ψ x)
    (by fun_prop) hψc

/-- Integrability on `ℝ × E` of `(t, x) ↦ tent(t) f(x) ψ(x + t w)`. -/
theorem integrable_tent_prod {f ψ : E → ℝ} (hf : Continuous f) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (w : E) :
    Integrable (fun p : ℝ × E => tent p.1 * (f p.2 * ψ (p.2 + p.1 • w)))
      ((volume : Measure ℝ).prod (volume : Measure E)) := by
  have hK : IsCompact ((fun p : ℝ × E => (p.1, p.2 - p.1 • w)) '' (Icc (-1 : ℝ) 1 ×ˢ tsupport ψ)) :=
    (isCompact_Icc.prod hψc).image (by fun_prop)
  have hcs : HasCompactSupport (fun p : ℝ × E => tent p.1 * (f p.2 * ψ (p.2 + p.1 • w))) := by
    refine HasCompactSupport.intro hK fun p hp => ?_
    by_contra hne
    apply hp
    have h1 : tent p.1 ≠ 0 := left_ne_zero_of_mul hne
    have h2 : ψ (p.2 + p.1 • w) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
    refine ⟨(p.1, p.2 + p.1 • w), ⟨?_, subset_tsupport _ h2⟩, by simp⟩
    have : |p.1| ≤ 1 := by
      by_contra h; exact h1 (tent_eq_zero_of_one_le_abs (not_le.1 h).le)
    exact abs_le.1 this
  exact ((continuous_tent.comp continuous_fst).mul
    (by fun_prop : Continuous fun p : ℝ × E => f p.2 * ψ (p.2 + p.1 • w))
    ).integrable_of_hasCompactSupport hcs

/-- Fubini form of the tent identity:
`∫ f (φ(·+w) - 2φ + φ(·-w)) = ∫ tent(t) (∫ f(x) ∂²_w φ(x + t w) dx) dt`. -/
theorem integral_mul_secondDiff {f φ : E → ℝ} (hf : Continuous f) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (w : E) :
    ∫ x, f x * (φ (x + w) - 2 * φ x + φ (x - w)) =
      ∫ t, tent t * ∫ x, f x * dir2 φ w (x + t • w) := by
  have hI := integrable_tent_prod hf (continuous_dir2 hφ w) (hasCompactSupport_dir2 hφc w) w
  calc ∫ x, f x * (φ (x + w) - 2 * φ x + φ (x - w))
      = ∫ x, ∫ t, tent t * (f x * dir2 φ w (x + t • w)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only []
        rw [← integral_tent_mul_dir2 hφ w x, ← integral_const_mul]
        congr 1; funext t; ring
    _ = ∫ t, ∫ x, tent t * (f x * dir2 φ w (x + t • w)) :=
        (integral_integral_swap (f := fun t x => tent t * (f x * dir2 φ w (x + t • w))) hI).symm
    _ = ∫ t, tent t * ∫ x, f x * dir2 φ w (x + t • w) := by
        congr 1; funext t; rw [integral_const_mul]

/-- Translation: `∫ f (φ(·+w) - 2φ + φ(·-w)) = ∫ (f(·-w) - 2f + f(·+w)) φ`. -/
theorem integral_mul_secondDiff_comm {f φ : E → ℝ} (hf : Continuous f) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (w : E) :
    ∫ x, f x * (φ (x + w) - 2 * φ x + φ (x - w)) =
      ∫ x, (f (x - w) - 2 * f x + f (x + w)) * φ x := by
  have hc : ∀ v : E, HasCompactSupport (fun x => f x * φ (x + v)) := fun v =>
    (hφc.comp_homeomorph (Homeomorph.addRight v)).mul_left
  have hi : ∀ v : E, Integrable (fun x => f x * φ (x + v)) := fun v =>
    (by fun_prop : Continuous fun x => f x * φ (x + v)).integrable_of_hasCompactSupport (hc v)
  have hc' : ∀ v : E, HasCompactSupport (fun x => f (x + v) * φ x) := fun v => hφc.mul_left
  have hi' : ∀ v : E, Integrable (fun x => f (x + v) * φ x) := fun v =>
    (by fun_prop : Continuous fun x => f (x + v) * φ x).integrable_of_hasCompactSupport (hc' v)
  have e1 : ∫ x, f x * φ (x + w) = ∫ x, f (x - w) * φ x := by
    rw [← integral_sub_right_eq_self (fun x => f x * φ (x + w)) w]; simp
  have e2 : ∫ x, f x * φ (x - w) = ∫ x, f (x + w) * φ x := by
    rw [← integral_add_right_eq_self (fun x => f x * φ (x - w)) w]; simp
  have lin : ∀ A B C : E → ℝ, Integrable A → Integrable B → Integrable C →
      ∫ x, (A x - 2 * B x + C x) = (∫ x, A x) - 2 * (∫ x, B x) + ∫ x, C x := by
    intro A B C hA hB hC
    have hB2 : Integrable (fun x => 2 * B x) := hB.const_mul 2
    have hAB : Integrable (fun x => A x - 2 * B x) := hA.sub hB2
    rw [integral_add hAB hC, integral_sub hA hB2, integral_const_mul]
  have h0 := hi 0
  have h0' := hi' 0
  have hmw := hi (-w)
  have hmw' := hi' (-w)
  simp only [add_zero, ← sub_eq_add_neg] at h0 h0' hmw hmw'
  rw [show (fun x => f x * (φ (x + w) - 2 * φ x + φ (x - w))) =
      fun x => f x * φ (x + w) - 2 * (f x * φ x) + f x * φ (x - w) by funext x; ring,
    show (fun x => (f (x - w) - 2 * f x + f (x + w)) * φ x) =
      fun x => f (x - w) * φ x - 2 * (f x * φ x) + f (x + w) * φ x by funext x; ring,
    lin _ _ _ (hi w) h0 hmw, lin _ _ _ hmw' h0 (hi' w), e1, e2]

end Euclid

end RieszPoincare.Providers.Convex
