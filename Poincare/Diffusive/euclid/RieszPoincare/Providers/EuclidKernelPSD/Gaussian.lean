import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positive semidefiniteness of the Gaussian kernel on `ℝ^d`

For `t > 0` and `h ∈ L¹(ℝ^d)`,
`∬ h(x) e^{-t|x-y|²} h(y) dx dy ≥ 0`.

Route: the factorisation `e^{-t|x-y|²} = C_t⁻¹ ∫ e^{-2t|x-z|²} e^{-2t|z-y|²} dz`
(`C_t = ∫ e^{-4t|w|²} dw > 0`), which follows from the parallelogram law, and Fubini, giving
`∬ h h e^{-t|x-y|²} = C_t⁻¹ ∫ (∫ h(x) e^{-2t|x-z|²} dx)² dz ≥ 0`.

This is the Gaussian ingredient of `pr:euclidean-bulk#riesz-kernel-positive-definite`
(source L2383–L2390: "The Gaussian kernels are positive definite").
-/

open MeasureTheory Real

namespace RieszPoincare.EuclidKernelPSD

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The Gaussian `w ↦ e^{-b|w|²}` is integrable for `b > 0`. -/
lemma integrable_gauss {b : ℝ} (hb : 0 < b) :
    Integrable (fun w : E d => Real.exp (-b * ‖w‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

/-- The Gaussian mass `C_b = ∫ e^{-b|w|²} dw` is positive for `b > 0`. -/
lemma integral_gauss_pos {b : ℝ} (hb : 0 < b) :
    0 < ∫ w : E d, Real.exp (-b * ‖w‖ ^ 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _

/-- Parallelogram identity behind the Gaussian factorisation. -/
lemma gauss_exponent (t : ℝ) (x y z : E d) :
    -(2 * t) * ‖x - z‖ ^ 2 + -(2 * t) * ‖z - y‖ ^ 2 =
      -t * ‖x - y‖ ^ 2 + -(4 * t) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2 := by
  set u : E d := (1 / 2 : ℝ) • (x - y)
  set w : E d := z - (1 / 2 : ℝ) • (x + y)
  have h1 : x - z = u - w := by
    simp only [u, w, smul_sub, smul_add]; module
  have h2 : z - y = u + w := by
    simp only [u, w, smul_sub, smul_add]; module
  have h3 : x - y = (2 : ℝ) • u := by
    simp only [u, smul_smul]; norm_num
  have hpar := parallelogram_law_with_norm ℝ u w
  rw [h1, h2, h3, norm_smul, Real.norm_two]
  linear_combination (-2 * t) * hpar

/-- The Gaussian factor integrand, rewritten as a translated Gaussian. -/
lemma gauss_factor_eq (t : ℝ) (x y : E d) :
    (fun z : E d => Real.exp (-(2 * t) * ‖x - z‖ ^ 2) * Real.exp (-(2 * t) * ‖z - y‖ ^ 2)) =
      fun z => Real.exp (-t * ‖x - y‖ ^ 2) *
        Real.exp (-(4 * t) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2) := by
  funext z
  rw [← Real.exp_add, ← Real.exp_add, gauss_exponent]

lemma integrable_gauss_factor {t : ℝ} (ht : 0 < t) (x y : E d) :
    Integrable (fun z : E d =>
      Real.exp (-(2 * t) * ‖x - z‖ ^ 2) * Real.exp (-(2 * t) * ‖z - y‖ ^ 2)) := by
  rw [gauss_factor_eq]
  exact ((integrable_gauss (b := 4 * t) (by positivity)).comp_sub_right _).const_mul _

/-- **Gaussian factorisation**: `∫ e^{-2t|x-z|²} e^{-2t|z-y|²} dz = C_{4t} e^{-t|x-y|²}`. -/
lemma integral_gauss_factor (t : ℝ) (x y : E d) :
    ∫ z : E d, Real.exp (-(2 * t) * ‖x - z‖ ^ 2) * Real.exp (-(2 * t) * ‖z - y‖ ^ 2) =
      (∫ w : E d, Real.exp (-(4 * t) * ‖w‖ ^ 2)) * Real.exp (-t * ‖x - y‖ ^ 2) := by
  rw [gauss_factor_eq, integral_const_mul,
    integral_sub_right_eq_self (fun w : E d => Real.exp (-(4 * t) * ‖w‖ ^ 2)), mul_comm]

/-- **Positive semidefiniteness of the Gaussian kernel** on `L¹(ℝ^d)`, product-measure form. -/
theorem gauss_kernel_psd {t : ℝ} (ht : 0 < t) {h : (E d) → ℝ} (hh : Integrable h) :
    0 ≤ ∫ p : (E d) × (E d), h p.1 * h p.2 * Real.exp (-t * ‖p.1 - p.2‖ ^ 2)
      ∂(volume.prod volume) := by
  set C : ℝ := ∫ w : E d, Real.exp (-(4 * t) * ‖w‖ ^ 2) with hC
  have hCpos : 0 < C := integral_gauss_pos (by positivity)
  set g : (E d) → (E d) → ℝ := fun x z => Real.exp (-(2 * t) * ‖x - z‖ ^ 2) with hg
  -- the triple integrand
  set F : (E d) × (E d) → (E d) → ℝ :=
    fun p z => h p.1 * h p.2 * (g p.1 z * g z p.2) with hF
  have hgc : Continuous (fun q : ((E d) × (E d)) × (E d) => g q.1.1 q.2 * g q.2 q.1.2) := by
    simp only [hg]; fun_prop
  have hFm : AEStronglyMeasurable (Function.uncurry F)
      ((volume.prod volume).prod volume) := by
    have h1 : AEStronglyMeasurable (fun q : ((E d) × (E d)) × (E d) => h q.1.1)
        ((volume.prod volume).prod volume) :=
      (hh.aestronglyMeasurable.comp_fst (ν := volume)).comp_fst
    have h2 : AEStronglyMeasurable (fun q : ((E d) × (E d)) × (E d) => h q.1.2)
        ((volume.prod volume).prod volume) :=
      (hh.aestronglyMeasurable.comp_snd (μ := volume)).comp_fst
    exact (h1.mul h2).mul hgc.aestronglyMeasurable
  have hinner : ∀ p : (E d) × (E d),
      ∫ z, F p z = C * (h p.1 * h p.2 * Real.exp (-t * ‖p.1 - p.2‖ ^ 2)) := by
    intro p
    simp only [hF, hg]
    rw [integral_const_mul, integral_gauss_factor]
    ring
  have hFi : Integrable (Function.uncurry F) ((volume.prod volume).prod volume) := by
    rw [integrable_prod_iff hFm]
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · show Integrable (fun z => h p.1 * h p.2 * (g p.1 z * g z p.2))
      exact (integrable_gauss_factor ht p.1 p.2).const_mul _
    · have heq : (fun p : (E d) × (E d) => ∫ z, ‖Function.uncurry F (p, z)‖) =
          fun p => C * Real.exp (-t * ‖p.1 - p.2‖ ^ 2) * (|h p.1| * |h p.2|) := by
        funext p
        have : (fun z => ‖Function.uncurry F (p, z)‖) =
            fun z => |h p.1| * |h p.2| * (g p.1 z * g z p.2) := by
          funext z
          simp only [Function.uncurry_apply_pair, hF, Real.norm_eq_abs, abs_mul]
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        rw [this]
        simp only [hg]
        rw [integral_const_mul, integral_gauss_factor]
        ring
      rw [heq]
      have hprod : Integrable (fun p : (E d) × (E d) => |h p.1| * |h p.2|)
          (volume.prod volume) := hh.abs.mul_prod hh.abs
      refine hprod.bdd_mul (c := C) ?_ (Filter.Eventually.of_forall fun p => ?_)
      · exact (Continuous.aestronglyMeasurable (by fun_prop))
      · rw [Real.norm_eq_abs, abs_of_pos (mul_pos hCpos (Real.exp_pos _))]
        calc C * Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ≤ C * 1 := by
              gcongr
              rw [Real.exp_le_one_iff]
              have := sq_nonneg ‖p.1 - p.2‖
              nlinarith
          _ = C := mul_one C
  -- Fubini
  have hswap := integral_integral_swap hFi
  have hlhs : ∫ p, h p.1 * h p.2 * Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(volume.prod volume) =
      C⁻¹ * ∫ p, ∫ z, F p z ∂volume ∂(volume.prod volume) := by
    simp_rw [hinner]
    rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul]
  rw [hlhs, hswap]
  refine mul_nonneg (inv_nonneg.2 hCpos.le) (integral_nonneg fun z => ?_)
  have hsplit : ∫ p, F p z ∂(volume.prod volume) =
      (∫ x, h x * g x z) * ∫ y, h y * g z y := by
    rw [← integral_prod_mul]
    congr 1; funext p
    simp only [hF]; ring
  rw [hsplit]
  have hsym : (fun y => h y * g z y) = fun y => h y * g y z := by
    funext y; simp only [hg]; rw [norm_sub_rev]
  rw [hsym]
  exact mul_self_nonneg _

end RieszPoincare.EuclidKernelPSD
