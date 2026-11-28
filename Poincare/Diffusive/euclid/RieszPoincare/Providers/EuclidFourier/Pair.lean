import RieszPoincare.Providers.EuclidFourier.Gauss
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Fourier pairing of a kernel against `μ ⊗ μ` (shared Fourier layer, part 2)

For a finite measure `μ` on `ℝ^d` and an integrable real multiplier `m`, the kernel
`K(z) = ∫ m(ℓ) cos⟨z,ℓ⟩ dℓ` satisfies (`pair_fourier`)

  `∬ K(x − y) dμ(x) dμ(y) = ∫ m(ℓ) |μ̂(ℓ)|² dℓ`,   `μ̂ = charFun μ`.

Consequence (`gauss_energy`): `∬ e^{-a|x−y|²} dμ dμ = (4πa)^{-d/2} ∫ e^{-|ℓ|²/(4a)} |μ̂(ℓ)|² dℓ`.
-/

open MeasureTheory Real Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.EuclidFourier

variable {d : ℕ}

/-- `cos` part of `μ̂`. -/
noncomputable def cosT (μ : Measure (OneParticle d)) (ℓ : OneParticle d) : ℝ :=
  ∫ x, Real.cos ⟪x, ℓ⟫ ∂μ

/-- `sin` part of `μ̂`. -/
noncomputable def sinT (μ : Measure (OneParticle d)) (ℓ : OneParticle d) : ℝ :=
  ∫ x, Real.sin ⟪x, ℓ⟫ ∂μ

lemma integrable_cos_inner (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (ℓ : OneParticle d) :
    Integrable (fun x : OneParticle d => Real.cos ⟪x, ℓ⟫) μ :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

lemma integrable_sin_inner (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (ℓ : OneParticle d) :
    Integrable (fun x : OneParticle d => Real.sin ⟪x, ℓ⟫) μ :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

/-- `|μ̂(ℓ)|² = (∫ cos⟨x,ℓ⟩ dμ)² + (∫ sin⟨x,ℓ⟩ dμ)²`. -/
lemma norm_charFun_sq (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (ℓ : OneParticle d) :
    ‖charFun μ ℓ‖ ^ 2 = cosT μ ℓ ^ 2 + sinT μ ℓ ^ 2 := by
  have hint : Integrable (fun x : OneParticle d => Complex.exp ((⟪x, ℓ⟫ : ℂ) * Complex.I)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => by
      rw [Complex.norm_exp_ofReal_mul_I])
  have hre : (charFun μ ℓ).re = cosT μ ℓ := by
    rw [charFun_apply, cosT, ← RCLike.re_to_complex, ← integral_re hint]
    congr 1; funext x
    rw [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re]
  have him : (charFun μ ℓ).im = sinT μ ℓ := by
    rw [charFun_apply, sinT, ← RCLike.im_to_complex, ← integral_im hint]
    congr 1; funext x
    rw [RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring

/-- `∬ cos⟨x − y, ℓ⟩ dμ dμ = |μ̂(ℓ)|²`. -/
lemma integral_cos_diff (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (ℓ : OneParticle d) :
    ∫ p, Real.cos ⟪p.1 - p.2, ℓ⟫ ∂(μ.prod μ) = ‖charFun μ ℓ‖ ^ 2 := by
  have e : ∀ p : OneParticle d × OneParticle d, Real.cos ⟪p.1 - p.2, ℓ⟫ =
      Real.cos ⟪p.1, ℓ⟫ * Real.cos ⟪p.2, ℓ⟫ + Real.sin ⟪p.1, ℓ⟫ * Real.sin ⟪p.2, ℓ⟫ := by
    intro p; rw [inner_sub_left, Real.cos_sub]
  simp_rw [e]
  rw [integral_add ((integrable_cos_inner μ ℓ).mul_prod (integrable_cos_inner μ ℓ))
      ((integrable_sin_inner μ ℓ).mul_prod (integrable_sin_inner μ ℓ)),
    integral_prod_mul (fun x : OneParticle d => Real.cos ⟪x, ℓ⟫) (fun x => Real.cos ⟪x, ℓ⟫),
    integral_prod_mul (fun x : OneParticle d => Real.sin ⟪x, ℓ⟫) (fun x => Real.sin ⟪x, ℓ⟫),
    norm_charFun_sq, cosT, sinT]
  ring

/-- **Fourier pairing.** For `m ∈ L¹`,
`∬ (∫ m(ℓ) cos⟨x−y,ℓ⟩ dℓ) dμ dμ = ∫ m(ℓ) |μ̂(ℓ)|² dℓ`. -/
theorem pair_fourier (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] {m : OneParticle d → ℝ}
    (hm : Integrable m) :
    ∫ p, (∫ ℓ, m ℓ * Real.cos ⟪p.1 - p.2, ℓ⟫) ∂(μ.prod μ) =
      ∫ ℓ, m ℓ * ‖charFun μ ℓ‖ ^ 2 := by
  have hF : Integrable (Function.uncurry fun (p : OneParticle d × OneParticle d)
      (ℓ : OneParticle d) => m ℓ * Real.cos ⟪p.1 - p.2, ℓ⟫) ((μ.prod μ).prod volume) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hm.norm).mono' ?_ ?_
    · exact hm.1.comp_snd.mul (by fun_prop : Continuous fun q : (OneParticle d × OneParticle d) ×
        OneParticle d => Real.cos ⟪q.1.1 - q.1.2, q.2⟫).aestronglyMeasurable
    · refine Eventually.of_forall fun q => ?_
      show ‖m q.2 * Real.cos ⟪q.1.1 - q.1.2, q.2⟫‖ ≤ 1 * ‖m q.2‖
      rw [norm_mul, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [integral_integral_swap hF]
  refine integral_congr_ae (Eventually.of_forall fun ℓ => ?_)
  simp only
  rw [integral_const_mul, integral_cos_diff]

/-- `e^{-a|z|²} = (4πa)^{-d/2} ∫ e^{-|ℓ|²/(4a)} cos⟨z,ℓ⟩ dℓ`. -/
lemma gauss_eq_integral {a : ℝ} (ha : 0 < a) (z : OneParticle d) :
    Real.exp (-a * ‖z‖ ^ 2) = ∫ ℓ : OneParticle d,
      (4 * π * a) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / (4 * a)) * ‖ℓ‖ ^ 2) * Real.cos ⟪z, ℓ⟫ := by
  have hb : 0 < 1 / (4 * a) := by positivity
  have h := integral_gauss_cos (d := d) hb z
  rw [show (∫ ℓ : OneParticle d, (4 * π * a) ^ (-((d : ℝ) / 2)) *
      Real.exp (-(1 / (4 * a)) * ‖ℓ‖ ^ 2) * Real.cos ⟪z, ℓ⟫) = (4 * π * a) ^ (-((d : ℝ) / 2)) *
      ∫ ℓ : OneParticle d, Real.exp (-(1 / (4 * a)) * ‖ℓ‖ ^ 2) * Real.cos ⟪z, ℓ⟫ by
    rw [← integral_const_mul]; congr 1; funext ℓ; ring, h]
  have e1 : π / (1 / (4 * a)) = 4 * π * a := by field_simp
  have e2 : -‖z‖ ^ 2 / (4 * (1 / (4 * a))) = -a * ‖z‖ ^ 2 := by field_simp
  rw [e1, e2, ← mul_assoc, ← Real.rpow_add (by positivity)]
  simp

/-- **Gaussian energy in Fourier form.** -/
theorem gauss_energy (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a) :
    ∫ p, Real.exp (-a * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod μ) =
      ∫ ℓ, (4 * π * a) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / (4 * a)) * ‖ℓ‖ ^ 2) *
        ‖charFun μ ℓ‖ ^ 2 := by
  have hm : Integrable (fun ℓ : OneParticle d =>
      (4 * π * a) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / (4 * a)) * ‖ℓ‖ ^ 2)) :=
    (integrable_gauss' (by positivity)).const_mul _
  rw [← pair_fourier μ hm]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  exact gauss_eq_integral ha (p.1 - p.2)

end RieszPoincare.EuclidFourier
