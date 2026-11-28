import RieszPoincare.Providers.EuclidWellCor.Potential
import RieszPoincare.Providers.EuclidWellCor.Semiconvex
import RieszPoincare.Providers.Norm.Bridge
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
set_option autoImplicit false

/-!
# The prescribed well density `μ = Z_V⁻¹ e^{-V}`

Under the distributional upper Hessian bound `D²V ≤ Λ` (part of `eq:wellassumptions`):
* `e^{-V}` satisfies the midpoint inequality `e^{-V(x+z)} + e^{-V(x-z)} ≥ 2 e^{-V(x)} e^{-Λ‖z‖²/2}`
  (`cor:prescribed#midpoint-well` with `κ = Λ`, source L1864–L1865 and L1790–L1799);
* consequently `Z_V ≥ e^{-V(x)} ∫ e^{-Λ‖z‖²/2}`, i.e. `μ ≤ (∫ e^{-Λ‖z‖²/2})⁻¹` (proof-route
  deviation for `cor:prescribed#well-gaussian-bounds` / `eq:wellbounds#reference-density-bounds`:
  only the sup bound is used, obtained from the midpoint inequality, not the Gaussian decay);
* `μ(y+v) + μ(y-v) ≥ 2μ(y) - Λ ‖v‖² μ(y)` (source L1795–L1799).
Also: the reference-law scaling bridge and the zero-mass case of the modulated law.
-/

open MeasureTheory Metric Set
open scoped ContDiff

namespace RieszPoincare.Providers.EuclidWellCor

variable {d : ℕ}

/-- The Gaussian mass `∫ e^{-Λ‖z‖²/2}`. -/
noncomputable def gaussMass (d : ℕ) (Lam : ℝ) : ℝ :=
  ∫ z : OneParticle d, Real.exp (-(Lam / 2) * ‖z‖ ^ 2)

theorem gaussMass_pos {Lam : ℝ} (hLam : 0 < Lam) : 0 < gaussMass d Lam := by
  unfold gaussMass
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  positivity

theorem integrable_gauss {Lam : ℝ} (hLam : 0 < Lam) :
    Integrable fun z : OneParticle d => Real.exp (-(Lam / 2) * ‖z‖ ^ 2) :=
  Integrable.of_integral_ne_zero (gaussMass_pos (d := d) hLam).ne'

section Well
variable {V : OneParticle d → ℝ} {Lam : ℝ}

/-- Midpoint inequality for `e^{-V}` (`cor:prescribed#midpoint-well`, `κ = Λ`). -/
theorem exp_neg_midpoint (hV : Continuous V)
    (hHess : ∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∀ ξ : OneParticle d,
      ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x)
    (x z : OneParticle d) :
    2 * (Real.exp (-V x) * Real.exp (-(Lam / 2) * ‖z‖ ^ 2)) ≤
      Real.exp (-V (x + z)) + Real.exp (-V (x - z)) := by
  have h1 := Well.second_diff_le_of_hessian hV hHess x z
  have hc := convexOn_exp.2 (mem_univ (-V (x + z))) (mem_univ (-V (x - z)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [← Real.exp_add]
  have hle : -V x + -(Lam / 2) * ‖z‖ ^ 2 ≤ 1 / 2 * -V (x + z) + 1 / 2 * -V (x - z) := by
    linarith
  have := Real.exp_le_exp.2 hle
  linarith

/-- `Z_V ≥ e^{-V(x)} ∫ e^{-Λ‖z‖²/2}`. -/
theorem exp_neg_mul_gaussMass_le (hV : Continuous V)
    (hHess : ∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∀ ξ : OneParticle d,
      ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x)
    (hLam : 0 < Lam) (hint : Integrable fun x => Real.exp (-V x)) (x : OneParticle d) :
    Real.exp (-V x) * gaussMass d Lam ≤ ∫ y, Real.exp (-V y) := by
  have hA : Integrable fun z : OneParticle d => Real.exp (-V (x + z)) := hint.comp_add_left x
  have hB : Integrable fun z : OneParticle d => Real.exp (-V (x - z)) := hint.comp_sub_left x
  have hAB : Integrable fun z : OneParticle d =>
      Real.exp (-V (x + z)) + Real.exp (-V (x - z)) := hA.add hB
  have h := integral_mono ((integrable_gauss (d := d) hLam).const_mul (2 * Real.exp (-V x)))
    hAB (fun z => by
      have := exp_neg_midpoint hV hHess x z
      linarith)
  rw [integral_const_mul, integral_add hA hB,
    integral_add_left_eq_self (fun y => Real.exp (-V y)) x,
    integral_sub_left_eq_self (fun y => Real.exp (-V y)) (μ := volume) x] at h
  unfold gaussMass
  linarith

/-- Second differences of `μ = Z⁻¹ e^{-V}` (source L1795–L1799). -/
theorem density_second_diff (hV : Continuous V)
    (hHess : ∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∀ ξ : OneParticle d,
      ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x)
    {Z : ℝ} (hZ : 0 ≤ Z) (y v : OneParticle d) :
    2 * (Z⁻¹ * Real.exp (-V y)) - Lam * ‖v‖ ^ 2 * (Z⁻¹ * Real.exp (-V y)) ≤
      Z⁻¹ * Real.exp (-V (y + v)) + Z⁻¹ * Real.exp (-V (y - v)) := by
  have h1 := exp_neg_midpoint hV hHess y v
  have h2 := Real.add_one_le_exp (-(Lam / 2) * ‖v‖ ^ 2)
  have he : 0 ≤ Real.exp (-V y) := (Real.exp_pos _).le
  have h3 : 2 * Real.exp (-V y) - Lam * ‖v‖ ^ 2 * Real.exp (-V y) ≤
      Real.exp (-V (y + v)) + Real.exp (-V (y - v)) := by
    have := mul_le_mul_of_nonneg_left h2 he
    nlinarith
  have hZi : 0 ≤ Z⁻¹ := inv_nonneg.2 hZ
  have := mul_le_mul_of_nonneg_left h3 hZi
  linarith

end Well

/-- `ReferenceLaw` only depends on `b e^{-V}` up to a positive factor. -/
theorem referenceLaw_eq_of_mul {V b V' b' : OneParticle d → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, b x * Real.exp (-V x) = c * (b' x * Real.exp (-V' x))) :
    ReferenceLaw V b = ReferenceLaw V' b' := by
  unfold ReferenceLaw ReferencePartition
  simp_rw [h]
  rw [integral_const_mul]
  congr 1; funext x; congr 1
  set P := ∫ x, b' x * Real.exp (-V' x)
  calc (c * P)⁻¹ * (c * (b' x * Real.exp (-V' x)))
      = (c⁻¹ * c) * (P⁻¹ * (b' x * Real.exp (-V' x))) := by rw [mul_inv]; ring
    _ = P⁻¹ * (b' x * Real.exp (-V' x)) := by rw [inv_mul_cancel₀ hc.ne', one_mul]

/-- With zero density, the modulated law is the zero measure. -/
theorem euclidModulatedLaw_zero {N : ℕ} (hN : 1 ≤ N) (s bds β : ℝ) :
    RieszPoincareDraft.EuclidModulatedLaw (N := N) (fun _ : OneParticle d => (0 : ℝ)) s bds β
      = 0 := by
  unfold RieszPoincareDraft.EuclidModulatedLaw ConfigurationReference
  have h0 : (volume.withDensity fun _ : OneParticle d => ENNReal.ofReal 0) = 0 := by
    simp
  have hpi : (Measure.pi fun _ : Fin N => (0 : Measure (OneParticle d))) = 0 := by
    rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
    exact Finset.prod_eq_zero (i := ⟨0, hN⟩) (Finset.mem_univ _) (by simp)
  simp only [h0, hpi, Measure.map_zero, withDensity_zero_left]

end RieszPoincare.Providers.EuclidWellCor
