module

public import RieszPoincare.Providers.SmoothCase.Defs
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

set_option autoImplicit false

/-!
# `sec:reduction#centering-calculation` (source L303–L312)

Carrier-generic calculation: for a probability measure `μ`, a measurable event `G` with
`p = μ(G) > 0`, and `v` with `E v = 0`, `E v² = 1`, put `c = E[v | G] = (∫_G v)/p`.  Then
`p c = -∫_{G^c} v`, `p² c² ≤ (1 - p) a` with `a = ∫_{G^c} v² ≤ 1`, hence
`E[v² 1_G] ≤ ∫_G |v - c|² + (1 - p)/p` (`setIntegral_sq_le_centered`).
`tendsto_compl_sq_of_centered` is the sequence form: if `p_N → 1` and the centered integrals tend
to zero then `E[v_N² 1_{G_N^c}] → 1`.
-/

open MeasureTheory Filter Topology

namespace RieszPoincare.Providers.SmoothCase

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Cauchy–Schwarz on a set: `(∫_A v)² ≤ μ(A) ∫_A v²`. -/
theorem sq_setIntegral_le {μ : Measure Ω} [IsFiniteMeasure μ] {A : Set Ω} {v : Ω → ℝ}
    (hv : Integrable v μ) (hv2 : Integrable (fun x => v x ^ 2) μ) :
    (∫ x in A, v x ∂μ) ^ 2 ≤ μ.real A * ∫ x in A, v x ^ 2 ∂μ := by
  set S := ∫ x in A, v x ∂μ
  set T := ∫ x in A, v x ^ 2 ∂μ
  set m := μ.real A
  have key : ∀ t : ℝ, 0 ≤ m * (t * t) + (-2 * S) * t + T := by
    intro t
    have h0 : 0 ≤ ∫ x in A, (v x - t) ^ 2 ∂μ := setIntegral_nonneg_of_ae_restrict
      (ae_of_all _ fun x => sq_nonneg _)
    have e : ∫ x in A, (v x - t) ^ 2 ∂μ = T - 2 * t * S + t ^ 2 * m := by
      have h1 : (fun x => (v x - t) ^ 2) = fun x => (v x ^ 2 - 2 * t * v x) + t ^ 2 := by
        funext x; ring
      have hi : Integrable (fun x => v x ^ 2 - 2 * t * v x) (μ.restrict A) :=
        hv2.restrict.sub (hv.restrict.const_mul (2 * t))
      rw [h1, integral_add hi (integrable_const _),
        integral_sub hv2.restrict (hv.restrict.const_mul (2 * t)), integral_const_mul,
        setIntegral_const, smul_eq_mul]
      ring
    rw [e] at h0
    nlinarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

/-- **`sec:reduction#centering-calculation`**, one step: `E[v² 1_G] ≤ ∫_G |v - c|² + (1-p)/p`. -/
theorem setIntegral_sq_le_centered {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Set Ω}
    (hG : MeasurableSet G) {v : Ω → ℝ} (hv : Integrable v μ)
    (hv2 : Integrable (fun x => v x ^ 2) μ) (hv0 : ∫ x, v x ∂μ = 0)
    (hv1 : ∫ x, v x ^ 2 ∂μ = 1) (hp : 0 < μ.real G) :
    ∫ x in G, v x ^ 2 ∂μ ≤
      ∫ x in G, (v x - (∫ y in G, v y ∂μ) / μ.real G) ^ 2 ∂μ + (1 - μ.real G) / μ.real G := by
  set p := μ.real G
  set S := ∫ y in G, v y ∂μ
  set T := ∫ x in G, v x ^ 2 ∂μ
  set c := S / p
  -- expansion of the centered integral
  have e : ∫ x in G, (v x - c) ^ 2 ∂μ = T - S ^ 2 / p := by
    have h1 : (fun x => (v x - c) ^ 2) = fun x => (v x ^ 2 - 2 * c * v x) + c ^ 2 := by
      funext x; ring
    have hi : Integrable (fun x => v x ^ 2 - 2 * c * v x) (μ.restrict G) :=
      hv2.restrict.sub (hv.restrict.const_mul (2 * c))
    rw [h1, integral_add hi (integrable_const _),
      integral_sub hv2.restrict (hv.restrict.const_mul (2 * c)), integral_const_mul,
      setIntegral_const, smul_eq_mul]
    simp only [c]
    field_simp
    ring
  -- `S = -∫_{G^c} v` and Cauchy–Schwarz on `G^c`
  have hS : S = -∫ x in Gᶜ, v x ∂μ := by
    have := integral_add_compl hG hv
    rw [hv0] at this
    linarith
  have hcs := sq_setIntegral_le (A := Gᶜ) hv hv2
  have hcompl : μ.real Gᶜ = 1 - p := by
    rw [measureReal_compl hG]
    simp [p]
  have ha1 : ∫ x in Gᶜ, v x ^ 2 ∂μ ≤ 1 := by
    rw [← hv1]
    exact setIntegral_le_integral hv2 (ae_of_all _ fun x => sq_nonneg _)
  have hp1 : p ≤ 1 := by
    exact measureReal_le_one
  have hS2 : S ^ 2 ≤ 1 - p := by
    rw [hS, neg_sq, ← hcompl]
    calc _ ≤ μ.real Gᶜ * ∫ x in Gᶜ, v x ^ 2 ∂μ := hcs
      _ ≤ μ.real Gᶜ * 1 := by
          apply mul_le_mul_of_nonneg_left ha1
          rw [hcompl]; linarith
      _ = μ.real Gᶜ := mul_one _
  rw [e]
  have : S ^ 2 / p ≤ (1 - p) / p := div_le_div_of_nonneg_right hS2 hp.le
  linarith

end RieszPoincare.Providers.SmoothCase
