import RieszPoincare.Providers.Well.Semiconcave
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
set_option autoImplicit false

/-!
# Second-difference lower bounds: semiconvexity consequences

For a continuous `u` with `u(x+v) + u(x-v) - 2u(x) ≥ -C ‖v‖²`:
* `u + C/2 ‖·‖²` is convex, hence `u` is locally Lipschitz;
* at a differentiation point, `Du(x) v ≤ u(x+v) - u(x) + C/2 ‖v‖²`, so `0 ≤ u ≤ K` gives
  `Du(x) r ≤ (K + C/2) ‖r‖`;
* the distributional Hessian bound `∫ u ∂_ξ²φ ≥ -C ‖ξ‖² ∫ φ` (source L1807–L1814: test against
  `φ ≥ 0`, change variables in the translated terms, let the step go to `0`).
-/

open MeasureTheory Metric Set
open scoped ContDiff

namespace RieszPoincare.Providers.EuclidWellCor

variable {d : ℕ}

section
variable {u : OneParticle d → ℝ} {C : ℝ}

theorem convexOn_add_half_sq (hu : Continuous u)
    (h2 : ∀ x v, -(C * ‖v‖ ^ 2) ≤ u (x + v) + u (x - v) - 2 * u x) :
    ConvexOn ℝ univ (fun x => u x + C / 2 * ‖x‖ ^ 2) := by
  have hc := Well.concaveOn_univ_of_midpoint (W := fun x => -(u x + C / 2 * ‖x‖ ^ 2))
    (by fun_prop) (fun x v => by
      have h1 := h2 x v
      have h3 := norm_add_sq_real x v
      have h4 := norm_sub_sq_real x v
      rw [h3, h4]; linarith)
  exact neg_concaveOn_iff.1 hc

theorem locallyLipschitz_of_second_diff (hu : Continuous u)
    (h2 : ∀ x v, -(C * ‖v‖ ^ 2) ≤ u (x + v) + u (x - v) - 2 * u x) : LocallyLipschitz u := by
  have hφ := convexOn_add_half_sq hu h2
  have hφc : Continuous fun x => u x + C / 2 * ‖x‖ ^ 2 := by fun_prop
  have hl : LocallyLipschitz fun x => u x + C / 2 * ‖x‖ ^ 2 := by
    rw [← locallyLipschitzOn_univ]
    exact (hφ.locallyLipschitzOn_iff_continuousOn isOpen_univ).2 hφc.continuousOn
  have hq : LocallyLipschitz fun x : OneParticle d => C / 2 * ‖x‖ ^ 2 :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_const.mul (contDiff_norm_sq ℝ))
  simpa using hl.sub hq

theorem fderiv_le_of_second_diff (hu : Continuous u)
    (h2 : ∀ x v, -(C * ‖v‖ ^ 2) ≤ u (x + v) + u (x - v) - 2 * u x) {x : OneParticle d}
    (hx : DifferentiableAt ℝ u x) (v : OneParticle d) :
    fderiv ℝ u x v ≤ u (x + v) - u x + C / 2 * ‖v‖ ^ 2 := by
  set g : ℝ → ℝ := fun t => u (x + t • v) + C / 2 * ‖v‖ ^ 2 * (t * t) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hconv : ConvexOn ℝ univ g := by
    have hc := Well.concaveOn_univ_of_midpoint (W := fun t => -g t) (by fun_prop)
      (fun t τ => by
        have h1 := h2 (x + t • v) (τ • v)
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
        have e1 : x + (t + τ) • v = x + t • v + τ • v := by rw [add_smul, add_assoc]
        have e2 : x + (t - τ) • v = x + t • v - τ • v := by rw [sub_smul, add_sub_assoc]
        simp only [hg]
        rw [e1, e2]
        nlinarith)
    exact neg_concaveOn_iff.1 hc
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hud : HasDerivAt (fun t : ℝ => u (x + t • v)) (fderiv ℝ u x v) 0 := by
    have hx0 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • v) := by
      simpa using hx.hasFDerivAt
    exact hx0.comp_hasDerivAt (0 : ℝ) hline
  have hgd : HasDerivAt g (fderiv ℝ u x v) 0 := by
    exact (hud.add (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul
      (C / 2 * ‖v‖ ^ 2))).congr_deriv (by simp)
  have := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hgd
  simp [slope_def_field, hg] at this
  linarith

theorem fderiv_le_mul_norm_of_second_diff (hu : Continuous u)
    (h2 : ∀ x v, -(C * ‖v‖ ^ 2) ≤ u (x + v) + u (x - v) - 2 * u x) {K : ℝ}
    (h0 : ∀ x, 0 ≤ u x) (hK : ∀ x, u x ≤ K) {x : OneParticle d}
    (hx : DifferentiableAt ℝ u x) (r : OneParticle d) :
    fderiv ℝ u x r ≤ (K + C / 2) * ‖r‖ := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hn : 0 < ‖r‖ := norm_pos_iff.2 hr
  have key := fderiv_le_of_second_diff hu h2 hx (‖r‖⁻¹ • r)
  rw [map_smul, smul_eq_mul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'] at key
  have h1 := hK (x + ‖r‖⁻¹ • r)
  have h3 := h0 x
  have h4 : ‖r‖⁻¹ * fderiv ℝ u x r ≤ K + C / 2 := by
    have : (1 : ℝ) ^ 2 = 1 := one_pow 2
    rw [this, mul_one] at key
    linarith
  calc fderiv ℝ u x r = ‖r‖ * (‖r‖⁻¹ * fderiv ℝ u x r) := by field_simp
    _ ≤ ‖r‖ * (K + C / 2) := mul_le_mul_of_nonneg_left h4 hn.le
    _ = (K + C / 2) * ‖r‖ := by ring

end

/-- One-dimensional step: second differences `≥ -A t²` force `Ψ''(0) ≥ -A`. -/
theorem second_deriv_ge_of_second_diff {Ψ Ψ1 Ψ2 : ℝ → ℝ} {A : ℝ}
    (h1 : ∀ t, HasDerivAt Ψ (Ψ1 t) t) (h2 : ∀ t, HasDerivAt Ψ1 (Ψ2 t) t)
    (hc : ContinuousAt Ψ2 0) (hdiff : ∀ t, -(A * t ^ 2) ≤ Ψ t + Ψ (-t) - 2 * Ψ 0) :
    -A ≤ Ψ2 0 := by
  by_contra hlt
  push Not at hlt
  set ε := -A - Ψ2 0 with hε
  have hεpos : 0 < ε := by linarith
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ t, |t| < δ → Ψ2 t < -A - ε / 2 := by
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, h⟩ := hc (ε / 2) (by linarith)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have h' := h (x := t) (by simpa [Real.dist_eq] using ht)
    rw [Real.dist_eq] at h'
    have := (abs_lt.1 h').2
    linarith
  set k : ℝ → ℝ := fun τ => Ψ1 τ - Ψ1 (-τ) + 2 * A * τ with hkdef
  have hk : ∀ τ, HasDerivAt k (Ψ2 τ + Ψ2 (-τ) + 2 * A) τ := by
    intro τ
    have hneg : HasDerivAt (fun τ => Ψ1 (-τ)) (Ψ2 (-τ) * (-1)) τ :=
      (h2 (-τ)).comp τ (hasDerivAt_neg τ)
    exact ((h2 τ).sub hneg |>.add ((hasDerivAt_id τ).const_mul (2 * A))).congr_deriv
      (by ring)
  have hkneg : ∀ σ, 0 < σ → σ < δ → k σ < 0 := by
    intro σ hσ hσδ
    obtain ⟨ρ, hρ, hρeq⟩ := exists_hasDerivAt_eq_slope k _ hσ
      (fun x _ => (hk x).continuousAt.continuousWithinAt) (fun ρ _ => hk ρ)
    have hρ1 : |ρ| < δ := by rw [abs_lt]; constructor <;> linarith [hρ.1, hρ.2]
    have hρ2 : |-ρ| < δ := by rwa [abs_neg]
    have hk0 : k 0 = 0 := by simp [hkdef]
    have e1 := hball ρ hρ1
    have e2 := hball (-ρ) hρ2
    rw [hk0, sub_zero, sub_zero] at hρeq
    have hneg : k σ / σ < 0 := by rw [← hρeq]; linarith
    exact (div_neg_iff.1 hneg).elim (fun h => absurd h.2 (not_lt.2 hσ.le)) (fun h => h.1)
  set t := δ / 2 with htdef
  have ht : 0 < t := by positivity
  set g : ℝ → ℝ := fun τ => Ψ τ + Ψ (-τ) - 2 * Ψ 0 + A * τ ^ 2 with hgdef
  have hg : ∀ τ, HasDerivAt g (k τ) τ := by
    intro τ
    have hneg : HasDerivAt (fun τ => Ψ (-τ)) (Ψ1 (-τ) * (-1)) τ :=
      (h1 (-τ)).comp τ (hasDerivAt_neg τ)
    exact (((h1 τ).add hneg).sub_const (2 * Ψ 0) |>.add
      ((hasDerivAt_pow 2 τ).const_mul A)).congr_deriv (by simp only [hkdef]; push_cast; ring)
  obtain ⟨σ, hσ, hσeq⟩ := exists_hasDerivAt_eq_slope g k ht
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun σ _ => hg σ)
  have hg0 : g 0 = 0 := by simp [hgdef]; ring
  have hgt : 0 ≤ g t := by have := hdiff t; simp only [hgdef]; linarith
  rw [hg0, sub_zero, sub_zero] at hσeq
  have : 0 ≤ k σ := by rw [hσeq]; positivity
  have := hkneg σ hσ.1 (by linarith [hσ.2])
  linarith

section
variable {u : OneParticle d → ℝ} {C : ℝ}

/-- Distributional Hessian lower bound from second differences (`#convolution-hessian`,
test-function step). -/
theorem hessian_ge_of_second_diff (hu : Continuous u)
    (h2 : ∀ x v, -(C * ‖v‖ ^ 2) ≤ u (x + v) + u (x - v) - 2 * u x)
    (φ : OneParticle d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (ξ : OneParticle d) :
    -(C * ‖ξ‖ ^ 2 * ∫ x, φ x) ≤ ∫ x, u x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ := by
  set χ₁ : OneParticle d → ℝ := fun z => fderiv ℝ φ z ξ with hχ₁
  set χ₂ : OneParticle d → ℝ := fun z => fderiv ℝ χ₁ z ξ with hχ₂
  have hχ₁d : ContDiff ℝ ∞ χ₁ := Well.contDiff_infty_fderiv_apply hφ ξ
  have hχ₁s : HasCompactSupport χ₁ := Well.hasCompactSupport_fderiv_apply hφs ξ
  have hχ₂d : ContDiff ℝ ∞ χ₂ := Well.contDiff_infty_fderiv_apply hχ₁d ξ
  have hχ₂s : HasCompactSupport χ₂ := Well.hasCompactSupport_fderiv_apply hχ₁s ξ
  have hI : ∀ c : OneParticle d, Integrable fun y => u (y + c) * φ y := fun c =>
    ((hu.comp (continuous_id.add continuous_const)).mul hφ.continuous).integrable_of_hasCompactSupport
      hφs.mul_left
  have hshift : ∀ c : OneParticle d, ∫ y, u y * φ (y + c) = ∫ y, u (y + -c) * φ y := by
    intro c
    rw [← integral_add_right_eq_self (fun y => u y * φ (y + c)) (-c)]
    simp only [neg_add_cancel_right]
  have key := second_deriv_ge_of_second_diff (A := C * ‖ξ‖ ^ 2 * ∫ x, φ x)
    (Ψ := fun t => ∫ y, u y * φ (y + t • ξ))
    (Ψ1 := fun t => ∫ y, u y * χ₁ (y + t • ξ))
    (Ψ2 := fun t => ∫ y, u y * χ₂ (y + t • ξ))
    (fun t => Well.hasDerivAt_integral_translate hu (hφ.of_le (by simp)) hφs ξ t)
    (fun t => Well.hasDerivAt_integral_translate hu (hχ₁d.of_le (by simp)) hχ₁s ξ t)
    (Well.hasDerivAt_integral_translate hu (hχ₂d.of_le (by simp)) hχ₂s ξ 0).continuousAt
    (fun t => ?_)
  · simpa [hχ₂, hχ₁] using key
  rw [hshift, hshift]
  simp only [zero_smul, add_zero, neg_smul, neg_neg]
  have hI0 : Integrable fun y => u y * φ y := by simpa using hI 0
  have h12 : Integrable fun y => u (y + -(t • ξ)) * φ y + u (y + t • ξ) * φ y :=
    (hI _).add (hI _)
  have h2I : Integrable fun y => 2 * (u y * φ y) := hI0.const_mul 2
  have e : ∫ y, (u (y + t • ξ) + u (y - t • ξ) - 2 * u y) * φ y =
      (∫ y, u (y + -(t • ξ)) * φ y) + (∫ y, u (y + t • ξ) * φ y) - 2 * ∫ y, u y * φ y := by
    rw [← integral_const_mul, ← integral_add (hI _) (hI _), ← integral_sub h12 h2I]
    congr 1; funext y; rw [← sub_eq_add_neg]; ring
  have hmono : ∫ y, (-(C * ‖t • ξ‖ ^ 2)) * φ y ≤
      ∫ y, (u (y + t • ξ) + u (y - t • ξ) - 2 * u y) * φ y :=
    integral_mono ((hφ.continuous.integrable_of_hasCompactSupport hφs).const_mul _)
      ((h12.sub h2I).congr (Filter.Eventually.of_forall fun y => by
          simp only [Pi.sub_apply, sub_eq_add_neg]; ring))
      (fun y => mul_le_mul_of_nonneg_right (h2 y (t • ξ)) (hφ0 y))
  rw [integral_const_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hmono
  rw [e] at hmono
  have : -(C * ‖ξ‖ ^ 2 * ∫ x, φ x) * t ^ 2 = -(C * (t ^ 2 * ‖ξ‖ ^ 2)) * ∫ y, φ y := by ring
  linarith

end

end RieszPoincare.Providers.EuclidWellCor
