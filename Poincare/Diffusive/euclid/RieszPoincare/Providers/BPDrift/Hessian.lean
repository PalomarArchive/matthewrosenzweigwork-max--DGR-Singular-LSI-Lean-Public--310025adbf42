import RieszPoincare.Providers.BoundedProfile.Mollifier

set_option autoImplicit false

/-!
# Pointwise lower Hessian bound from alternative (1) (`HessLowerAlt`, source L207, L4101–L4103)

For `b ∈ C^∞`, the distributional bound `D²b ≥ −κI` (`HessLowerAlt κ b`, frozen encoding:
`−κ|ξ|² ∫φ ≤ ∫ b ∂_ξ²φ` for `0 ≤ φ ∈ C_c^∞`) holds pointwise:
* `integral_mul_secondDeriv_eq` — two integrations by parts, `∫ b ∂_ξ²ψ = ∫ (∂_ξ²b) ψ`;
* `hessLowerAlt_pointwise` — `∂_ξ²b(x) ≥ −κ|ξ|²` (a bump supported where the inequality would
  fail gives a strictly negative integral);
* `hess_neg_le` — the form used for `V = −b`: `D²V(x)(u,u) ≤ κ|u|²`.

New code (no copy); uses `secondDeriv` and its regularity lemmas from the integrated
`BoundedProfile/Mollifier.lean`.
-/

open MeasureTheory Metric
open scoped ContDiff

namespace RieszPoincare.Providers.BPDrift

open RieszPoincare.Providers.BoundedProfile

variable {d : ℕ}

/-- Two integrations by parts: `∫ b ∂_ξ²ψ = ∫ (∂_ξ²b) ψ` for `b ∈ C^∞`, `ψ ∈ C_c^∞`. -/
theorem integral_mul_secondDeriv_eq {b ψ : OneParticle d → ℝ} (hb : ContDiff ℝ ∞ b)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (ξ : OneParticle d) :
    ∫ x, b x * secondDeriv ψ ξ x = ∫ x, secondDeriv b ξ x * ψ x := by
  set g1 : OneParticle d → ℝ := fun y => fderiv ℝ ψ y ξ with hg1
  set bb : OneParticle d → ℝ := fun y => fderiv ℝ b y ξ with hbb
  have hg1d : ContDiff ℝ ∞ g1 := contDiff_fderiv_apply hψ ξ
  have hg1c : HasCompactSupport g1 := hψc.fderiv_apply (𝕜 := ℝ) ξ
  have hbbd : ContDiff ℝ ∞ bb := contDiff_fderiv_apply hb ξ
  have hD2 : HasCompactSupport (secondDeriv ψ ξ) := hasCompactSupport_secondDeriv hψc ξ
  have hbc : Continuous b := hb.continuous
  have hbbc : Continuous bb := hbbd.continuous
  have hsbc : Continuous (secondDeriv b ξ) := continuous_secondDeriv hb ξ
  have hsψc : Continuous (secondDeriv ψ ξ) := continuous_secondDeriv hψ ξ
  have i1 : Integrable (fun x => fderiv ℝ b x ξ * g1 x) :=
    (hbbc.mul hg1d.continuous).integrable_of_hasCompactSupport hg1c.mul_left
  have i2 : Integrable (fun x => b x * fderiv ℝ g1 x ξ) :=
    (hbc.mul hsψc).integrable_of_hasCompactSupport hD2.mul_left
  have i3 : Integrable (fun x => b x * g1 x) :=
    (hbc.mul hg1d.continuous).integrable_of_hasCompactSupport hg1c.mul_left
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := b)
    (g := g1) (v := ξ) i1 i2 i3 (fun x _ => (hb.differentiable (by simp)).differentiableAt)
    (fun x _ => (hg1d.differentiable (by simp)).differentiableAt)
  have j1 : Integrable (fun x => fderiv ℝ bb x ξ * ψ x) :=
    (hsbc.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have j3 : Integrable (fun x => bb x * ψ x) :=
    (hbbc.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := bb)
    (g := ψ) (v := ξ) j1 i1 j3 (fun x _ => (hbbd.differentiable (by simp)).differentiableAt)
    (fun x _ => (hψ.differentiable (by simp)).differentiableAt)
  calc ∫ x, b x * secondDeriv ψ ξ x = -∫ x, fderiv ℝ b x ξ * g1 x := h1
    _ = -∫ x, bb x * fderiv ℝ ψ x ξ := rfl
    _ = -(-∫ x, fderiv ℝ bb x ξ * ψ x) := by rw [h2]
    _ = ∫ x, secondDeriv b ξ x * ψ x := by rw [neg_neg]; rfl

/-- **Pointwise Hessian bound.** `HessLowerAlt κ b` and `b ∈ C^∞` give `∂_ξ²b(x) ≥ −κ|ξ|²`. -/
theorem hessLowerAlt_pointwise {κ : ℝ} {b : OneParticle d → ℝ} (hb : ContDiff ℝ ∞ b)
    (h : HessLowerAlt κ b) (ξ x : OneParticle d) : -κ * ‖ξ‖ ^ 2 ≤ secondDeriv b ξ x := by
  by_contra hlt
  rw [not_le] at hlt
  set m := -κ * ‖ξ‖ ^ 2 with hm
  have hsc : Continuous (secondDeriv b ξ) := continuous_secondDeriv hb ξ
  have hU : IsOpen {y | secondDeriv b ξ y < m} := isOpen_lt hsc continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hlt
  let φ : ContDiffBump x := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set ψ : OneParticle d → ℝ := fun y => φ y with hψdef
  have hψ : ContDiff ℝ ∞ ψ := φ.contDiff
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => φ.nonneg
  have hψx : ψ x = 1 := φ.one_of_mem_closedBall (mem_closedBall_self (by positivity))
  have hHL : m * ∫ y, ψ y ≤ ∫ y, b y * secondDeriv ψ ξ y := h ψ hψ hψc hψ0 ξ
  rw [integral_mul_secondDeriv_eq hb hψ hψc ξ] at hHL
  set g : OneParticle d → ℝ := fun y => (m - secondDeriv b ξ y) * ψ y with hgdef
  have hg0 : 0 ≤ g := fun y => by
    by_cases hy : ψ y = 0
    · simp [g, hy]
    · have hy' : y ∈ ball x ε := by
        have hs : y ∈ Function.support (φ : OneParticle d → ℝ) := hy
        rw [φ.support_eq] at hs
        exact ball_subset_ball (by show ε / 2 ≤ ε; linarith) hs
      have h3 : secondDeriv b ξ y < m := hball hy'
      exact mul_nonneg (by linarith) (hψ0 y)
  have hgc : Continuous g := (continuous_const.sub hsc).mul hψ.continuous
  have hgs : HasCompactSupport g := hψc.mul_left
  have hgx : g x ≠ 0 := by
    simp only [g, hψx, mul_one]; linarith
  have hpos : 0 < ∫ y, g y :=
    hgc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hgs hg0 hgx
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hbψi : Integrable fun y => secondDeriv b ξ y * ψ y :=
    (hsc.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have hint : ∫ y, g y = m * (∫ y, ψ y) - ∫ y, secondDeriv b ξ y * ψ y := by
    have e : g = fun y => m * ψ y - secondDeriv b ξ y * ψ y := by
      funext y; simp only [g]; ring
    rw [e, integral_sub (hψi.const_mul m) hbψi, integral_const_mul]
  rw [hint] at hpos
  exact (not_le.2 (sub_pos.1 hpos)) hHL

/-- `∂_u²` written with the iterated Fréchet derivative. -/
theorem fderiv_fderiv_apply_eq {V : OneParticle d → ℝ} (hV : ContDiff ℝ 2 V)
    (x u : OneParticle d) : fderiv ℝ (fderiv ℝ V) x u u = secondDeriv V u x := by
  have hD : Differentiable ℝ (fderiv ℝ V) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  unfold secondDeriv
  rw [fderiv_clm_apply (hD x) (differentiableAt_const u)]
  simp

/-- The form used for `V = −b`: `D²V(x)(u,u) ≤ κ|u|²`. -/
theorem hess_neg_le {κ : ℝ} {b : OneParticle d → ℝ} (hb : ContDiff ℝ ∞ b)
    (h : HessLowerAlt κ b) (x u : OneParticle d) :
    fderiv ℝ (fderiv ℝ fun y => -b y) x u u ≤ κ * ‖u‖ ^ 2 := by
  have e1 : (fderiv ℝ fun y => -b y) = fun y => -fderiv ℝ b y := by
    funext y; exact fderiv_neg
  have e2 : fderiv ℝ (fun y => -fderiv ℝ b y) x = -fderiv ℝ (fderiv ℝ b) x := fderiv_neg
  rw [e1, e2]
  show -(fderiv ℝ (fderiv ℝ b) x u u) ≤ _
  rw [fderiv_fderiv_apply_eq (hb.of_le (by norm_cast)) x u]
  have := hessLowerAlt_pointwise hb h u x
  linarith

end RieszPoincare.Providers.BPDrift
