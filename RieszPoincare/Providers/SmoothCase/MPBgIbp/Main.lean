module

public import RieszPoincare.Providers.SmoothCase.MPBgIbp.TestSum

@[expose] public section

set_option autoImplicit false

/-!
# `BackgroundIBPStep` (`eq:full-background-ibp`, L1156–L1226)

`backgroundIBPStep : BackgroundIBPStep`.

Route (source L1156–L1226; the reserved close gain is the explicit term `c_g β G` of the

1. `cube_ibp` (`eq:full-background-ibp`, via the audited torus `eq:first`): per cube,
   `E[h_Q²(∑_i(a Δb_ℓ + ½∇a·∇b_ℓ)(x_i) + c_g β G)] = E[h_Q² Φ] - 2∑_ℓ E[h_Q D_{v_ℓ} h_Q]`.
2. `phi_lower` (`#close-background-source`, `#band-far-background-source`, one-body terms):
   at collision-free `X`, `Φ_Q ≥ -(C r + C B L_X r^{1+u-s} K^{s+1}) ∑_i χ_Q(x_i)`, after
   `r₀ ≤ c_g / K_c` (close sources absorbed by `c_g × gain`) and `K_j ≥ c₁` (so `c₁ r/K ≤ r`).
3. weighted shell sum (`σ = 0`), `∑_Q w̃_Q = e^{-L̃}`, `L_X^k e^{-L̃} ≤ k`:
   `∑_Q E[h_Q² Φ_Q] ≥ -C m_r(r^δ + B K^{s+2} r^{u-s}) ≥ -C errMain`.
4. `test_sum` (`#background-test-derivative-terms`): `|v_ℓ| ≤ A L χ`, `A ≤ C r²`:
   `∑_Q |E[h_Q D_{v_ℓ} h_Q]| ≤ C(r² √(m_r E) + r J³)`.
-/

open MeasureTheory Finset Real
open scoped ContDiff NNReal

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d : ℕ}

lemma eps_bound {r c₁ Kn s u : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hc₁ : 0 < c₁) (hKn : 1 ≤ Kn)
    (hs : 0 ≤ s) :
    r ^ 2 * r ^ u * (c₁ * r / Kn) ^ (-(s + 1)) ≤ c₁ ^ (-(s + 1)) * (Kn ^ (s + 2) * r ^ (u - s)) := by
  have hK0 : 0 < Kn := by linarith
  have e1 : (c₁ * r / Kn) ^ (-(s + 1)) = c₁ ^ (-(s + 1)) * r ^ (-(s + 1)) * Kn ^ (s + 1) := by
    rw [Real.div_rpow (by positivity) hK0.le, Real.mul_rpow hc₁.le hr0.le, Real.rpow_neg hK0.le]
    field_simp
  have e2 : r ^ 2 * r ^ u * r ^ (-(s + 1)) = r * r ^ (u - s) := by
    have h : r * r ^ (u - s) = r ^ ((1 : ℝ) + (u - s)) := by rw [Real.rpow_add hr0, Real.rpow_one]
    rw [h, ← Real.rpow_natCast, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
    congr 1; push_cast; ring
  have h3 : r * r ^ (u - s) ≤ r ^ (u - s) := mul_le_of_le_one_left (by positivity) hr1
  have h4 : Kn ^ (s + 1) ≤ Kn ^ (s + 2) := Real.rpow_le_rpow_of_exponent_le hKn (by linarith)
  rw [e1]
  calc r ^ 2 * r ^ u * (c₁ ^ (-(s + 1)) * r ^ (-(s + 1)) * Kn ^ (s + 1))
      = c₁ ^ (-(s + 1)) * ((r ^ 2 * r ^ u * r ^ (-(s + 1))) * Kn ^ (s + 1)) := by ring
    _ = c₁ ^ (-(s + 1)) * ((r * r ^ (u - s)) * Kn ^ (s + 1)) := by rw [e2]
    _ ≤ c₁ ^ (-(s + 1)) * (r ^ (u - s) * Kn ^ (s + 2)) := by gcongr
    _ = _ := by ring

lemma weighted_sum_lower {N j : ℕ} {u : ℝ} (X : Configuration d N) (f : Configuration d N → ℝ)
    (Φ : (Fin d → ℤ) → ℝ) {M : ℝ} (hΦ : ∀ κ, -M ≤ Φ κ) :
    -(f X ^ 2 * (Real.exp (-LxS d u j X) * M)) ≤
      ∑ κ ∈ cellBox d j, hQ d u j κ f X ^ 2 * Φ κ := by
  have hw : ∑ κ ∈ cellBox d j, wS d u j X κ = Real.exp (-LxS d u j X) := by
    unfold wS; rw [← Finset.mul_sum, sum_pQ, mul_one]
  calc -(f X ^ 2 * (Real.exp (-LxS d u j X) * M))
      = ∑ κ ∈ cellBox d j, f X ^ 2 * wS d u j X κ * -M := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hw]; ring
    _ ≤ ∑ κ ∈ cellBox d j, hQ d u j κ f X ^ 2 * Φ κ := by
        refine sum_le_sum fun κ _ => ?_
        rw [hQ_sq]
        exact mul_le_mul_of_nonneg_left (hΦ κ)
          (mul_nonneg (sq_nonneg _) (wS_pos u j X κ).le)

lemma scalar_W {Kob r S β Ninv Nn A CA C₁ L CSc Lx ru εp B : ℝ} (hNN : Ninv * Nn = 1)
    (hβ : 0 ≤ β) (hβB : β ≤ B) (hA0 : 0 ≤ A) (hAle : A ≤ CA * r ^ 2) (hS : 0 ≤ S)
    (hC₁ : 0 ≤ C₁) (hL : 0 ≤ L) (hCS : 0 ≤ CSc) (hLx : 0 ≤ Lx) (hru : 0 ≤ ru) (hεp : 0 ≤ εp) :
    Kob * r * S + β * Ninv * (2 * C₁ * A * L) * (CSc * Lx * Nn * ru * εp) * S ≤
      (Kob * r + B * (2 * C₁ * CA * L * CSc) * Lx * (r ^ 2 * ru * εp)) * S := by
  have e : β * Ninv * (2 * C₁ * A * L) * (CSc * Lx * Nn * ru * εp) =
      β * (2 * C₁ * A * L * CSc * Lx * ru * εp) * (Ninv * Nn) := by ring
  rw [e, hNN, mul_one]
  have h1 : 2 * C₁ * A * L * CSc * Lx * ru * εp ≤ 2 * C₁ * (CA * r ^ 2) * L * CSc * Lx * ru * εp := by
    gcongr
  have h2 : β * (2 * C₁ * A * L * CSc * Lx * ru * εp) ≤
      B * (2 * C₁ * (CA * r ^ 2) * L * CSc * Lx * ru * εp) :=
    mul_le_mul hβB h1 (by positivity) (hβ.trans hβB)
  have h3 := mul_le_mul_of_nonneg_right h2 hS
  have e2 : B * (2 * C₁ * (CA * r ^ 2) * L * CSc * Lx * ru * εp) =
      B * (2 * C₁ * CA * L * CSc) * Lx * (r ^ 2 * ru * εp) := by ring
  rw [e2] at h3
  nlinarith

lemma final_M {e Lx m Kob r rδ B Q1 εt c1p Kp Kxi Csh : ℝ} (he1 : e * Lx ≤ 1)
    (he2 : e * Lx ^ 2 ≤ 2) (he0 : 0 ≤ e) (hrδ : r ≤ rδ) (hεt : εt ≤ c1p * Kp)
    (hm : 0 ≤ m) (hKob : 0 ≤ Kob) (hr : 0 ≤ r) (hB : 0 ≤ B) (hQ1 : 0 ≤ Q1) (hεt0 : 0 ≤ εt)
    (hKxi : 0 ≤ Kxi) (hCsh : 0 ≤ Csh) (hc1p : 0 ≤ c1p) (hKp : 0 ≤ Kp) (hrδ0 : 0 ≤ rδ) :
    e * ((Kob * r + B * Q1 * Lx * εt) * (Csh * Lx * m)) ≤
      Csh * (Kob + 2 * (Q1 * c1p)) * (m * (rδ + Kxi + B * Kp)) := by
  have e1 : e * ((Kob * r + B * Q1 * Lx * εt) * (Csh * Lx * m)) =
      Csh * m * (Kob * r * (e * Lx) + B * Q1 * εt * (e * Lx ^ 2)) := by ring
  rw [e1]
  have a1 : Kob * r * (e * Lx) ≤ Kob * rδ := by
    calc Kob * r * (e * Lx) ≤ Kob * r * 1 := by gcongr
      _ ≤ Kob * rδ := by rw [mul_one]; gcongr
  have a2 : B * Q1 * εt * (e * Lx ^ 2) ≤ 2 * (Q1 * c1p) * (B * Kp) := by
    calc B * Q1 * εt * (e * Lx ^ 2) ≤ B * Q1 * (c1p * Kp) * 2 := by gcongr
      _ = 2 * (Q1 * c1p) * (B * Kp) := by ring
  have a3 : Kob * r * (e * Lx) + B * Q1 * εt * (e * Lx ^ 2) ≤
      (Kob + 2 * (Q1 * c1p)) * (rδ + Kxi + B * Kp) := by
    have : 0 ≤ Kob * (Kxi + B * Kp) := by positivity
    have : 0 ≤ 2 * (Q1 * c1p) * (rδ + Kxi) := by positivity
    nlinarith
  calc Csh * m * (Kob * r * (e * Lx) + B * Q1 * εt * (e * Lx ^ 2))
      ≤ Csh * m * ((Kob + 2 * (Q1 * c1p)) * (rδ + Kxi + B * Kp)) := by gcongr
    _ = _ := by ring

lemma test_scalar {A L Csh m E K1 J3 q r CA : ℝ} (hA0 : 0 ≤ A) (hAle : A ≤ CA * r ^ 2)
    (hrq : r * q = 1) (hr0 : 0 < r) (hL : 0 ≤ L) (hCsh : 0 ≤ Csh) (hm : 0 ≤ m) (hE : 0 ≤ E)
    (hK1 : 0 ≤ K1) (hJ : 0 ≤ J3) :
    A * L * √(Csh * m) * (√1 * √E) + A * L * (3 / 2 * K1) * J3 * q * 1 ≤
      CA * L * (√Csh + 3 / 2 * K1) * (r ^ 2 * √(m * E) + r * J3) := by
  have hq : q = r⁻¹ := by field_simp; linarith
  have hCA : 0 ≤ CA := by
    by_contra h; push Not at h
    have : CA * r ^ 2 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  rw [Real.sqrt_one, one_mul, mul_one, Real.sqrt_mul hCsh, Real.sqrt_mul hm]
  have hAq : A * q ≤ CA * r := by
    rw [hq]
    calc A * r⁻¹ ≤ CA * r ^ 2 * r⁻¹ := mul_le_mul_of_nonneg_right hAle (by positivity)
      _ = CA * r := by field_simp
  have t1 : A * L * (√Csh * √m) * √E ≤ CA * L * √Csh * (r ^ 2 * (√m * √E)) := by
    calc A * L * (√Csh * √m) * √E = A * (L * √Csh * (√m * √E)) := by ring
      _ ≤ (CA * r ^ 2) * (L * √Csh * (√m * √E)) := by gcongr
      _ = _ := by ring
  have t2 : A * L * (3 / 2 * K1) * J3 * q ≤ CA * L * (3 / 2 * K1) * (r * J3) := by
    calc A * L * (3 / 2 * K1) * J3 * q = (A * q) * (L * (3 / 2 * K1) * J3) := by ring
      _ ≤ (CA * r) * (L * (3 / 2 * K1) * J3) := by gcongr
      _ = _ := by ring
  have h0 : 0 ≤ CA * L * (3 / 2 * K1) * (r ^ 2 * (√m * √E)) := by positivity
  have h1 : 0 ≤ CA * L * √Csh * (r * J3) := by positivity
  nlinarith

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp
