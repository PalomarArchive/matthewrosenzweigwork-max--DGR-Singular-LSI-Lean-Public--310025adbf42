module

public import RieszPoincare.Providers.SmoothCase.MPBgIbp.Main

@[expose] public section

set_option autoImplicit false

/-!
# The integrated `Φ` part of `BackgroundIBPStep` (source L1177–L1203, L1217–L1226)

`phi_point`: at a collision-free `X`,
`∑_Q h_Q² Φ_Q ≥ -f² C errMain` (pointwise `phi_lower`, weighted shell sum `σ = 0`,
`∑_Q w̃_Q = e^{-L̃}`, `L_X^k e^{-L̃} ≤ k`, `eps_bound`, `r ≤ r^δ`).
`phi_integral`: `∑_Q E_P[h_Q² Φ_Q] ≥ -C errMain`.
-/

open MeasureTheory Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d : ℕ}

/-- `Φ = D_{v₂}U + D_{v₃}U - ∑_i A h ∇h·∇(b₂+b₃)(x_i) + c_g β G`. -/
noncomputable def PhiF (d j : ℕ) (c : UnitAddTorus (Fin d)) (s a t : ℝ) (N : ℕ) (β : ℝ)
    (b b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (A cg c₁ : ℝ) (mexp : ℕ) (X : Configuration d N) : ℝ :=
  commonDeriv (bgField d j c A b₂) (Upot d s a N β b) X +
    commonDeriv (bgField d j c A b₃) (Upot d s a N β b) X -
    ∑ i, corrL d j c A b₂ b₃ (torusRep d (X i)) +
    cg * (β * closeGain d j c s t c₁ mexp X)

/-- The constant of the `Φ` part. -/
noncomputable def CPhi (d : ℕ) (s L C₁ CA Csh CSc c₁ : ℝ) : ℝ :=
  Csh * (CA * (6 * L ^ 2 + 2 * L * (π * ((d : ℝ) + 1) ^ 2)) +
    2 * (2 * C₁ * CA * L * CSc * c₁ ^ (-(s + 1))))

theorem phi_point {N j mexp : ℕ} {s a t L B β cg c₁ CA C₁ C₂ C₃ p Csh CSc : ℝ}
    (hd1 : 1 ≤ d) (hsd : s < (d : ℝ)) (hs : (d : ℝ) - 2 < s) (hs0 : 0 < s) (hst : s < t)
    (hps : p ≤ s + 1) (hpt : p ≤ t) (hL : 0 ≤ L) (hβ0 : 0 ≤ β) (hβB : β ≤ B) (hN : 1 ≤ N)
    {b b₂ b₃ : UnitAddTorus (Fin d) → ℝ} (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)))
    (hbL : ∀ p, ‖fderiv ℝ (fun z => b (torusProj d z)) p‖ ≤ 3 * L)
    (h₂L : ∀ p, ‖fderiv ℝ (fun z => b₂ (torusProj d z)) p‖ ≤ L)
    (h₃L : ∀ p, ‖fderiv ℝ (fun z => b₃ (torusProj d z)) p‖ ≤ L)
    {A : ℝ} (hA0 : 0 ≤ A) (hAle : A ≤ CA * (((2 : ℝ) ^ j)⁻¹) ^ 2) (hCA0 : 0 ≤ CA)
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂) (hC₃0 : 0 ≤ C₃)
    (hC₁ : ∀ z : EuclideanSpace ℝ (Fin d), z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => RieszKernel d s a 0 (torusProj d y)) z‖ ≤
        C₁ * ‖z‖ ^ (-(s + 1)))
    (hC₂ : ∀ w z : EuclideanSpace ℝ (Fin d), z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      -(C₂ * (1 + ‖z‖ ^ (-s))) ≤
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => RieszKernel d s a 0 (torusProj d y)) z
        (gradient (fun z => b₂ (torusProj d z)) (w + z) - gradient (fun z => b₂ (torusProj d z)) w))
    (hC₃ : ∀ w z : EuclideanSpace ℝ (Fin d), z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      -(C₃ * ‖z‖ ^ (-p)) ≤
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => RieszKernel d s a 0 (torusProj d y)) z
        (gradient (fun z => b₃ (torusProj d z)) (w + z) - gradient (fun z => b₃ (torusProj d z)) w))
    (hc₁ : 0 < c₁) (hεr : c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp ≤ ((2 : ℝ) ^ j)⁻¹)
    (hKr : ((2 : ℝ) ^ j)⁻¹ * (CA * (2 * C₂ + C₃ + 2 * Cchi d * C₁ * L)) ≤ cg)
    (hCsh0 : 0 ≤ Csh) (hsh : ∀ (c : UnitAddTorus (Fin d)) (X : Configuration d N),
      ∑ l, chiP d j c (X l) ≤ Csh * Lx d (((d : ℝ) + s) / 2) j X * mr N (((d : ℝ) + s) / 2) j)
    (hCSc0 : 0 ≤ CSc)
    (hshell : ∀ (X : Configuration d N) (i : Fin N),
      ∑ k, (if c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp < pairRho X i k then
        pairRho X i k ^ (-(s + 1)) else 0) ≤
        CSc * Lx d (((d : ℝ) + s) / 2) j X * N * (((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) + s) / 2) *
          (c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp) ^ (-(s + 1)))
    (f : Configuration d N → ℝ) {X : Configuration d N} (hX : X ∉ CollisionSet d N) :
    -(f X ^ 2 * (CPhi d s L C₁ CA Csh CSc c₁ * errMain d s B (2 + s - t) mexp N j)) ≤
      ∑ κ' ∈ cellBox d j, hQ d (((d : ℝ) + s) / 2) j κ' f X ^ 2 *
        PhiF d j (cellCenter d j κ') s a t N β b b₂ b₃ A cg c₁ mexp X := by
  have hB0 : 0 ≤ B := hβ0.trans hβB
  have hr0 : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
  have hr1 : ((2 : ℝ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hKn1 : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ mexp := one_le_pow₀ (by linarith)
  have hε0 : 0 < c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp := by positivity
  have hrδ : ((2 : ℝ) ^ j)⁻¹ ≤ (((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) - (d + s) / 2) / 2) := by
    calc ((2 : ℝ) ^ j)⁻¹ = (((2 : ℝ) ^ j)⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ((d : ℝ) + s) / 2 := ⟨_, rfl⟩
  rw [← hu] at hsh hshell ⊢
  obtain ⟨εp, hεp⟩ : ∃ εp : ℝ,
      εp = (c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp) ^ (-(s + 1)) := ⟨_, rfl⟩
  rw [← hεp] at hshell
  have hεp0 : 0 ≤ εp := by rw [hεp]; positivity
  obtain ⟨Kob, hKob⟩ : ∃ Kob : ℝ, Kob = CA * (6 * L ^ 2 + 2 * L * (π * ((d : ℝ) + 1) ^ 2)) :=
    ⟨_, rfl⟩
  have hKob0 : 0 ≤ Kob := by rw [hKob]; positivity
  obtain ⟨Q1, hQ1⟩ : ∃ Q1 : ℝ, Q1 = 2 * C₁ * CA * L * CSc := ⟨_, rfl⟩
  have hQ10 : 0 ≤ Q1 := by rw [hQ1]; positivity
  have hLx0 : 0 ≤ Lx d u j X := zero_le_one.trans (one_le_Lx u j X)
  have hru : 0 ≤ (((2 : ℝ) ^ j)⁻¹) ^ u := by positivity
  have hm0 : 0 ≤ mr N u j := mr_nonneg N u j
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = Kob * ((2 : ℝ) ^ j)⁻¹ +
      B * Q1 * Lx d u j X * ((((2 : ℝ) ^ j)⁻¹) ^ 2 * (((2 : ℝ) ^ j)⁻¹) ^ u * εp) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hNN : (N : ℝ)⁻¹ * N = 1 := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (N : ℝ) ≠ 0 := by linarith
    field_simp
  -- per cube
  have hΦ : ∀ κ' : Fin d → ℤ, -(W * (Csh * Lx d u j X * mr N u j)) ≤
      PhiF d j (cellCenter d j κ') s a t N β b b₂ b₃ A cg c₁ mexp X := by
    intro κ'
    have h := phi_lower (N := N) (cellCenter d j κ') hd1 hsd hs0 hst hps hpt hL hβ0 hb hbL h₂L h₃L
      hA0 hAle hC₁0 hC₂0 hC₃0 hC₁ hC₂ hC₃ hc₁ hεr hKr
      (CS := CSc * Lx d u j X * N * (((2 : ℝ) ^ j)⁻¹) ^ u * εp) (X := X) (by positivity)
      (fun i => hshell X i) hX
    have hS0 : 0 ≤ ∑ i, chiP d j (cellCenter d j κ') (X i) :=
      sum_nonneg fun i _ => sq_nonneg _
    have hS := hsh (cellCenter d j κ') X
    have hw := scalar_W (Kob := Kob) (r := ((2 : ℝ) ^ j)⁻¹) hNN hβ0 hβB hA0 hAle hS0 hC₁0 hL
      hCSc0 hLx0 hru hεp0
    have h2 := mul_le_mul_of_nonneg_left hS hW0
    rw [← hKob] at h
    rw [← hQ1, ← hW] at hw
    unfold PhiF
    linarith
  -- sum over cubes
  have hsum := weighted_sum_lower (u := u) (j := j) X f
    (fun κ' => PhiF d j (cellCenter d j κ') s a t N β b b₂ b₃ A cg c₁ mexp X) hΦ
  refine le_trans ?_ hsum
  have hLx1 := one_le_Lx u j X
  have hLxt := Lx_le_LxS u j X
  have he0 : 0 ≤ Real.exp (-LxS d u j X) := (Real.exp_pos _).le
  have he1 : Real.exp (-LxS d u j X) * Lx d u j X ≤ 1 :=
    (mul_le_mul_of_nonneg_left hLxt he0).trans (MidTestCost.mul_exp_neg_le_one (by linarith))
  have he2 : Real.exp (-LxS d u j X) * Lx d u j X ^ 2 ≤ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLxt 2) he0).trans
      (MidTestCost.sq_mul_exp_neg_le_two (by linarith))
  have hεt := eps_bound (u := u) hr0 hr1 hc₁ hKn1 hs0.le
  rw [← hεp] at hεt
  have hfin := final_M (Csh := Csh) (m := mr N u j) (Kob := Kob) (B := B) (Q1 := Q1)
    (Kxi := ((1 + (j : ℝ)) ^ mexp) ^ (-(2 + s - t))) he1 he2 he0 hrδ hεt
    hm0 hKob0 hr0.le hB0 hQ10 (by positivity) (by positivity) hCsh0 (by positivity)
    (by positivity) (by positivity)
  have heq : Csh * (Kob + 2 * (Q1 * c₁ ^ (-(s + 1)))) *
      (mr N u j * ((((2 : ℝ) ^ j)⁻¹) ^ (((d : ℝ) - (d + s) / 2) / 2) +
        ((1 + (j : ℝ)) ^ mexp) ^ (-(2 + s - t)) +
        B * (((1 + (j : ℝ)) ^ mexp) ^ (s + 2) * (((2 : ℝ) ^ j)⁻¹) ^ (u - s)))) =
      CPhi d s L C₁ CA Csh CSc c₁ * errMain d s B (2 + s - t) mexp N j := by
    rw [hKob, hQ1, hu]; unfold CPhi errMain; ring
  rw [heq, ← hW] at hfin
  have hf2 : 0 ≤ f X ^ 2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_left hfin hf2
  linarith

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp
