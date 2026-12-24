module

public import RieszPoincare.Providers.SmoothCase.MPBgIbp.TestDeriv

@[expose] public section

set_option autoImplicit false

/-!
# Pointwise lower bound for the integrated-by-parts background source (source L1177–L1203)

At a collision-free `X`, for one cube (centre `c`), with `v_ℓ = A h² ∇b_ℓ` (`ℓ = 2, 3`),
`Φ = D_{v₂}U + D_{v₃}U - ∑_i A h ∇h·∇(b₂+b₃)(x_i) + c_g β G` (`G` = reserved close gain):
* one-body terms (`|∇b| ≤ 3L`, `|∇b_ℓ| ≤ L`, `|∇h| ≤ C_p 2^j h`, `A ≤ C_A r²`):
  `≥ -C_A(6L² + 2L C_p) r ∑_i χ_i`;
* close pairs (`ρ ≤ ε = c₁r/K ≤ r`): `pair₂ + pair₃ + c_g r^{t-s} χ_i ρ^{-t} ≥ 0`
  (`close_pair_lower`, `close_scalar`; `b₂`: upper Hessian bound, `b₃`: `p ≤ s+1`, `p ≤ t`);
* band and far pairs (`ρ > ε`): `|pair_ℓ| ≤ C₁ρ^{-s-1} A L (χ_i + χ_k)`, and the shell sum
  `∑_{k: ρ_{ik} > ε} ρ_{ik}^{-s-1} ≤ C_S L_X N r^u ε^{-s-1}` (`far_shell`).
-/

open MeasureTheory Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `∑_{i<k} (a_i + a_k) g_{ik} ≤ ∑_i a_i ∑_k g_{ik}` for symmetric nonnegative `g`. -/
lemma pair_sym_le (a : Fin N → ℝ) (g : Fin N → Fin N → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hg : ∀ i k, 0 ≤ g i k) (hsym : ∀ i k, g i k = g k i) :
    ∑ i, ∑ k, (if i < k then (a i + a k) * g i k else 0) ≤ ∑ i, a i * ∑ k, g i k := by
  have e1 : ∑ i, ∑ k, (if i < k then (a i + a k) * g i k else 0) =
      ∑ i, ∑ k, (if i < k then a i * g i k else 0) +
        ∑ i, ∑ k, (if i < k then a k * g i k else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have e2 : ∑ i, ∑ k, (if i < k then a k * g i k else 0) =
      ∑ i, ∑ k, (if k < i then a i * g i k else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [hsym]
  rw [e1, e2, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h0 : 0 ≤ a i * g i k := mul_nonneg (ha i) (hg i k)
  by_cases h1 : i < k
  · have h2 : ¬ k < i := fun h => lt_asymm h1 h
    simp [h1, h2]
  · by_cases h2 : k < i
    · simp [h1, h2]
    · simp [h1, h2, h0]

/-- The correction term `A h ∇h·∇(b₂+b₃)` on the lift. -/
noncomputable def corrL (d j : ℕ) (c : UnitAddTorus (Fin d)) (A : ℝ)
    (b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (y : E d) : ℝ :=
  A * profL d j c y *
    (fderiv ℝ (fun z => b₂ (torusProj d z)) y (gradient (profL d j c) y) +
      fderiv ℝ (fun z => b₃ (torusProj d z)) y (gradient (profL d j c) y))

lemma abs_corrL_le (j : ℕ) (c : UnitAddTorus (Fin d)) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    {b₂ b₃ : UnitAddTorus (Fin d) → ℝ}
    (h₂ : ∀ p, ‖fderiv ℝ (fun z => b₂ (torusProj d z)) p‖ ≤ L)
    (h₃ : ∀ p, ‖fderiv ℝ (fun z => b₃ (torusProj d z)) p‖ ≤ L) (y : E d) :
    |corrL d j c A b₂ b₃ y| ≤
      A * (2 * L * (π * ((d : ℝ) + 1) ^ 2) * (2 : ℝ) ^ j) * profL d j c y ^ 2 := by
  have hp := profL_pos j c y
  have hg : ‖gradient (profL d j c) y‖ ≤ π * ((d : ℝ) + 1) ^ 2 * (2 : ℝ) ^ j * profL d j c y := by
    rw [norm_gradient_eq]; exact norm_fderiv_profL_le j c y
  have hb : ∀ {bl : UnitAddTorus (Fin d) → ℝ},
      (∀ p, ‖fderiv ℝ (fun z => bl (torusProj d z)) p‖ ≤ L) →
      |fderiv ℝ (fun z => bl (torusProj d z)) y (gradient (profL d j c) y)| ≤
        L * (π * ((d : ℝ) + 1) ^ 2 * (2 : ℝ) ^ j * profL d j c y) := fun hbl => by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ _ y).le_opNorm _).trans (mul_le_mul (hbl y) hg (norm_nonneg _) hL)
  unfold corrL
  rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_pos hp]
  have := (abs_add_le _ _).trans (add_le_add (hb h₂) (hb h₃))
  calc A * profL d j c y * |fderiv ℝ (fun z => b₂ (torusProj d z)) y (gradient (profL d j c) y) +
        fderiv ℝ (fun z => b₃ (torusProj d z)) y (gradient (profL d j c) y)|
      ≤ A * profL d j c y * (L * (π * ((d : ℝ) + 1) ^ 2 * (2 : ℝ) ^ j * profL d j c y) +
          L * (π * ((d : ℝ) + 1) ^ 2 * (2 : ℝ) ^ j * profL d j c y)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- **Pointwise lower bound** for one cube at a collision-free configuration. -/
theorem phi_lower {s a t L β cg c₁ CA C₁ C₂ C₃ p CS : ℝ} {mexp j : ℕ}
    (c : UnitAddTorus (Fin d)) (hd : 1 ≤ d) (hsd : s < (d : ℝ)) (hs0 : 0 < s) (hst : s < t)
    (hps : p ≤ s + 1) (hpt : p ≤ t) (hL : 0 ≤ L) (hβ : 0 ≤ β)
    {b b₂ b₃ : UnitAddTorus (Fin d) → ℝ} (hb : ContDiff ℝ ∞ (fun z => b (torusProj d z)))
    (hbL : ∀ p, ‖fderiv ℝ (fun z => b (torusProj d z)) p‖ ≤ 3 * L)
    (h₂L : ∀ p, ‖fderiv ℝ (fun z => b₂ (torusProj d z)) p‖ ≤ L)
    (h₃L : ∀ p, ‖fderiv ℝ (fun z => b₃ (torusProj d z)) p‖ ≤ L)
    {A : ℝ} (hA : 0 ≤ A) (hAle : A ≤ CA * (((2 : ℝ) ^ j)⁻¹) ^ 2)
    (hC₁0 : 0 ≤ C₁) (hC₂0 : 0 ≤ C₂) (hC₃0 : 0 ≤ C₃)
    (hC₁ : ∀ z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      ‖fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) z‖ ≤ C₁ * ‖z‖ ^ (-(s + 1)))
    (hC₂ : ∀ w z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) → -(C₂ * (1 + ‖z‖ ^ (-s))) ≤
      fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) z
        (gradient (fun z => b₂ (torusProj d z)) (w + z) - gradient (fun z => b₂ (torusProj d z)) w))
    (hC₃ : ∀ w z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) → -(C₃ * ‖z‖ ^ (-p)) ≤
      fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) z
        (gradient (fun z => b₃ (torusProj d z)) (w + z) - gradient (fun z => b₃ (torusProj d z)) w))
    (hc₁ : 0 < c₁) (hεr : c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp ≤ ((2 : ℝ) ^ j)⁻¹)
    (hK : ((2 : ℝ) ^ j)⁻¹ * (CA * (2 * C₂ + C₃ + 2 * Cchi d * C₁ * L)) ≤ cg)
    {X : Configuration d N} (hCS : 0 ≤ CS) (hshell : ∀ i : Fin N,
      ∑ k, (if c₁ * ((2 : ℝ) ^ j)⁻¹ / (1 + (j : ℝ)) ^ mexp < pairRho X i k then
        pairRho X i k ^ (-(s + 1)) else 0) ≤ CS)
    (hX : X ∉ CollisionSet d N) :
    -(CA * (6 * L ^ 2 + 2 * L * (π * ((d : ℝ) + 1) ^ 2)) * ((2 : ℝ) ^ j)⁻¹ *
          ∑ i, chiP d j c (X i) +
        β * (N : ℝ)⁻¹ * (2 * C₁ * A * L) * CS * ∑ i, chiP d j c (X i)) ≤
      commonDeriv (bgField d j c A b₂) (Upot d s a N β b) X +
        commonDeriv (bgField d j c A b₃) (Upot d s a N β b) X -
        ∑ i, corrL d j c A b₂ b₃ (torusRep d (X i)) +
        cg * (β * closeGain d j c s t c₁ mexp X) := by
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hrq : r * (2 : ℝ) ^ j = 1 := by rw [hr]; field_simp
  set ε : ℝ := c₁ * r / (1 + (j : ℝ)) ^ mexp with hε
  have hε0 : 0 < ε := by positivity
  set G : (E d) → ℝ := fun y => RieszKernel d s a 0 (torusProj d y)
  set χ : Fin N → ℝ := fun i => chiP d j c (X i)
  have hχ0 : ∀ i, 0 ≤ χ i := fun i => sq_nonneg _
  have hCA : 0 ≤ CA := by
    by_contra h; push Not at h
    have : CA * r ^ 2 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  -- expand `D_v U`
  have hU : Upot d s a N β b = fun X : Configuration d N =>
      -∑ i, Real.log ((fun x => Real.exp (b x)) (X i)) + β * PairEnergy (RieszKernel d s a 0) X :=
    (upot_eq d s a N β b).symm
  have hpot := fun bl : UnitAddTorus (Fin d) → ℝ =>
    commonDeriv_potential (N := N) (s := s) (a := a) (β := β) hsd (fun x => Real.exp (b x)) b
    (fun x => Real.log_exp (b x)) hb (bgField d j c A bl) hX
  rw [hU, hpot b₂, hpot b₃]
  -- names
  set p₂ : Fin N → Fin N → ℝ := fun i k => if i < k then
    fderiv ℝ G (torusRep d (X i) - torusRep d (X k))
      (bgField d j c A b₂ (X i) - bgField d j c A b₂ (X k)) else 0
  set p₃ : Fin N → Fin N → ℝ := fun i k => if i < k then
    fderiv ℝ G (torusRep d (X i) - torusRep d (X k))
      (bgField d j c A b₃ (X i) - bgField d j c A b₃ (X k)) else 0
  set gn : Fin N → Fin N → ℝ := fun i k => if i < k then
    (if pairRho X i k ≤ ε then r ^ (t - s) * chiP d j c (X i) * pairRho X i k ^ (-t) else 0)
    else 0
  set gf : Fin N → Fin N → ℝ := fun i k =>
    if ε < pairRho X i k then pairRho X i k ^ (-(s + 1)) else 0
  have hgf0 : ∀ i k, 0 ≤ gf i k := fun i k => by
    simp only [gf]; split_ifs
    · exact Real.rpow_nonneg (pairRho_nonneg X i k) _
    · exact le_rfl
  have hgfs : ∀ i k, gf i k = gf k i := fun i k => by simp only [gf, pairRho_comm X i k]
  have hgain : closeGain d j c s t c₁ mexp X = (N : ℝ)⁻¹ * ∑ i, ∑ k, gn i k := rfl
  rw [hgain]
  -- per-pair bound
  have key : ∀ i k, -(if i < k then (2 * C₁ * A * L) * ((χ i + χ k) * gf i k) else 0) ≤
      p₂ i k + p₃ i k + cg * gn i k := by
    intro i k
    simp only [p₂, p₃, gn, gf]
    by_cases hik : i < k
    · simp only [hik, if_true]
      have hne : X i ≠ X k := fun h => hX ⟨i, k, hik, h⟩
      have hρ : 0 < pairRho X i k := pairRho_pos hne
      by_cases hcl : pairRho X i k ≤ ε
      · have hnf : ¬ ε < pairRho X i k := not_lt.2 hcl
        simp only [hcl, hnf, if_true, if_false, mul_zero, neg_zero]
        have hρr : pairRho X i k ≤ r := hcl.trans hεr
        have l2 := close_pair_lower (s := s) (a := a) j c hA h₂L hC₁ (T := C₂ * (1 + pairRho X i k ^ (-s)))
          hne (hC₂ _ _ (shortLift_ne_zero (sub_ne_zero.mpr hne)) (abs_shortLift_le _)) hρr
        have l3 := close_pair_lower (s := s) (a := a) j c hA h₃L hC₁ (T := C₃ * pairRho X i k ^ (-p))
          hne (hC₃ _ _ (shortLift_ne_zero (sub_ne_zero.mpr hne)) (abs_shortLift_le _)) hρr
        exact close_scalar hA hAle (sq_nonneg _) hρ hρr hr1 hrq hs0 hst hps hpt hC₁0 hC₂0 hC₃0
          (Cchi_nonneg d) hL hK l2 l3
      · have hf : ε < pairRho X i k := lt_of_not_ge hcl
        simp only [hcl, hf, if_true, if_false, mul_zero, add_zero]
        have f2 := far_pair_abs (s := s) (a := a) j c hA h₂L hC₁ hne
        have f3 := far_pair_abs (s := s) (a := a) j c hA h₃L hC₁ hne
        have g2 := neg_abs_le (fderiv ℝ G (torusRep d (X i) - torusRep d (X k))
          (bgField d j c A b₂ (X i) - bgField d j c A b₂ (X k)))
        have g3 := neg_abs_le (fderiv ℝ G (torusRep d (X i) - torusRep d (X k))
          (bgField d j c A b₃ (X i) - bgField d j c A b₃ (X k)))
        have e : (2 * C₁ * A * L) * ((χ i + χ k) * pairRho X i k ^ (-(s + 1))) =
            C₁ * ‖shortLift d (X i - X k)‖ ^ (-(s + 1)) *
                (A * L * (chiP d j c (X i) + chiP d j c (X k))) +
              C₁ * ‖shortLift d (X i - X k)‖ ^ (-(s + 1)) *
                (A * L * (chiP d j c (X i) + chiP d j c (X k))) := by
          simp only [χ, pairRho]; ring
        rw [e]
        linarith
    · simp [hik]
  -- sum the pair bounds
  have hsum : -((2 * C₁ * A * L) * ∑ i, ∑ k, (if i < k then (χ i + χ k) * gf i k else 0)) ≤
      ∑ i, ∑ k, p₂ i k + ∑ i, ∑ k, p₃ i k + cg * ∑ i, ∑ k, gn i k := by
    have h := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun k (_ : k ∈ univ) => key i k
    simp only [sum_neg_distrib, sum_add_distrib, ← mul_sum] at h
    have e : ∑ i, ∑ k, (if i < k then (2 * C₁ * A * L) * ((χ i + χ k) * gf i k) else 0) =
        (2 * C₁ * A * L) * ∑ i, ∑ k, (if i < k then (χ i + χ k) * gf i k else 0) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    linarith
  have hsym := pair_sym_le χ gf hχ0 hgf0 hgfs
  have hfar : ∑ i, χ i * ∑ k, gf i k ≤ CS * ∑ i, χ i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [mul_comm CS]; exact mul_le_mul_of_nonneg_left (hshell i) (hχ0 i)
  have hM : 0 ≤ 2 * C₁ * A * L := by positivity
  have hpairs : -((2 * C₁ * A * L) * (CS * ∑ i, χ i)) ≤
      ∑ i, ∑ k, p₂ i k + ∑ i, ∑ k, p₃ i k + cg * ∑ i, ∑ k, gn i k := by
    have := mul_le_mul_of_nonneg_left (hsym.trans hfar) hM
    linarith
  -- the one-body terms
  have hob : ∀ i, -(CA * (6 * L ^ 2 + 2 * L * (π * ((d : ℝ) + 1) ^ 2)) * r * χ i) ≤
      -fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i)) (bgField d j c A b₂ (X i)) +
      -fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i)) (bgField d j c A b₃ (X i)) -
      corrL d j c A b₂ b₃ (torusRep d (X i)) := by
    intro i
    have hv : ∀ {bl : UnitAddTorus (Fin d) → ℝ},
        (∀ p, ‖fderiv ℝ (fun z => bl (torusProj d z)) p‖ ≤ L) →
        |fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i)) (bgField d j c A bl (X i))| ≤
          3 * L * (A * L * χ i) := fun hbl => by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ _ _).le_opNorm _).trans (mul_le_mul (hbL _)
        (norm_bgField_le j c hA hbl (X i)) (norm_nonneg _) (by linarith))
    have hc : |corrL d j c A b₂ b₃ (torusRep d (X i))| ≤
        A * (2 * L * (π * ((d : ℝ) + 1) ^ 2) * (2 : ℝ) ^ j) * χ i := by
      have := abs_corrL_le j c hA hL h₂L h₃L (torusRep d (X i))
      rwa [← chiP_rep] at this
    have a2 := le_abs_self (fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i))
      (bgField d j c A b₂ (X i)))
    have a3 := le_abs_self (fderiv ℝ (fun z => b (torusProj d z)) (torusRep d (X i))
      (bgField d j c A b₃ (X i)))
    have ac := le_abs_self (corrL d j c A b₂ b₃ (torusRep d (X i)))
    have hv2 := hv h₂L
    have hv3 := hv h₃L
    -- coefficient bounds
    have hχi := hχ0 i
    have hr2 : r ^ 2 ≤ r := by nlinarith
    have hA1 : A * (6 * L ^ 2) * χ i ≤ CA * (6 * L ^ 2) * r * χ i := by
      have : A ≤ CA * r := hAle.trans (mul_le_mul_of_nonneg_left hr2 hCA)
      have h6 : 0 ≤ 6 * L ^ 2 * χ i := by positivity
      nlinarith
    have hA2 : A * (2 * L * (π * ((d : ℝ) + 1) ^ 2) * (2 : ℝ) ^ j) * χ i ≤
        CA * (2 * L * (π * ((d : ℝ) + 1) ^ 2)) * r * χ i := by
      have h2j : A * (2 : ℝ) ^ j ≤ CA * r := by
        calc A * (2 : ℝ) ^ j ≤ CA * r ^ 2 * (2 : ℝ) ^ j := by gcongr
          _ = CA * r * (r * (2 : ℝ) ^ j) := by ring
          _ = CA * r := by rw [hrq, mul_one]
      have h0 : 0 ≤ 2 * L * (π * ((d : ℝ) + 1) ^ 2) * χ i := by positivity
      calc A * (2 * L * (π * ((d : ℝ) + 1) ^ 2) * (2 : ℝ) ^ j) * χ i
          = (A * (2 : ℝ) ^ j) * (2 * L * (π * ((d : ℝ) + 1) ^ 2) * χ i) := by ring
        _ ≤ (CA * r) * (2 * L * (π * ((d : ℝ) + 1) ^ 2) * χ i) := by gcongr
        _ = _ := by ring
    have e : CA * (6 * L ^ 2 + 2 * L * (π * ((d : ℝ) + 1) ^ 2)) * r * χ i =
        CA * (6 * L ^ 2) * r * χ i + CA * (2 * L * (π * ((d : ℝ) + 1) ^ 2)) * r * χ i := by ring
    have e2 : 3 * L * (A * L * χ i) + 3 * L * (A * L * χ i) = A * (6 * L ^ 2) * χ i := by ring
    linarith
  have hobs := sum_le_sum fun i (_ : i ∈ univ) => hob i
  simp only [sum_neg_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hobs
  -- combine
  have hβN : 0 ≤ β * (N : ℝ)⁻¹ := by positivity
  have hp := mul_le_mul_of_nonneg_left hpairs hβN
  have e1 : β * ((N : ℝ)⁻¹ * ∑ i, ∑ k, (if i < k then fderiv ℝ G
      (torusRep d (X i) - torusRep d (X k)) (bgField d j c A b₂ (X i) - bgField d j c A b₂ (X k))
      else 0)) = β * (N : ℝ)⁻¹ * ∑ i, ∑ k, p₂ i k := by simp only [p₂]; ring
  have e2 : β * ((N : ℝ)⁻¹ * ∑ i, ∑ k, (if i < k then fderiv ℝ G
      (torusRep d (X i) - torusRep d (X k)) (bgField d j c A b₃ (X i) - bgField d j c A b₃ (X k))
      else 0)) = β * (N : ℝ)⁻¹ * ∑ i, ∑ k, p₃ i k := by simp only [p₃]; ring
  have e3 : cg * (β * ((N : ℝ)⁻¹ * ∑ i, ∑ k, gn i k)) = β * (N : ℝ)⁻¹ * (cg * ∑ i, ∑ k, gn i k) := by
    ring
  simp only [G] at e1 e2
  rw [e1, e2, e3]
  have e4 : β * (N : ℝ)⁻¹ * (2 * C₁ * A * L) * CS * ∑ i, chiP d j c (X i) =
      β * (N : ℝ)⁻¹ * ((2 * C₁ * A * L) * (CS * ∑ i, χ i)) := by simp only [χ]; ring
  have e5 : CA * (6 * L ^ 2 + 2 * L * (π * ((d : ℝ) + 1) ^ 2)) * r * ∑ i, chiP d j c (X i) =
      ∑ i, CA * (6 * L ^ 2 + 2 * L * (π * ((d : ℝ) + 1) ^ 2)) * r * χ i := by
    simp only [χ]; rw [mul_sum]
  rw [e4, e5]
  linarith

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp
