module

public import RieszPoincare.Providers.SmoothCase.MPBgIbp.Field

@[expose] public section

set_option autoImplicit false

/-!
# Background pair sources (`#close-background-source`, `#band-far-background-source`,
source L1177–L1203)

For the field `v = a ∇b_ℓ` (`a = A h²`) and a pair `x ≠ y` with shortest lift `z = x̃ - ỹ`:
* `pair_eq` — the source split
  `∇g(z)·(v(x) - v(y)) = a(x) ∇g(z)·(∇b_ℓ(x) - ∇b_ℓ(y)) + (a(x) - a(y)) ∇g(z)·∇b_ℓ(y)`;
* `far_pair_abs` — `|∇g(z)·(v(x) - v(y))| ≤ C₁ |z|^{-s-1} A L (χ(x) + χ(y))`;
* `close_pair_lower` — for `|z| ≤ r` and a one-sided bound `∇g(z)·(∇b_ℓ(w+z) - ∇b_ℓ(w)) ≥ -T`:
  `∇g(z)·(v(x) - v(y)) ≥ -(A χ(x) T + A C_χ 2^j χ(x)|z| C₁|z|^{-s-1} L)`;
* `close_scalar` — the two close sources (`b₂`: `T = C₂(1+|z|^{-s})`, `b₃`: `T = C₃|z|^{-p}`
  with `p ≤ s+1`, `p ≤ t`) are absorbed by `c_g r^{t-s} χ(x)|z|^{-t}` once `K r ≤ c_g`
  (`A ≤ C_A r²`).
-/

open MeasureTheory Finset Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusIBP RieszPoincareDraft

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma proj_rep_add_short (x y : UnitAddTorus (Fin d)) :
    torusProj d (torusRep d y + shortLift d (x - y)) = x := by
  rw [TorusPair.torusProj_add, TorusKernel.torusProj_torusRep, torusProj_shortLift]
  abel

lemma chiP_eq_profL (j : ℕ) (c x y : UnitAddTorus (Fin d)) :
    chiP d j c x = profL d j c (torusRep d y + shortLift d (x - y)) ^ 2 := by
  rw [← chiP_proj, proj_rep_add_short]

lemma chiP_eq_profL_rep (j : ℕ) (c y : UnitAddTorus (Fin d)) :
    chiP d j c y = profL d j c (torusRep d y) ^ 2 := by
  rw [← chiP_proj, TorusKernel.torusProj_torusRep]

/-- The source split of a pair increment of `a ∇b_ℓ`, read on the shortest lift. -/
theorem pair_eq (j : ℕ) (c : UnitAddTorus (Fin d)) (A : ℝ) (bl : UnitAddTorus (Fin d) → ℝ)
    (s a : ℝ) (x y : UnitAddTorus (Fin d)) :
    fderiv ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z)) (torusRep d x - torusRep d y)
        (bgField d j c A bl x - bgField d j c A bl y) =
      A * chiP d j c x * fderiv ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z))
          (shortLift d (x - y))
          (gradient (fun z => bl (torusProj d z)) (torusRep d y + shortLift d (x - y)) -
            gradient (fun z => bl (torusProj d z)) (torusRep d y)) +
        A * (chiP d j c x - chiP d j c y) *
          fderiv ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z)) (shortLift d (x - y))
            (gradient (fun z => bl (torusProj d z)) (torusRep d y)) := by
  obtain ⟨n, hn⟩ := torusRep_sub_eq x y
  set zs := shortLift d (x - y)
  set nv : E d := WithLp.toLp 2 (fun j => (n j : ℝ))
  have hx : torusRep d x = (torusRep d y + zs) + nv := by rw [add_assoc, ← hn]; abel
  have hgx : gradient (fun z => bl (torusProj d z)) (torusRep d x) =
      gradient (fun z => bl (torusProj d z)) (torusRep d y + zs) := by
    rw [hx, gradient_lift_shift]
  have hD : fderiv ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z))
      (torusRep d x - torusRep d y) =
      fderiv ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z)) zs := by
    rw [hn]; exact fderiv_periodic (fun w => lift_periodic _ n w) zs
  unfold bgField
  rw [hD, hgx]
  set g1 := gradient (fun z => bl (torusProj d z)) (torusRep d y + zs)
  set g0 := gradient (fun z => bl (torusProj d z)) (torusRep d y)
  have e : (A * profH d j c x ^ 2) • g1 - (A * profH d j c y ^ 2) • g0 =
      (A * chiP d j c x) • (g1 - g0) + (A * (chiP d j c x - chiP d j c y)) • g0 := by
    unfold chiP
    rw [smul_sub, mul_sub, sub_smul]
    abel
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma norm_bgField_le (j : ℕ) (c : UnitAddTorus (Fin d)) {A L : ℝ} (hA : 0 ≤ A)
    {bl : UnitAddTorus (Fin d) → ℝ} (hbl : ∀ p, ‖fderiv ℝ (fun z => bl (torusProj d z)) p‖ ≤ L)
    (x : UnitAddTorus (Fin d)) : ‖bgField d j c A bl x‖ ≤ A * L * chiP d j c x := by
  unfold bgField
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_gradient_eq]
  have := hbl (torusRep d x)
  have h0 : 0 ≤ A * profH d j c x ^ 2 := by positivity
  calc A * profH d j c x ^ 2 * ‖fderiv ℝ (fun z => bl (torusProj d z)) (torusRep d x)‖
      ≤ A * profH d j c x ^ 2 * L := mul_le_mul_of_nonneg_left this h0
    _ = A * L * chiP d j c x := by unfold chiP; ring

/-- Far (and band) pairs: `|∇g(z)·(v(x) - v(y))| ≤ C₁|z|^{-s-1} A L (χ(x) + χ(y))`. -/
theorem far_pair_abs (j : ℕ) (c : UnitAddTorus (Fin d)) {A L : ℝ} (hA : 0 ≤ A)
    {bl : UnitAddTorus (Fin d) → ℝ} (hbl : ∀ p, ‖fderiv ℝ (fun z => bl (torusProj d z)) p‖ ≤ L)
    {s a C₁ : ℝ}
    (hC₁ : ∀ z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      ‖fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) z‖ ≤ C₁ * ‖z‖ ^ (-(s + 1)))
    {x y : UnitAddTorus (Fin d)} (hxy : x ≠ y) :
    |fderiv ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z)) (torusRep d x - torusRep d y)
        (bgField d j c A bl x - bgField d j c A bl y)| ≤
      C₁ * ‖shortLift d (x - y)‖ ^ (-(s + 1)) * (A * L * (chiP d j c x + chiP d j c y)) := by
  obtain ⟨n, hn⟩ := torusRep_sub_eq x y
  have hD : fderiv ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z))
      (torusRep d x - torusRep d y) =
      fderiv ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z)) (shortLift d (x - y)) := by
    rw [hn]; exact fderiv_periodic (fun w => lift_periodic _ n w) _
  rw [hD, ← Real.norm_eq_abs]
  have hz : shortLift d (x - y) ≠ 0 := shortLift_ne_zero (sub_ne_zero.mpr hxy)
  refine ((fderiv ℝ _ _).le_opNorm _).trans ?_
  have h1 := hC₁ _ hz (abs_shortLift_le _)
  have h2 : ‖bgField d j c A bl x - bgField d j c A bl y‖ ≤
      A * L * (chiP d j c x + chiP d j c y) := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_bgField_le j c hA hbl x
    have := norm_bgField_le j c hA hbl y
    linarith
  exact mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)

/-- Close pairs: `∇g(z)·(v(x) - v(y)) ≥ -(A χ(x) T + A (C_χ 2^j χ(x)|z|)(C₁|z|^{-s-1} L))`. -/
theorem close_pair_lower (j : ℕ) (c : UnitAddTorus (Fin d)) {A L : ℝ} (hA : 0 ≤ A)
    {bl : UnitAddTorus (Fin d) → ℝ} (hbl : ∀ p, ‖fderiv ℝ (fun z => bl (torusProj d z)) p‖ ≤ L)
    {s a C₁ : ℝ}
    (hC₁ : ∀ z : E d, z ≠ 0 → (∀ j, |z j| ≤ 1 / 2) →
      ‖fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)) z‖ ≤ C₁ * ‖z‖ ^ (-(s + 1)))
    {T : ℝ} {x y : UnitAddTorus (Fin d)} (hxy : x ≠ y)
    (hT : -T ≤ fderiv ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z)) (shortLift d (x - y))
          (gradient (fun z => bl (torusProj d z)) (torusRep d y + shortLift d (x - y)) -
            gradient (fun z => bl (torusProj d z)) (torusRep d y)))
    (hr : ‖shortLift d (x - y)‖ ≤ ((2 : ℝ) ^ j)⁻¹) :
    -(A * chiP d j c x * T + A * (Cchi d * (2 : ℝ) ^ j * chiP d j c x * ‖shortLift d (x - y)‖) *
        (C₁ * ‖shortLift d (x - y)‖ ^ (-(s + 1)) * L)) ≤
      fderiv ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z)) (torusRep d x - torusRep d y)
        (bgField d j c A bl x - bgField d j c A bl y) := by
  rw [pair_eq]
  set zs := shortLift d (x - y)
  have hz : zs ≠ 0 := shortLift_ne_zero (sub_ne_zero.mpr hxy)
  set T2 := fderiv ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z)) zs
    (gradient (fun z => bl (torusProj d z)) (torusRep d y))
  have hT2 : |T2| ≤ C₁ * ‖zs‖ ^ (-(s + 1)) * L := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ _ _).le_opNorm _).trans ?_
    rw [norm_gradient_eq]
    have h1 := hC₁ _ hz (abs_shortLift_le _)
    exact mul_le_mul h1 (hbl _) (norm_nonneg _) (le_trans (norm_nonneg _) h1)
  have hΔ : |chiP d j c x - chiP d j c y| ≤ Cchi d * (2 : ℝ) ^ j * chiP d j c x * ‖zs‖ := by
    rw [chiP_eq_profL j c x y, chiP_eq_profL_rep j c y]
    exact chiL_sub_le j c _ _ hr
  have hχ : 0 ≤ chiP d j c x := sq_nonneg _
  have h1 : A * chiP d j c x * -T ≤ A * chiP d j c x *
      fderiv ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z)) zs
        (gradient (fun z => bl (torusProj d z)) (torusRep d y + zs) -
          gradient (fun z => bl (torusProj d z)) (torusRep d y)) :=
    mul_le_mul_of_nonneg_left hT (mul_nonneg hA hχ)
  have h2 : |A * (chiP d j c x - chiP d j c y) * T2| ≤
      A * (Cchi d * (2 : ℝ) ^ j * chiP d j c x * ‖zs‖) * (C₁ * ‖zs‖ ^ (-(s + 1)) * L) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hA]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΔ hA) hT2 (abs_nonneg _)
      (mul_nonneg hA (le_trans (abs_nonneg _) hΔ))
  have h3 := neg_abs_le (A * (chiP d j c x - chiP d j c y) * T2)
  linarith

/-! ### Scalar absorption -/

lemma rpow_neg_le_of_le {ρ r p t : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hpt : p ≤ t) :
    ρ ^ (-p) ≤ r ^ (t - p) * ρ ^ (-t) := by
  have e : ρ ^ (-p) = ρ ^ (t - p) * ρ ^ (-t) := by
    rw [← Real.rpow_add hρ]; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hρ.le hρr (by linarith))
    (Real.rpow_nonneg hρ.le _)

/-- The close sources are absorbed by the reserved gain. -/
theorem close_scalar {A CA r q ρ χ C₁ C₂ C₃ Cx L s t p cg P₂ P₃ : ℝ}
    (hA : 0 ≤ A) (hAle : A ≤ CA * r ^ 2) (hχ : 0 ≤ χ) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr1 : r ≤ 1)
    (hrq : r * q = 1) (hs : 0 < s) (hst : s < t) (hps : p ≤ s + 1) (hpt : p ≤ t)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCx : 0 ≤ Cx) (hL : 0 ≤ L)
    (hK : r * (CA * (2 * C₂ + C₃ + 2 * Cx * C₁ * L)) ≤ cg)
    (h2 : -(A * χ * (C₂ * (1 + ρ ^ (-s))) + A * (Cx * q * χ * ρ) * (C₁ * ρ ^ (-(s + 1)) * L)) ≤ P₂)
    (h3 : -(A * χ * (C₃ * ρ ^ (-p)) + A * (Cx * q * χ * ρ) * (C₁ * ρ ^ (-(s + 1)) * L)) ≤ P₃) :
    0 ≤ P₂ + P₃ + cg * (r ^ (t - s) * χ * ρ ^ (-t)) := by
  have hr0 : 0 < r := hρ.trans_le hρr
  have hq : q = r⁻¹ := by field_simp; linarith
  set g := r ^ (t - s) * ρ ^ (-t) with hg
  have hg0 : 0 ≤ g := by positivity
  have hCA : 0 ≤ CA := by
    by_contra h; push Not at h
    have : CA * r ^ 2 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  -- `1 ≤ ρ^{-s}`
  have h1s : 1 ≤ ρ ^ (-s) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ (hρr.trans hr1) (by linarith)
  have hρs : ρ ^ (-s) ≤ g := by
    have := rpow_neg_le_of_le hρ hρr hst.le; rw [hg]; linarith
  have hρp : r * ρ ^ (-p) ≤ g := by
    have h1 := rpow_neg_le_of_le hρ hρr hpt
    have h2 : r * r ^ (t - p) ≤ r ^ (t - s) := by
      rw [← Real.rpow_one_add' hr0.le (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
    calc r * ρ ^ (-p) ≤ r * (r ^ (t - p) * ρ ^ (-t)) := mul_le_mul_of_nonneg_left h1 hr0.le
      _ = (r * r ^ (t - p)) * ρ ^ (-t) := by ring
      _ ≤ r ^ (t - s) * ρ ^ (-t) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hρ.le _)
  have hρρ : ρ * ρ ^ (-(s + 1)) = ρ ^ (-s) := by
    rw [← Real.rpow_one_add' hρ.le (by linarith)]; congr 1; ring
  have hAr : A * q ≤ CA * r := by
    rw [hq]
    calc A * r⁻¹ ≤ CA * r ^ 2 * r⁻¹ := mul_le_mul_of_nonneg_right hAle (by positivity)
      _ = CA * r := by field_simp
  -- the three negative terms
  have t1 : A * χ * (C₂ * (1 + ρ ^ (-s))) ≤ r * (CA * (2 * C₂)) * (χ * g) := by
    have hb : 1 + ρ ^ (-s) ≤ 2 * g := by linarith
    have hr2 : r ^ 2 ≤ r := by nlinarith
    calc A * χ * (C₂ * (1 + ρ ^ (-s))) ≤ (CA * r ^ 2) * χ * (C₂ * (2 * g)) := by gcongr
      _ ≤ (CA * r) * χ * (C₂ * (2 * g)) := by gcongr
      _ = r * (CA * (2 * C₂)) * (χ * g) := by ring
  have t2 : A * χ * (C₃ * ρ ^ (-p)) ≤ r * (CA * C₃) * (χ * g) := by
    calc A * χ * (C₃ * ρ ^ (-p)) ≤ (CA * r ^ 2) * χ * (C₃ * ρ ^ (-p)) := by gcongr
      _ = CA * r * χ * C₃ * (r * ρ ^ (-p)) := by ring
      _ ≤ CA * r * χ * C₃ * g := by gcongr
      _ = r * (CA * C₃) * (χ * g) := by ring
  have t3 : A * (Cx * q * χ * ρ) * (C₁ * ρ ^ (-(s + 1)) * L) ≤
      r * (CA * (Cx * C₁ * L)) * (χ * g) := by
    calc A * (Cx * q * χ * ρ) * (C₁ * ρ ^ (-(s + 1)) * L)
        = (A * q) * (Cx * χ * C₁ * L) * (ρ * ρ ^ (-(s + 1))) := by ring
      _ = (A * q) * (Cx * χ * C₁ * L) * ρ ^ (-s) := by rw [hρρ]
      _ ≤ (CA * r) * (Cx * χ * C₁ * L) * g := by gcongr
      _ = r * (CA * (Cx * C₁ * L)) * (χ * g) := by ring
  have hfin : r * (CA * (2 * C₂ + C₃ + 2 * Cx * C₁ * L)) * (χ * g) ≤ cg * (χ * g) :=
    mul_le_mul_of_nonneg_right hK (mul_nonneg hχ hg0)
  have e : cg * (r ^ (t - s) * χ * ρ ^ (-t)) = cg * (χ * g) := by rw [hg]; ring
  rw [e]
  nlinarith

end RieszPoincare.Providers.SmoothCase.MiddleCore.MidPoint.BgIbp
