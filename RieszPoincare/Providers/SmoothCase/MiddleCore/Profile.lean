module

public import RieszPoincare.Providers.SmoothCase.MiddleCore.ShellSum

@[expose] public section

set_option autoImplicit false

/-!
# Parts of `eq:middle#cutoff-profile` (source L983–L988)

Proved here: the lift of `h` is `C^∞` (`contDiff_profH_lift`) and the lower half of
`χ ≍ (r/R_x)^d` (`le_chiP`: `π^{-d} (r/R_x)^d ≤ χ`); the upper half is `chiP_le`
(ShellSum.lean).  Open for `CutoffProfileStmt`: the derivative bounds `|∇h| ≤ C h/R_x`,
`|∇²h| ≤ C h/R_x²`.
-/

open Finset Real
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MiddleCore

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
open RieszPoincareDraft

variable {d : ℕ}

/-- The lift of the profile `h` is `C^∞`. -/
theorem contDiff_profH_lift (j : ℕ) (c : UnitAddTorus (Fin d)) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) => profH d j c (torusProj d z)) := by
  set cr : Fin d → ℝ := fun a => (AddCircle.equivIco (1 : ℝ) 0 (c a) : ℝ)
  have hc : ∀ a, c a = ((cr a : ℝ) : UnitAddCircle) := fun a => AddCircle.coe_equivIco.symm
  have e : (fun z : EuclideanSpace ℝ (Fin d) => profH d j c (torusProj d z)) =
      fun z => (1 + ((2 : ℝ) ^ j) ^ 2 *
        ∑ a, Real.sin (π * (z a - cr a)) ^ 2) ^ (-((d : ℝ) / 4)) := by
    funext z
    unfold profH
    have hs : ∑ a, Real.sin (π * ‖torusProj d z a - c a‖) ^ 2 =
        ∑ a, Real.sin (π * (z a - cr a)) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hc a]
      show Real.sin (π * ‖((z a : ℝ) : UnitAddCircle) - ((cr a : ℝ) : UnitAddCircle)‖) ^ 2 = _
      rw [← AddCircle.coe_sub, sin_sq_pi_norm_coe]
    rw [hs]
  rw [e]
  refine ContDiff.rpow_const_of_ne ?_ fun z => ?_
  · refine contDiff_const.add (contDiff_const.mul (ContDiff.sum fun a _ => ?_))
    exact (Real.contDiff_sin.comp (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.sub contDiff_const))).pow 2
  · positivity

/-- `sin²(π θ) ≤ π² θ²` for `θ = ‖t‖`. -/
lemma sin_sq_le_sq (t : UnitAddCircle) : Real.sin (π * ‖t‖) ^ 2 ≤ π ^ 2 * ‖t‖ ^ 2 := by
  have h0 := norm_nonneg t
  have h1 := norm_circle_le_half t
  have hs0 : 0 ≤ Real.sin (π * ‖t‖) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hs1 : Real.sin (π * ‖t‖) ≤ π * ‖t‖ := Real.sin_le (by positivity)
  rw [← mul_pow]
  exact pow_le_pow_left₀ hs0 hs1 2

/-- **Lower half of `χ ≍ (r/R_x)^d`**: `π^{-d} (r/R_x)^d ≤ χ(x)`. -/
theorem le_chiP (j : ℕ) (c x : UnitAddTorus (Fin d)) :
    (π⁻¹) ^ d * (((2 : ℝ) ^ j)⁻¹ / RX j c x) ^ d ≤ chiP d j c x := by
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  set T := tnorm (x - c) with hT
  have hT0 : 0 ≤ T := tnorm_nonneg _
  set S := ∑ a, Real.sin (π * ‖x a - c a‖) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hTS : S ≤ π ^ 2 * T ^ 2 := by
    rw [hT, tnorm, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _), Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => sin_sq_le_sq (x a - c a)
  set y := T * (2 : ℝ) ^ j with hy
  have hy0 : 0 ≤ y := by positivity
  set base := 1 + ((2 : ℝ) ^ j) ^ 2 * S with hbase
  have hb1 : 1 ≤ base := by
    have : 0 ≤ ((2 : ℝ) ^ j) ^ 2 * S := by positivity
    linarith
  have hb0 : 0 < base := lt_of_lt_of_le one_pos hb1
  have hb : base ≤ (π * (1 + y)) ^ 2 := by
    have h1 : ((2 : ℝ) ^ j) ^ 2 * S ≤ π ^ 2 * y ^ 2 := by
      rw [hy, mul_pow]
      have := mul_le_mul_of_nonneg_left hTS (sq_nonneg ((2 : ℝ) ^ j))
      linarith
    have hπ : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith
  have hχ : chiP d j c x = ((base ^ (-(1 / 4 : ℝ))) ^ 2) ^ d := by
    unfold chiP profH
    rw [← hS, ← hbase]
    have e : -((d : ℝ) / 4) = -(1 / 4 : ℝ) * d := by ring
    rw [e, Real.rpow_mul_natCast hb0.le, ← pow_mul, ← pow_mul, mul_comm]
  have hq : (base ^ (-(1 / 4 : ℝ))) ^ 2 = (√base)⁻¹ := by
    rw [← Real.rpow_mul_natCast hb0.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hb0.le]
    norm_num
  have hsq : √base ≤ π * (1 + y) :=
    Real.sqrt_le_iff.2 ⟨by positivity, hb⟩
  have hle : π⁻¹ * (r / RX j c x) ≤ (√base)⁻¹ := by
    have hR : RX j c x = r * (1 + y) := by
      unfold RX; rw [← hr, ← hT, hy, hr]; field_simp
    rw [hR]
    have h1y : 0 < 1 + y := by linarith
    rw [show π⁻¹ * (r / (r * (1 + y))) = (π * (1 + y))⁻¹ by field_simp]
    exact inv_anti₀ (Real.sqrt_pos.2 hb0) hsq
  rw [hχ, hq, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 Real.pi_pos.le)
    (div_nonneg hr0.le (hr0.le.trans (r_le_RX j c x)))) hle d

end RieszPoincare.Providers.SmoothCase.MiddleCore
