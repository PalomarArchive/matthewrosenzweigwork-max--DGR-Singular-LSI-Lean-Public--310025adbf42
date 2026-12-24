module

public import RieszPoincare.Providers.SmoothCase.MidFreq.Field

@[expose] public section

set_option autoImplicit false

/-!
# `eq:middle#cutoff-profile` (source §2.5, L983–L988): `CutoffProfileStmt`

On the lift, `h̃(z) = g(z)^{-d/4}` with `g = 1 + r^{-2} S`, `S(z) = ∑_a sin²(π(z_a - c_a))`.
Direct differentiation (`hasFDerivAt_HL`, `hasFDerivAt_fderivHL`) gives
`∇h̃ = -(d/4) r^{-2} g^{-d/4-1} ∇S` and the product-rule form of `∇²h̃`; with
`|∇S|² ≤ 4π² d S`, `|∇²S| ≤ 2π² d`, Jordan's inequality `S ≥ 4|x - c|²`
(hence `R_x² ≤ 2 r² g`) this yields

* `norm_fderiv_HL_mul_RX_le` — `|∇h| R_x ≤ C₁ h`;
* `norm_fderiv2_HL_mul_RX_sq_le` — `|∇²h| R_x² ≤ C₂ h`;
* `cutoffProfile : CutoffProfileStmt`.

Also proved here, for `eq:close`: the comparability `h(u) ≤ (1+2π²)^{d/4} h(x)` for
`|u - x| ≤ r` (`HL_le_of_near`) and the two mean-value bounds `HL_sub_le`,
`norm_FH_sub_le` (`F = h ∇h`).
-/

open Real Finset
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MPCloseCut

open RieszPoincareDraft RieszPoincare.Providers.TorusPair
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MidFreq

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Coordinates of the lift -/

/-- A real representative of the centre. -/
noncomputable def cRep (c : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  fun a => (AddCircle.equivIco (1 : ℝ) 0 (c a) : ℝ)

/-- `S(z) = ∑_a sin²(π(z_a - c_a))`. -/
noncomputable def sinS (cr : Fin d → ℝ) (z : E d) : ℝ := ∑ a, Real.sin (π * (z a - cr a)) ^ 2

lemma sinS_nonneg (cr : Fin d → ℝ) (z : E d) : 0 ≤ sinS cr z :=
  Finset.sum_nonneg fun _a _ => sq_nonneg _

lemma sinS_eq (c : UnitAddTorus (Fin d)) (z : E d) :
    sinS (cRep c) z = ∑ a, Real.sin (π * ‖torusProj d z a - c a‖) ^ 2 := by
  have hc : ∀ a, c a = ((cRep c a : ℝ) : UnitAddCircle) := fun a => AddCircle.coe_equivIco.symm
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hc a]
  show _ = Real.sin (π * ‖((z a : ℝ) : UnitAddCircle) - ((cRep c a : ℝ) : UnitAddCircle)‖) ^ 2
  rw [← AddCircle.coe_sub, Middle.sin_sq_pi_norm_coe]

lemma HL_eq (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    HL d j c z = (1 + ((2 : ℝ) ^ j) ^ 2 * sinS (cRep c) z) ^ (-((d : ℝ) / 4)) := by
  rw [sinS_eq]; rfl

lemma HL_fun (j : ℕ) (c : UnitAddTorus (Fin d)) :
    HL d j c = fun z => (1 + ((2 : ℝ) ^ j) ^ 2 * sinS (cRep c) z) ^ (-((d : ℝ) / 4)) :=
  funext (HL_eq j c)

/-- Jordan: `4 |π(z) - c|² ≤ S(z)`. -/
lemma four_tnorm_sq_le (c : UnitAddTorus (Fin d)) (z : E d) :
    4 * tnorm (torusProj d z - c) ^ 2 ≤ sinS (cRep c) z := by
  rw [sinS_eq, tnorm, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _), Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => four_sq_le_sin_sq (torusProj d z a - c a)

/-! ### Derivatives of `S` -/

lemma hasFDerivAt_coord (cr : ℝ) (a : Fin d) (z : E d) :
    HasFDerivAt (fun z : E d => π * (z a - cr))
      (π • (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)) z :=
  (((EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ).hasFDerivAt).sub_const cr).const_mul π

/-- `DS(z) = ∑_a π sin(2π(z_a - c_a)) e_a^*`. -/
noncomputable def dS (cr : Fin d → ℝ) (z : E d) : (E d) →L[ℝ] ℝ :=
  ∑ a, (π * Real.sin (2 * (π * (z a - cr a)))) •
    (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)

/-- `D²S(z) = ∑_a 2π² cos(2π(z_a - c_a)) e_a^* ⊗ e_a^*`. -/
noncomputable def d2S (cr : Fin d → ℝ) (z : E d) : (E d) →L[ℝ] (E d) →L[ℝ] ℝ :=
  ∑ a, ((2 * π ^ 2 * Real.cos (2 * (π * (z a - cr a)))) •
    (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)

lemma hasFDerivAt_sinS (cr : Fin d → ℝ) (z : E d) : HasFDerivAt (sinS cr) (dS cr z) z := by
  have h : ∀ a ∈ (univ : Finset (Fin d)),
      HasFDerivAt (fun z : E d => Real.sin (π * (z a - cr a)) ^ 2)
        ((π * Real.sin (2 * (π * (z a - cr a)))) •
          (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)) z := fun a _ => by
    have h2 := ((Real.hasDerivAt_sin _).comp_hasFDerivAt z (hasFDerivAt_coord (cr a) a z)).pow 2
    refine h2.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun u => ?_
    simp [Real.sin_two_mul]
    ring
  exact HasFDerivAt.fun_sum h

lemma hasFDerivAt_dS (cr : Fin d → ℝ) (z : E d) : HasFDerivAt (dS cr) (d2S cr z) z := by
  have h : ∀ a ∈ (univ : Finset (Fin d)),
      HasFDerivAt (fun z : E d => (π * Real.sin (2 * (π * (z a - cr a)))) •
          (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ))
        (((2 * π ^ 2 * Real.cos (2 * (π * (z a - cr a)))) •
          (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)) z := fun a _ => by
    have h1 := (((Real.hasDerivAt_sin _).comp_hasFDerivAt z
      ((hasFDerivAt_coord (cr a) a z).const_mul 2)).const_mul π).smul_const
        (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)
    refine h1.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  exact HasFDerivAt.fun_sum h

lemma norm_proj_le (a : Fin d) : ‖(EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    simpa using PiLp.norm_apply_le u a

lemma norm_dS_le (cr : Fin d → ℝ) (z : E d) :
    ‖dS cr z‖ ≤ ∑ a, 2 * π * |Real.sin (π * (z a - cr a))| := by
  unfold dS
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  set θ := π * (z a - cr a)
  have h1 : |π * Real.sin (2 * θ)| ≤ 2 * π * |Real.sin θ| := by
    rw [Real.sin_two_mul, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_two]
    have hc := Real.abs_cos_le_one θ
    have := mul_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg (Real.sin θ))) (sub_nonneg.2 hc)
    nlinarith
  calc |π * Real.sin (2 * θ)| * ‖(EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)‖
      ≤ (2 * π * |Real.sin θ|) * 1 :=
        mul_le_mul h1 (norm_proj_le a) (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

lemma norm_dS_sq_le (cr : Fin d → ℝ) (z : E d) :
    ‖dS cr z‖ ^ 2 ≤ 4 * π ^ 2 * d * sinS cr z := by
  have h := norm_dS_le cr z
  have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d)))
    (f := fun a => 2 * π * |Real.sin (π * (z a - cr a))|)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  calc ‖dS cr z‖ ^ 2 ≤ (∑ a, 2 * π * |Real.sin (π * (z a - cr a))|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ _ := h2
    _ = 4 * π ^ 2 * d * sinS cr z := by
        simp only [mul_pow, sq_abs, sinS, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring

lemma norm_d2S_le (cr : Fin d → ℝ) (z : E d) : ‖d2S cr z‖ ≤ 2 * π ^ 2 * d := by
  unfold d2S
  have hb : ∀ a ∈ (univ : Finset (Fin d)),
      ‖((2 * π ^ 2 * Real.cos (2 * (π * (z a - cr a)))) •
        (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)‖ ≤ 2 * π ^ 2 := fun a _ => by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
    have h1 : |2 * π ^ 2 * Real.cos (2 * (π * (z a - cr a)))| ≤ 2 * π ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π ^ 2)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hp := norm_proj_le (d := d) a
    calc |2 * π ^ 2 * Real.cos (2 * (π * (z a - cr a)))| *
          ‖(EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)‖ *
          ‖(EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)‖ ≤ (2 * π ^ 2) * 1 * 1 := by
          gcongr
      _ = _ := by ring
  have hs := norm_sum_le (univ : Finset (Fin d)) (fun a =>
      ((2 * π ^ 2 * Real.cos (2 * (π * (z a - cr a)))) •
        (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) a : (E d) →L[ℝ] ℝ))
  refine hs.trans ((Finset.sum_le_sum hb).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `‖c • B‖ ≤ |c| ‖B‖` for a bilinear form. -/
lemma norm_smul_bilin_le (c : ℝ) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) : ‖c • B‖ ≤ |c| * ‖B‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by
    rw [show (c • B) u = c • B u from rfl, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (B.le_opNorm u) (abs_nonneg c)

/-! ### Derivatives of the profile -/

/-- `g = 1 + r^{-2} S`. -/
noncomputable def gS (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) : ℝ :=
  1 + ((2 : ℝ) ^ j) ^ 2 * sinS (cRep c) z

lemma one_le_gS (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) : 1 ≤ gS j c z := by
  have := sinS_nonneg (cRep c) z
  unfold gS; nlinarith [pow_pos (pow_pos (two_pos (α := ℝ)) j) 2]

lemma gS_pos (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) : 0 < gS j c z :=
  lt_of_lt_of_le one_pos (one_le_gS j c z)

lemma HL_eq_gS (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    HL d j c z = gS j c z ^ (-((d : ℝ) / 4)) := HL_eq j c z

lemma hasFDerivAt_gS (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    HasFDerivAt (gS j c) (((2 : ℝ) ^ j) ^ 2 • dS (cRep c) z) z :=
  ((hasFDerivAt_sinS (cRep c) z).const_mul _).const_add 1

/-- The scalar factor `κ = -(d/4) r^{-2} g^{-d/4-1}` of `∇h̃ = κ ∇S`. -/
noncomputable def kapH (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) : ℝ :=
  -((d : ℝ) / 4) * ((2 : ℝ) ^ j) ^ 2 * gS j c z ^ (-((d : ℝ) / 4) - 1)

lemma hasFDerivAt_HL (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    HasFDerivAt (HL d j c) (kapH j c z • dS (cRep c) z) z := by
  have hfun : HL d j c = fun z => gS j c z ^ (-((d : ℝ) / 4)) := HL_fun j c
  rw [hfun]
  refine ((hasFDerivAt_gS j c z).rpow_const (p := -((d : ℝ) / 4))
    (Or.inl (gS_pos j c z).ne')).congr_fderiv ?_
  rw [smul_smul]
  unfold kapH
  congr 1
  ring

lemma fderiv_HL (j : ℕ) (c : UnitAddTorus (Fin d)) :
    fderiv ℝ (HL d j c) = fun z => kapH j c z • dS (cRep c) z :=
  funext fun z => (hasFDerivAt_HL j c z).fderiv

/-- Derivative of `κ`. -/
noncomputable def dkapH (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) : (E d) →L[ℝ] ℝ :=
  (-((d : ℝ) / 4) * ((2 : ℝ) ^ j) ^ 2) •
    (((-((d : ℝ) / 4) - 1) * gS j c z ^ (-((d : ℝ) / 4) - 1 - 1)) •
      (((2 : ℝ) ^ j) ^ 2 • dS (cRep c) z))

lemma hasFDerivAt_kapH (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    HasFDerivAt (kapH j c) (dkapH j c z) z :=
  ((hasFDerivAt_gS j c z).rpow_const (p := -((d : ℝ) / 4) - 1)
    (Or.inl (gS_pos j c z).ne')).const_mul (-((d : ℝ) / 4) * ((2 : ℝ) ^ j) ^ 2)

lemma hasFDerivAt_fderivHL (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    HasFDerivAt (fderiv ℝ (HL d j c))
      (kapH j c z • d2S (cRep c) z + (dkapH j c z).smulRight (dS (cRep c) z)) z := by
  rw [fderiv_HL]
  exact (hasFDerivAt_kapH j c z).fun_smul (hasFDerivAt_dS (cRep c) z)

lemma fderiv_fderiv_HL (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    fderiv ℝ (fderiv ℝ (HL d j c)) z =
      kapH j c z • d2S (cRep c) z + (dkapH j c z).smulRight (dS (cRep c) z) :=
  (hasFDerivAt_fderivHL j c z).fderiv

/-! ### The bounds -/

/-- `R_x² ≤ 2 r² g`. -/
lemma RX_sq_le (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    RX j c (torusProj d z) ^ 2 ≤ 2 * (((2 : ℝ) ^ j)⁻¹) ^ 2 * gS j c z := by
  have hT := four_tnorm_sq_le c z
  have hT0 := tnorm_nonneg (torusProj d z - c)
  have hS0 := sinS_nonneg (cRep c) z
  set T := tnorm (torusProj d z - c)
  set S := sinS (cRep c) z
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have hAr : ((2 : ℝ) ^ j) ^ 2 * r ^ 2 = 1 := by
    simp only [r]; rw [inv_pow, mul_inv_cancel₀ (by positivity)]
  have hR : RX j c (torusProj d z) = r + T := rfl
  rw [hR, gS]
  have e : 2 * r ^ 2 * (1 + ((2 : ℝ) ^ j) ^ 2 * S) = 2 * r ^ 2 + 2 * S * (((2 : ℝ) ^ j) ^ 2 * r ^ 2) := by
    ring
  rw [e, hAr]
  nlinarith [sq_nonneg (r - T)]

lemma abs_kapH (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    |kapH j c z| = (d : ℝ) / 4 * ((2 : ℝ) ^ j) ^ 2 * (HL d j c z / gS j c z) := by
  have hg := gS_pos j c z
  unfold kapH
  rw [Real.rpow_sub_one hg.ne', ← HL_eq_gS]
  have h1 : 0 ≤ (d : ℝ) / 4 * ((2 : ℝ) ^ j) ^ 2 * (HL d j c z / gS j c z) := by
    have := HL_nonneg j c z; positivity
  rw [show -((d : ℝ) / 4) * ((2 : ℝ) ^ j) ^ 2 * (HL d j c z / gS j c z) =
    -((d : ℝ) / 4 * ((2 : ℝ) ^ j) ^ 2 * (HL d j c z / gS j c z)) by ring, abs_neg,
    abs_of_nonneg h1]

lemma norm_dkapH (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    ‖dkapH j c z‖ ≤ (d : ℝ) / 4 * ((d : ℝ) / 4 + 1) * (((2 : ℝ) ^ j) ^ 2) ^ 2 *
      (HL d j c z / gS j c z ^ 2) * ‖dS (cRep c) z‖ := by
  have hg := gS_pos j c z
  have hH := HL_nonneg j c z
  unfold dkapH
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.rpow_sub_one hg.ne', Real.rpow_sub_one hg.ne', ← HL_eq_gS]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) / 4),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ j) ^ 2), abs_mul,
    show -((d : ℝ) / 4) - 1 = -((d : ℝ) / 4 + 1) by ring, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) / 4 + 1),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ HL d j c z / gS j c z / gS j c z)]
  have e : HL d j c z / gS j c z / gS j c z = HL d j c z / gS j c z ^ 2 := by
    rw [div_div, sq]
  rw [e]
  apply le_of_eq
  ring

/-- `C₁² = 8π² d (d/4)²`. -/
noncomputable def cOne (d : ℕ) : ℝ := √(8 * π ^ 2 * d * ((d : ℝ) / 4) ^ 2)

/-- `C₂ = 4π² d (d/4) + 8π² d (d/4)(d/4 + 1)`. -/
noncomputable def cTwo (d : ℕ) : ℝ :=
  4 * π ^ 2 * d * ((d : ℝ) / 4) + 8 * π ^ 2 * d * ((d : ℝ) / 4) * ((d : ℝ) / 4 + 1)

lemma cOne_nonneg (d : ℕ) : 0 ≤ cOne d := Real.sqrt_nonneg _

lemma cTwo_nonneg (d : ℕ) : 0 ≤ cTwo d := by unfold cTwo; positivity

/-- **`|∇h| R_x ≤ C₁ h`**. -/
theorem norm_fderiv_HL_mul_RX_le (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    ‖fderiv ℝ (HL d j c) z‖ * RX j c (torusProj d z) ≤ cOne d * HL d j c z := by
  have hg := gS_pos j c z
  have hg1 := one_le_gS j c z
  have hH := HL_nonneg j c z
  have hS0 := sinS_nonneg (cRep c) z
  have hR0 : 0 ≤ RX j c (torusProj d z) := (inv_pos.2 (by positivity)).le.trans (r_le_RX j c _)
  have hL2 := norm_dS_sq_le (cRep c) z
  have hR2 := RX_sq_le j c z
  set A : ℝ := ((2 : ℝ) ^ j) ^ 2
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have hAr : A * r ^ 2 = 1 := by
    simp only [A, r]; rw [inv_pow, mul_inv_cancel₀ (by positivity)]
  have hAS : A * sinS (cRep c) z ≤ gS j c z := by unfold gS; linarith
  rw [(hasFDerivAt_HL j c z).fderiv, norm_smul, Real.norm_eq_abs, abs_kapH]
  set L := ‖dS (cRep c) z‖
  set R := RX j c (torusProj d z)
  set g := gS j c z
  set H := HL d j c z
  set S := sinS (cRep c) z
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hLHS0 : 0 ≤ (d : ℝ) / 4 * A * (H / g) * L * R := by positivity
  have key : ((d : ℝ) / 4 * A * (H / g) * L * R) ^ 2 ≤ (cOne d * H) ^ 2 := by
    rw [show (cOne d * H) ^ 2 = 8 * π ^ 2 * d * ((d : ℝ) / 4) ^ 2 * H ^ 2 by
      rw [mul_pow, cOne, Real.sq_sqrt (by positivity)]]
    have e : ((d : ℝ) / 4 * A * (H / g) * L * R) ^ 2 =
        ((d : ℝ) / 4) ^ 2 * H ^ 2 * (A ^ 2 * L ^ 2 * R ^ 2 / g ^ 2) := by
      field_simp
    have hb : A ^ 2 * L ^ 2 * R ^ 2 / g ^ 2 ≤ 8 * π ^ 2 * d := by
      rw [div_le_iff₀ (by positivity)]
      calc A ^ 2 * L ^ 2 * R ^ 2 ≤ A ^ 2 * (4 * π ^ 2 * d * S) * (2 * r ^ 2 * g) := by
            gcongr
        _ = 8 * π ^ 2 * d * (A * S) * (A * r ^ 2) * g := by ring
        _ ≤ 8 * π ^ 2 * d * g * 1 * g := by rw [hAr]; gcongr
        _ = 8 * π ^ 2 * d * g ^ 2 := by ring
    rw [e]
    calc ((d : ℝ) / 4) ^ 2 * H ^ 2 * (A ^ 2 * L ^ 2 * R ^ 2 / g ^ 2) ≤
        ((d : ℝ) / 4) ^ 2 * H ^ 2 * (8 * π ^ 2 * d) := by gcongr
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ hLHS0 (by have := cOne_nonneg d; positivity) two_ne_zero).1 key

/-- **`|∇²h| R_x² ≤ C₂ h`**. -/
theorem norm_fderiv2_HL_mul_RX_sq_le (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) :
    ‖fderiv ℝ (fderiv ℝ (HL d j c)) z‖ * RX j c (torusProj d z) ^ 2 ≤ cTwo d * HL d j c z := by
  have hg := gS_pos j c z
  have hg1 := one_le_gS j c z
  have hH := HL_nonneg j c z
  have hS0 := sinS_nonneg (cRep c) z
  have hL2 := norm_dS_sq_le (cRep c) z
  have hR2 := RX_sq_le j c z
  have hD2 := norm_d2S_le (cRep c) z
  have hk := norm_dkapH j c z
  set A : ℝ := ((2 : ℝ) ^ j) ^ 2
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have hAr : A * r ^ 2 = 1 := by
    simp only [A, r]; rw [inv_pow, mul_inv_cancel₀ (by positivity)]
  have hAS : A * sinS (cRep c) z ≤ gS j c z := by unfold gS; linarith
  rw [fderiv_fderiv_HL]
  have htri : ‖kapH j c z • d2S (cRep c) z + (dkapH j c z).smulRight (dS (cRep c) z)‖ ≤
      |kapH j c z| * ‖d2S (cRep c) z‖ + ‖dkapH j c z‖ * ‖dS (cRep c) z‖ := by
    refine le_trans (norm_add_le (kapH j c z • d2S (cRep c) z)
      ((dkapH j c z).smulRight (dS (cRep c) z))) (add_le_add ?_ ?_)
    · exact norm_smul_bilin_le (kapH j c z) (d2S (cRep c) z)
    · rw [ContinuousLinearMap.norm_smulRight_apply]
  rw [abs_kapH] at htri
  set L := ‖dS (cRep c) z‖
  set R := RX j c (torusProj d z)
  set g := gS j c z
  set H := HL d j c z
  set S := sinS (cRep c) z
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hR20 : 0 ≤ R ^ 2 := sq_nonneg _
  have h1 : ‖kapH j c z • d2S (cRep c) z + (dkapH j c z).smulRight (dS (cRep c) z)‖ ≤
      (d : ℝ) / 4 * A * (H / g) * (2 * π ^ 2 * d) +
        (d : ℝ) / 4 * ((d : ℝ) / 4 + 1) * A ^ 2 * (H / g ^ 2) * (4 * π ^ 2 * d * S) := by
    refine htri.trans (add_le_add ?_ ?_)
    · gcongr
    · calc ‖dkapH j c z‖ * L ≤
            (d : ℝ) / 4 * ((d : ℝ) / 4 + 1) * A ^ 2 * (H / g ^ 2) * L * L := by
            gcongr
        _ = (d : ℝ) / 4 * ((d : ℝ) / 4 + 1) * A ^ 2 * (H / g ^ 2) * L ^ 2 := by ring
        _ ≤ _ := by gcongr
  calc ‖kapH j c z • d2S (cRep c) z + (dkapH j c z).smulRight (dS (cRep c) z)‖ * R ^ 2 ≤
      ((d : ℝ) / 4 * A * (H / g) * (2 * π ^ 2 * d) +
        (d : ℝ) / 4 * ((d : ℝ) / 4 + 1) * A ^ 2 * (H / g ^ 2) * (4 * π ^ 2 * d * S)) *
          (2 * r ^ 2 * g) := mul_le_mul h1 hR2 hR20 (by positivity)
    _ = H * (4 * π ^ 2 * d * ((d : ℝ) / 4) * (A * r ^ 2) +
        8 * π ^ 2 * d * ((d : ℝ) / 4) * ((d : ℝ) / 4 + 1) * (A * r ^ 2) * (A * S / g)) := by
        field_simp
        ring
    _ ≤ H * (4 * π ^ 2 * d * ((d : ℝ) / 4) * 1 +
        8 * π ^ 2 * d * ((d : ℝ) / 4) * ((d : ℝ) / 4 + 1) * 1 * 1) := by
        rw [hAr]
        gcongr
        rw [div_le_one hg]; exact hAS
    _ = cTwo d * H := by unfold cTwo; ring

/-! ### `CutoffProfileStmt` -/

/-- **`eq:middle#cutoff-profile`** (L983–L988). -/
theorem cutoffProfile : CutoffProfileStmt := by
  intro d _hd
  set C : ℝ := max (π ^ d) (max (2 ^ d) (max (cOne d) (cTwo d)))
  have hπ : π ^ d ≤ C := le_max_left _ _
  have h2 : (2 : ℝ) ^ d ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : cOne d ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h4 : cTwo d ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC : 0 < C := lt_of_lt_of_le (pow_pos Real.pi_pos d) hπ
  refine ⟨C, hC, fun j c => ⟨contDiff_profH_lift j c, fun z => ?_⟩⟩
  have hR : 0 < RX j c (torusProj d z) :=
    lt_of_lt_of_le (inv_pos.2 (by positivity)) (r_le_RX j c _)
  have hq0 : 0 ≤ ((2 : ℝ) ^ j)⁻¹ / RX j c (torusProj d z) := by positivity
  have hH := HL_nonneg j c z
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (le_chiP j c (torusProj d z))
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 d)
    rw [inv_pow]
    exact inv_anti₀ (pow_pos Real.pi_pos d) hπ
  · exact (chiP_le j c _).trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hq0 d))
  · show ‖fderiv ℝ (HL d j c) z‖ ≤ C * HL d j c z / RX j c (torusProj d z)
    rw [le_div_iff₀ hR]
    exact (norm_fderiv_HL_mul_RX_le j c z).trans (mul_le_mul_of_nonneg_right h3 hH)
  · show ‖fderiv ℝ (fderiv ℝ (HL d j c)) z‖ ≤ C * HL d j c z / RX j c (torusProj d z) ^ 2
    rw [le_div_iff₀ (by positivity)]
    exact (norm_fderiv2_HL_mul_RX_sq_le j c z).trans (mul_le_mul_of_nonneg_right h4 hH)

/-! ### Comparability and mean-value bounds (for `eq:close`) -/

/-- The vector `(sin(π(z_a - c_a)))_a`, with `|·|² = S`. -/
noncomputable def sinV (cr : Fin d → ℝ) (z : E d) : E d :=
  WithLp.toLp 2 (fun a => Real.sin (π * (z a - cr a)))

lemma norm_sinV_sq (cr : Fin d → ℝ) (z : E d) : ‖sinV cr z‖ ^ 2 = sinS cr z := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [sinV, sinS, Real.norm_eq_abs, sq_abs]

lemma norm_sinV_sub_le (cr : Fin d → ℝ) (x u : E d) :
    ‖sinV cr x - sinV cr u‖ ≤ π * ‖x - u‖ := by
  have h : ‖sinV cr x - sinV cr u‖ ^ 2 ≤ (π * ‖x - u‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [sinV, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h1 := Real.abs_sin_sub_sin_le (π * (x a - cr a)) (π * (u a - cr a))
    have e : π * (x a - cr a) - π * (u a - cr a) = π * (x a - u a) := by ring
    rw [e, abs_mul, abs_of_pos Real.pi_pos] at h1
    calc (Real.sin (π * (x a - cr a)) - Real.sin (π * (u a - cr a))) ^ 2 =
        |Real.sin (π * (x a - cr a)) - Real.sin (π * (u a - cr a))| ^ 2 := (sq_abs _).symm
      _ ≤ (π * |x a - u a|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = π ^ 2 * (x a - u a) ^ 2 := by rw [mul_pow, sq_abs]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-- The comparability constant `(1 + 2π²)^{d/4}`. -/
noncomputable def cCmp (d : ℕ) : ℝ := (1 + 2 * π ^ 2) ^ ((d : ℝ) / 4)

lemma cCmp_pos (d : ℕ) : 0 < cCmp d := Real.rpow_pos_of_pos (by positivity) _

/-- **Comparability**: `h(u) ≤ (1+2π²)^{d/4} h(x)` for `|u - x| ≤ r`. -/
theorem HL_le_of_near (j : ℕ) (c : UnitAddTorus (Fin d)) {x u : E d}
    (h : ‖x - u‖ ≤ ((2 : ℝ) ^ j)⁻¹) : HL d j c u ≤ cCmp d * HL d j c x := by
  set A : ℝ := ((2 : ℝ) ^ j) ^ 2
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have hAr : A * r ^ 2 = 1 := by
    simp only [A, r]; rw [inv_pow, mul_inv_cancel₀ (by positivity)]
  have hA : 0 ≤ A := by positivity
  set K : ℝ := 1 + 2 * π ^ 2
  have hK : 0 < K := by positivity
  have hgx : gS j c x ≤ K * gS j c u := by
    have h1 : ‖sinV (cRep c) x‖ ≤ ‖sinV (cRep c) u‖ + π * r := by
      have := norm_sub_norm_le (sinV (cRep c) x) (sinV (cRep c) u)
      have h2 := norm_sinV_sub_le (cRep c) x u
      have h3 : π * ‖x - u‖ ≤ π * r := mul_le_mul_of_nonneg_left h Real.pi_pos.le
      linarith
    have h2 : sinS (cRep c) x ≤ 2 * sinS (cRep c) u + 2 * π ^ 2 * r ^ 2 := by
      rw [← norm_sinV_sq, ← norm_sinV_sq]
      have h0 := norm_nonneg (sinV (cRep c) x)
      have h4 : ‖sinV (cRep c) x‖ ^ 2 ≤ (‖sinV (cRep c) u‖ + π * r) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
      nlinarith [sq_nonneg (‖sinV (cRep c) u‖ - π * r)]
    have hSu := sinS_nonneg (cRep c) u
    show 1 + A * sinS (cRep c) x ≤ K * (1 + A * sinS (cRep c) u)
    have h5 : A * sinS (cRep c) x ≤ A * (2 * sinS (cRep c) u + 2 * π ^ 2 * r ^ 2) :=
      mul_le_mul_of_nonneg_left h2 hA
    have e : A * (2 * sinS (cRep c) u + 2 * π ^ 2 * r ^ 2) =
        2 * (A * sinS (cRep c) u) + 2 * π ^ 2 * (A * r ^ 2) := by ring
    rw [e, hAr] at h5
    have h6 : 0 ≤ A * sinS (cRep c) u := mul_nonneg hA hSu
    have hπ2 : 1 ≤ 2 * π ^ 2 := by nlinarith [Real.pi_gt_three]
    have h7 := mul_le_mul_of_nonneg_right hπ2 h6
    simp only [K]
    linarith
  have hgu := gS_pos j c u
  have hgx0 := gS_pos j c x
  have hp : (0 : ℝ) ≤ (d : ℝ) / 4 := by positivity
  rw [HL_eq_gS, HL_eq_gS, Real.rpow_neg hgu.le, Real.rpow_neg hgx0.le, cCmp,
    ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hgx0 _),
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos hgu _)]
  calc gS j c x ^ ((d : ℝ) / 4) ≤ (K * gS j c u) ^ ((d : ℝ) / 4) :=
        Real.rpow_le_rpow hgx0.le hgx hp
    _ = gS j c u ^ ((d : ℝ) / 4) * K ^ ((d : ℝ) / 4) := by
        rw [Real.mul_rpow hK.le hgu.le, mul_comm]

/-- **Mean value for `h`**: `|h(x) - h(y)| ≤ C₁ (1+2π²)^{d/4} h(x) |x-y| / r` for `|x - y| ≤ r`. -/
theorem HL_sub_le (j : ℕ) (c : UnitAddTorus (Fin d)) {x y : E d}
    (h : ‖x - y‖ ≤ ((2 : ℝ) ^ j)⁻¹) :
    |HL d j c x - HL d j c y| ≤
      cOne d * cCmp d * HL d j c x / ((2 : ℝ) ^ j)⁻¹ * ‖x - y‖ := by
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have hr : 0 < r := by positivity
  have hb : ∀ u ∈ Metric.closedBall x r, ‖fderiv ℝ (HL d j c) u‖ ≤
      cOne d * cCmp d * HL d j c x / r := by
    intro u hu
    have hux : ‖x - u‖ ≤ r := by rw [Metric.mem_closedBall, dist_eq_norm] at hu; rwa [norm_sub_rev]
    have hR : r ≤ RX j c (torusProj d u) := r_le_RX j c _
    have h1 := norm_fderiv_HL_mul_RX_le j c u
    have h2 := HL_le_of_near j c hux
    rw [le_div_iff₀ hr]
    calc ‖fderiv ℝ (HL d j c) u‖ * r ≤ ‖fderiv ℝ (HL d j c) u‖ * RX j c (torusProj d u) :=
          mul_le_mul_of_nonneg_left hR (norm_nonneg _)
      _ ≤ cOne d * HL d j c u := h1
      _ ≤ cOne d * (cCmp d * HL d j c x) := mul_le_mul_of_nonneg_left h2 (cOne_nonneg d)
      _ = _ := by ring
  have hdiff : ∀ u ∈ Metric.closedBall x r, DifferentiableAt ℝ (HL d j c) u :=
    fun u _ => (hasFDerivAt_HL j c u).differentiableAt
  have hy : y ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h
  have := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hdiff hb
    (Metric.mem_closedBall_self hr.le) hy
  rw [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] at this
  exact this

/-- `F = h ∇h`. -/
noncomputable def FH (j : ℕ) (c : UnitAddTorus (Fin d)) (z : E d) : (E d) →L[ℝ] ℝ :=
  HL d j c z • fderiv ℝ (HL d j c) z

/-- **Mean value for `h∇h`**: `|F(x) - F(y)| ≤ (C₂ + C₁²) (1+2π²)^{d/2} h(x)² |x-y| / r²`
for `|x - y| ≤ r`. -/
theorem norm_FH_sub_le (j : ℕ) (c : UnitAddTorus (Fin d)) {x y : E d}
    (h : ‖x - y‖ ≤ ((2 : ℝ) ^ j)⁻¹) :
    ‖FH j c x - FH j c y‖ ≤
      (cTwo d + cOne d ^ 2) * (cCmp d * HL d j c x) ^ 2 / (((2 : ℝ) ^ j)⁻¹) ^ 2 * ‖x - y‖ := by
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have hr : 0 < r := by positivity
  have hF : ∀ u, HasFDerivAt (FH j c) (HL d j c u • fderiv ℝ (fderiv ℝ (HL d j c)) u +
      (fderiv ℝ (HL d j c) u).smulRight (fderiv ℝ (HL d j c) u)) u := fun u => by
    have h2 : HasFDerivAt (fderiv ℝ (HL d j c)) (fderiv ℝ (fderiv ℝ (HL d j c)) u) u := by
      rw [fderiv_fderiv_HL]; exact hasFDerivAt_fderivHL j c u
    have h1 : HasFDerivAt (HL d j c) (fderiv ℝ (HL d j c) u) u :=
      (hasFDerivAt_HL j c u).differentiableAt.hasFDerivAt
    exact h1.fun_smul h2
  have hb : ∀ u ∈ Metric.closedBall x r, ‖fderiv ℝ (FH j c) u‖ ≤
      (cTwo d + cOne d ^ 2) * (cCmp d * HL d j c x) ^ 2 / r ^ 2 := by
    intro u hu
    have hux : ‖x - u‖ ≤ r := by rw [Metric.mem_closedBall, dist_eq_norm] at hu; rwa [norm_sub_rev]
    have hR : r ≤ RX j c (torusProj d u) := r_le_RX j c _
    have hHu := HL_nonneg j c u
    have hcmp := HL_le_of_near j c hux
    have h1 := norm_fderiv_HL_mul_RX_le j c u
    have h2 := norm_fderiv2_HL_mul_RX_sq_le j c u
    have hD1 : ‖fderiv ℝ (HL d j c) u‖ * r ≤ cOne d * HL d j c u :=
      (mul_le_mul_of_nonneg_left hR (norm_nonneg _)).trans h1
    have hD2 : ‖fderiv ℝ (fderiv ℝ (HL d j c)) u‖ * r ^ 2 ≤ cTwo d * HL d j c u :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hR 2)
        (norm_nonneg (fderiv ℝ (fderiv ℝ (HL d j c)) u))).trans h2
    rw [(hF u).fderiv, le_div_iff₀ (by positivity)]
    have htri : ‖HL d j c u • fderiv ℝ (fderiv ℝ (HL d j c)) u +
        (fderiv ℝ (HL d j c) u).smulRight (fderiv ℝ (HL d j c) u)‖ ≤
        HL d j c u * ‖fderiv ℝ (fderiv ℝ (HL d j c)) u‖ +
          ‖fderiv ℝ (HL d j c) u‖ * ‖fderiv ℝ (HL d j c) u‖ := by
      refine le_trans (norm_add_le (HL d j c u • fderiv ℝ (fderiv ℝ (HL d j c)) u)
        ((fderiv ℝ (HL d j c) u).smulRight (fderiv ℝ (HL d j c) u))) (add_le_add ?_ ?_)
      · refine (norm_smul_bilin_le (HL d j c u) (fderiv ℝ (fderiv ℝ (HL d j c)) u)).trans
          (le_of_eq ?_)
        rw [abs_of_nonneg hHu]
      · rw [ContinuousLinearMap.norm_smulRight_apply]
    have hD1' : (‖fderiv ℝ (HL d j c) u‖ * r) ^ 2 ≤ (cOne d * HL d j c u) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hD1 2
    have hHH : HL d j c u ^ 2 ≤ (cCmp d * HL d j c x) ^ 2 := pow_le_pow_left₀ hHu hcmp 2
    calc ‖HL d j c u • fderiv ℝ (fderiv ℝ (HL d j c)) u +
          (fderiv ℝ (HL d j c) u).smulRight (fderiv ℝ (HL d j c) u)‖ * r ^ 2 ≤
        (HL d j c u * ‖fderiv ℝ (fderiv ℝ (HL d j c)) u‖ +
          ‖fderiv ℝ (HL d j c) u‖ * ‖fderiv ℝ (HL d j c) u‖) * r ^ 2 :=
          mul_le_mul_of_nonneg_right htri (by positivity)
      _ = HL d j c u * (‖fderiv ℝ (fderiv ℝ (HL d j c)) u‖ * r ^ 2) +
          (‖fderiv ℝ (HL d j c) u‖ * r) ^ 2 := by ring
      _ ≤ HL d j c u * (cTwo d * HL d j c u) + (cOne d * HL d j c u) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hD2 hHu) hD1'
      _ = (cTwo d + cOne d ^ 2) * HL d j c u ^ 2 := by ring
      _ ≤ (cTwo d + cOne d ^ 2) * (cCmp d * HL d j c x) ^ 2 :=
          mul_le_mul_of_nonneg_left hHH (by have := cTwo_nonneg d; positivity)
  have hdiff : ∀ u ∈ Metric.closedBall x r, DifferentiableAt ℝ (FH j c) u :=
    fun u _ => (hF u).differentiableAt
  have hy : y ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h
  have := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hdiff hb
    (Metric.mem_closedBall_self hr.le) hy
  rw [norm_sub_rev (FH j c y), norm_sub_rev y] at this
  exact this

end RieszPoincare.Providers.SmoothCase.MPCloseCut
