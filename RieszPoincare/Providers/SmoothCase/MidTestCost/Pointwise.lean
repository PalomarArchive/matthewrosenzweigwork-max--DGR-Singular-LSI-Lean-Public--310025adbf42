module

public import RieszPoincare.Providers.SmoothCase.MidTestCost.Weight
public import RieszPoincare.Providers.SmoothCase.MidTestCost.Trace
public import RieszPoincare.Providers.SmoothCase.MiddleCore.ShellSum

@[expose] public section

set_option autoImplicit false

/-!
# Pointwise test-derivative bounds (source L1263–L1292)

* `commonDeriv_hQ` — `D_v h_Q = √w̃_Q (D_v f + (f/2) D_v log w̃_Q)` for every spatial field `v`,
  with `∇ log w̃_Q` carrying the block bound of `eq:weight` (`logwS_BB`).
* profile facts: `χ ≤ 1`, `R_x χ ≤ 2^d r`, `R_x² χ ≤ 2^d r²`, hence for the `eq:V` field
  `|V| ≤ C r` and `|V|² ≤ C r² χ`.
* `alg_first`, `alg_family`, `sum_sq_D_le` — the scalar inequalities used to sum the costs
  against `w̃_Q = e^{-L̃} p_Q` (`L̃ e^{-L̃} ≤ 1`, `L̃² e^{-L̃} ≤ 2`).
-/

open Finset Real MeasureTheory
open scoped ContDiff

namespace RieszPoincare.Providers.SmoothCase.MidTestCost

open RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Middle
  RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.TorusIBP
  RieszPoincare.Providers.TorusKernel RieszPoincare.Providers.TorusPair RieszPoincareDraft

variable {d N : ℕ}

/-! ### Derivative of the test `h_Q = f √w̃_Q` -/

lemma sqrt_eq_exp_half_log {w : ℝ} (hw : 0 < w) : √w = Real.exp ((1 / 2) * Real.log w) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hw, mul_comm]

lemma labelProj_commonField (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Configuration d N) (l : Fin N) : labelProj d N l (commonField v X) = v (X l) := by
  ext a; rfl

lemma norm_commonField_sq (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Configuration d N) : ‖commonField v X‖ ^ 2 = ∑ l, ‖v (X l)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma abs_commonDeriv_le (v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : Configuration d N → ℝ) (X : Configuration d N) :
    |commonDeriv v F X| ≤ ‖CoordinateGradient F X‖ * ‖commonField v X‖ :=
  abs_real_inner_le_norm _ _

/-- `D_v h_Q = √w̃_Q (D_v f + (f/2) G'(v))` with `G' = ∇ log w̃_Q` obeying `eq:weight`. -/
theorem commonDeriv_hQ {u : ℝ} (hu : 0 ≤ u) (hN : 1 ≤ N) (j : ℕ) (κ : Fin d → ℤ)
    {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) (X : Configuration d N) :
    ∃ G' : LiftSpace d N →L[ℝ] ℝ,
      BB G' (3 * K1 d u * (1 + (j : ℝ)) ^ 3 * LxS d u j X * 2 ^ j) ∧
      ∀ v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d),
        commonDeriv v (hQ d u j κ f) X =
          √(wS d u j X κ) * (commonDeriv v f X + f X / 2 * G' (commonField v X)) := by
  set y := configRep d N X
  obtain ⟨G', hG, hBB⟩ := logwS_BB hu hN j κ y
  rw [lift_configRep] at hBB
  refine ⟨G', hBB, fun v => ?_⟩
  have hfc : ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) := hf
  have hfd : HasFDerivAt (fun y => f (ConfigurationLift d N y))
      (fderiv ℝ (fun y => f (ConfigurationLift d N y)) y) y :=
    (hfc.differentiable (by simp) y).hasFDerivAt
  have hE := (hG.const_mul (1 / 2 : ℝ)).exp
  have hH := hfd.fun_mul hE
  have hfun : (fun y => hQ d u j κ f (ConfigurationLift d N y)) = fun y =>
      f (ConfigurationLift d N y) *
        Real.exp ((1 / 2) * Real.log (wS d u j (ConfigurationLift d N y) κ)) := by
    funext y
    unfold hQ
    rw [sqrt_eq_exp_half_log (wS_pos u j _ κ)]
  unfold commonDeriv
  rw [inner_coordinateGradient, inner_coordinateGradient, hfun, hH.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, y,
    lift_configRep]
  rw [← sqrt_eq_exp_half_log (wS_pos u j X κ)]
  ring

/-! ### Profile facts -/

lemma chiP_nonneg (j : ℕ) (c x : UnitAddTorus (Fin d)) : 0 ≤ chiP d j c x := sq_nonneg _

lemma chiP_le_one (j : ℕ) (c x : UnitAddTorus (Fin d)) : chiP d j c x ≤ 1 := by
  unfold chiP profH
  have hb : 1 ≤ 1 + ((2 : ℝ) ^ j) ^ 2 * ∑ a, Real.sin (π * ‖x a - c a‖) ^ 2 := by
    have : 0 ≤ ((2 : ℝ) ^ j) ^ 2 * ∑ a, Real.sin (π * ‖x a - c a‖) ^ 2 :=
      mul_nonneg (by positivity) (sum_nonneg fun a _ => sq_nonneg _)
    linarith
  have h1 := Real.rpow_le_one_of_one_le_of_nonpos hb
    (show -((d : ℝ) / 4) ≤ 0 by have : (0 : ℝ) ≤ d := d.cast_nonneg; linarith)
  have h0 := Real.rpow_nonneg (le_trans zero_le_one hb) (-((d : ℝ) / 4))
  exact pow_le_one₀ h0 h1

lemma ratio_props (j : ℕ) (c x : UnitAddTorus (Fin d)) :
    0 ≤ ((2 : ℝ) ^ j)⁻¹ / RX j c x ∧ ((2 : ℝ) ^ j)⁻¹ / RX j c x ≤ 1 ∧ 0 < RX j c x := by
  have hr : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
  have hR := r_le_RX j c x
  have hR0 : 0 < RX j c x := lt_of_lt_of_le hr hR
  exact ⟨div_nonneg hr.le hR0.le, (div_le_one hR0).2 hR, hR0⟩

lemma RX_mul_chiP_le (hd : 1 ≤ d) (j : ℕ) (c x : UnitAddTorus (Fin d)) :
    RX j c x * chiP d j c x ≤ 2 ^ d * ((2 : ℝ) ^ j)⁻¹ := by
  obtain ⟨h0, h1, hR0⟩ := ratio_props j c x
  have hpow : (((2 : ℝ) ^ j)⁻¹ / RX j c x) ^ d ≤ ((2 : ℝ) ^ j)⁻¹ / RX j c x :=
    pow_le_of_le_one h0 h1 (by omega)
  calc RX j c x * chiP d j c x ≤ RX j c x * (2 ^ d * (((2 : ℝ) ^ j)⁻¹ / RX j c x) ^ d) :=
        mul_le_mul_of_nonneg_left (chiP_le j c x) hR0.le
    _ ≤ RX j c x * (2 ^ d * (((2 : ℝ) ^ j)⁻¹ / RX j c x)) := by gcongr
    _ = _ := by field_simp

lemma RX_sq_mul_chiP_le (hd : 2 ≤ d) (j : ℕ) (c x : UnitAddTorus (Fin d)) :
    RX j c x ^ 2 * chiP d j c x ≤ 2 ^ d * (((2 : ℝ) ^ j)⁻¹) ^ 2 := by
  obtain ⟨h0, h1, hR0⟩ := ratio_props j c x
  have hpow : (((2 : ℝ) ^ j)⁻¹ / RX j c x) ^ d ≤ (((2 : ℝ) ^ j)⁻¹ / RX j c x) ^ 2 :=
    pow_le_pow_of_le_one h0 h1 hd
  calc RX j c x ^ 2 * chiP d j c x ≤ RX j c x ^ 2 * (2 ^ d * (((2 : ℝ) ^ j)⁻¹ / RX j c x) ^ d) :=
        mul_le_mul_of_nonneg_left (chiP_le j c x) (sq_nonneg _)
    _ ≤ RX j c x ^ 2 * (2 ^ d * (((2 : ℝ) ^ j)⁻¹ / RX j c x) ^ 2) := by gcongr
    _ = _ := by field_simp

lemma norm_V_le (hd : 1 ≤ d) {j : ℕ} {κ : Fin d → ℤ} {CV : ℝ} (hCV : 0 ≤ CV)
    {V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)} (hV : VProps d j κ CV V)
    (x : UnitAddTorus (Fin d)) : ‖V x‖ ≤ CV * 2 ^ d * ((2 : ℝ) ^ j)⁻¹ := by
  calc ‖V x‖ ≤ CV * RX j (cellCenter d j κ) x * chiP d j (cellCenter d j κ) x := hV.2.2.1 x
    _ = CV * (RX j (cellCenter d j κ) x * chiP d j (cellCenter d j κ) x) := by ring
    _ ≤ CV * (2 ^ d * ((2 : ℝ) ^ j)⁻¹) :=
        mul_le_mul_of_nonneg_left (RX_mul_chiP_le hd j _ x) hCV
    _ = _ := by ring

lemma norm_V_sq_le (hd : 2 ≤ d) {j : ℕ} {κ : Fin d → ℤ} {CV : ℝ} (hCV : 0 ≤ CV)
    {V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)} (hV : VProps d j κ CV V)
    (x : UnitAddTorus (Fin d)) :
    ‖V x‖ ^ 2 ≤ CV ^ 2 * 2 ^ d * (((2 : ℝ) ^ j)⁻¹) ^ 2 * chiP d j (cellCenter d j κ) x := by
  set χ := chiP d j (cellCenter d j κ) x
  set R := RX j (cellCenter d j κ) x
  have hχ0 : 0 ≤ χ := chiP_nonneg _ _ _
  have hχ1 : χ ≤ 1 := chiP_le_one _ _ _
  have hR0 : 0 < R := (ratio_props j (cellCenter d j κ) x).2.2
  have h1 : ‖V x‖ ≤ CV * R * χ := hV.2.2.1 x
  have h2 : ‖V x‖ ^ 2 ≤ (CV * R * χ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : R ^ 2 * χ ≤ 2 ^ d * (((2 : ℝ) ^ j)⁻¹) ^ 2 := RX_sq_mul_chiP_le hd j _ x
  calc ‖V x‖ ^ 2 ≤ (CV * R * χ) ^ 2 := h2
    _ = CV ^ 2 * (R ^ 2 * χ) * χ := by ring
    _ ≤ CV ^ 2 * (2 ^ d * (((2 : ℝ) ^ j)⁻¹) ^ 2) * χ := by gcongr
    _ = _ := by ring

/-! ### `e^{-x}` bounds -/

lemma mul_exp_neg_le_one {x : ℝ} (_hx : 0 ≤ x) : Real.exp (-x) * x ≤ 1 := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc Real.exp (-x) * x ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

lemma sq_mul_exp_neg_le_two {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) * x ^ 2 ≤ 2 := by
  have h1 : x ^ 2 ≤ 2 * Real.exp x := by
    have := Real.quadratic_le_exp_of_nonneg hx; nlinarith
  calc Real.exp (-x) * x ^ 2 ≤ Real.exp (-x) * (2 * Real.exp x) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 2 := by rw [mul_left_comm, ← Real.exp_add]; simp

/-! ### Scalar inequalities -/

lemma alg_first {f g e w p E Lt L a b nW r m J3 KW Kb : ℝ} (hew : e ^ 2 = w) (hw : w = E * p)
    (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hELt : E * Lt ≤ 1) (hLLt : L ≤ Lt) (hp : 0 ≤ p) (hg : 0 ≤ g)
    (ha : |a| ≤ g * nW) (hnW : nW ^ 2 ≤ KW * r ^ 2 * L * m) (hb : |b| ≤ Kb * J3 * Lt)
    (hJ : 1 ≤ J3) (hKW : 0 ≤ KW) (hKb0 : 0 ≤ Kb) (hm : 0 ≤ m) :
    |f * e * (e * (a + f / 2 * b))| ≤
      p * (KW / 2 * (r ^ 2 * m * g ^ 2) + (1 / 2 + Kb / 2) * (J3 * f ^ 2)) := by
  have h1 : |f * e * (e * (a + f / 2 * b))| = w * |f * a + f ^ 2 / 2 * b| := by
    rw [show f * e * (e * (a + f / 2 * b)) = e ^ 2 * (f * a + f ^ 2 / 2 * b) by ring, abs_mul,
      abs_of_nonneg (sq_nonneg e), hew]
  have h2 : |f * a + f ^ 2 / 2 * b| ≤ |f| * |a| + f ^ 2 / 2 * |b| := by
    calc _ ≤ |f * a| + |f ^ 2 / 2 * b| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ f ^ 2 / 2)]
  have h3 : |f| * |a| ≤ (f ^ 2 + g ^ 2 * (KW * r ^ 2 * L * m)) / 2 := by
    have h4 : |f| * |a| ≤ |f| * (g * nW) := mul_le_mul_of_nonneg_left ha (abs_nonneg f)
    have h5 : 2 * |f| * (g * nW) ≤ |f| ^ 2 + (g * nW) ^ 2 := two_mul_le_add_sq _ _
    have h6 : (g * nW) ^ 2 ≤ g ^ 2 * (KW * r ^ 2 * L * m) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hnW (sq_nonneg g)
    rw [sq_abs] at h5
    linarith
  have h7 : f ^ 2 / 2 * |b| ≤ f ^ 2 / 2 * (Kb * J3 * Lt) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have hw0 : 0 ≤ w := by rw [← hew]; positivity
  have hEL : E * L ≤ 1 := (mul_le_mul_of_nonneg_left hLLt hE0).trans hELt
  have hKb : f ^ 2 / 2 * (Kb * J3 * Lt) * E = Kb / 2 * (J3 * f ^ 2) * (E * Lt) := by ring
  have hf2 : f ^ 2 ≤ J3 * f ^ 2 := le_mul_of_one_le_left (sq_nonneg f) hJ
  have hA : 0 ≤ KW / 2 * (r ^ 2 * m * g ^ 2) := by positivity
  calc |f * e * (e * (a + f / 2 * b))| = w * |f * a + f ^ 2 / 2 * b| := h1
    _ ≤ w * ((f ^ 2 + g ^ 2 * (KW * r ^ 2 * L * m)) / 2 + f ^ 2 / 2 * (Kb * J3 * Lt)) :=
        mul_le_mul_of_nonneg_left (by linarith) hw0
    _ = p * (E * (f ^ 2 / 2) + KW / 2 * (r ^ 2 * m * g ^ 2) * (E * L) +
          f ^ 2 / 2 * (Kb * J3 * Lt) * E) := by rw [hw]; ring
    _ ≤ p * (1 * (f ^ 2 / 2) + KW / 2 * (r ^ 2 * m * g ^ 2) * 1 +
          f ^ 2 / 2 * (Kb * J3 * Lt) * E) := by gcongr
    _ = p * (f ^ 2 / 2 + KW / 2 * (r ^ 2 * m * g ^ 2) + Kb / 2 * (J3 * f ^ 2) * (E * Lt)) := by
        rw [hKb]; ring
    _ ≤ p * (f ^ 2 / 2 + KW / 2 * (r ^ 2 * m * g ^ 2) + Kb / 2 * (J3 * f ^ 2) * 1) := by
        gcongr
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hp
        linarith

lemma sum_sq_D_le {ι : Type*} (S : Finset ι) (a b : ι → ℝ) {e w f : ℝ} (hew : e ^ 2 = w) :
    ∑ v ∈ S, (e * (a v + f / 2 * b v)) ^ 2 ≤
      w * (2 * ∑ v ∈ S, a v ^ 2 + f ^ 2 / 2 * ∑ v ∈ S, b v ^ 2) := by
  have hw0 : 0 ≤ w := by rw [← hew]; positivity
  calc ∑ v ∈ S, (e * (a v + f / 2 * b v)) ^ 2
      ≤ ∑ v ∈ S, w * (2 * a v ^ 2 + f ^ 2 / 2 * b v ^ 2) := by
        refine sum_le_sum fun v _ => ?_
        rw [mul_pow, hew]
        refine mul_le_mul_of_nonneg_left ?_ hw0
        nlinarith [sq_nonneg (a v - f / 2 * b v)]
    _ = ∑ v ∈ S, ((w * 2) * a v ^ 2 + (w * (f ^ 2 / 2)) * b v ^ 2) :=
        sum_congr rfl fun v _ => by ring
    _ = (w * 2) * ∑ v ∈ S, a v ^ 2 + (w * (f ^ 2 / 2)) * ∑ v ∈ S, b v ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ = _ := by ring

lemma alg_family {SA SB w p E Lt L f g r ρ c m J3 q Ctr Csh Kb : ℝ} (hw : w = E * p)
    (hE0 : 0 ≤ E) (hEL : E * L ≤ 1) (hELt2 : E * Lt ^ 2 ≤ 2) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hSA : SA ≤ g ^ 2 * (Ctr * ρ * (Csh * L * m)))
    (hSB : SB ≤ (Kb * J3 * Lt * q) ^ 2 * (Ctr * ρ))
    (hcρ : c * ρ = r ^ 2) (hrq : r * q = 1) (hCtr : 0 ≤ Ctr) (hCsh : 0 ≤ Csh) (hm : 0 ≤ m) :
    c * (w * (2 * SA + f ^ 2 / 2 * SB)) ≤
      p * (2 * Ctr * Csh * (r ^ 2 * m * g ^ 2) + Kb ^ 2 * Ctr * (J3 ^ 2 * f ^ 2)) := by
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have t1 : c * (w * (2 * SA)) ≤ 2 * Ctr * Csh * (r ^ 2 * m * g ^ 2) * (p * (E * L)) := by
    calc c * (w * (2 * SA)) ≤ c * (w * (2 * (g ^ 2 * (Ctr * ρ * (Csh * L * m))))) := by
          gcongr
      _ = 2 * Ctr * Csh * (r ^ 2 * m * g ^ 2) * (p * (E * L)) := by
          rw [hw, ← hcρ]; ring
  have t2 : c * (w * (f ^ 2 / 2 * SB)) ≤
      Kb ^ 2 * Ctr * (J3 ^ 2 * f ^ 2) * (p * (E * Lt ^ 2) / 2) := by
    calc c * (w * (f ^ 2 / 2 * SB)) ≤
          c * (w * (f ^ 2 / 2 * ((Kb * J3 * Lt * q) ^ 2 * (Ctr * ρ)))) := by gcongr
      _ = Kb ^ 2 * Ctr * (J3 ^ 2 * f ^ 2) * (p * (E * Lt ^ 2) / 2) * (c * ρ * q ^ 2) := by
          rw [hw]; ring
      _ = Kb ^ 2 * Ctr * (J3 ^ 2 * f ^ 2) * (p * (E * Lt ^ 2) / 2) := by
          rw [hcρ, show r ^ 2 * q ^ 2 = (r * q) ^ 2 by ring, hrq, one_pow, mul_one]
  have hA : 0 ≤ 2 * Ctr * Csh * (r ^ 2 * m * g ^ 2) := by positivity
  have hB : 0 ≤ Kb ^ 2 * Ctr * (J3 ^ 2 * f ^ 2) := by positivity
  have u1 : p * (E * L) ≤ p := by nlinarith
  have u2 : p * (E * Lt ^ 2) / 2 ≤ p := by nlinarith
  calc c * (w * (2 * SA + f ^ 2 / 2 * SB)) =
        c * (w * (2 * SA)) + c * (w * (f ^ 2 / 2 * SB)) := by ring
    _ ≤ 2 * Ctr * Csh * (r ^ 2 * m * g ^ 2) * (p * (E * L)) +
        Kb ^ 2 * Ctr * (J3 ^ 2 * f ^ 2) * (p * (E * Lt ^ 2) / 2) := add_le_add t1 t2
    _ ≤ 2 * Ctr * Csh * (r ^ 2 * m * g ^ 2) * p + Kb ^ 2 * Ctr * (J3 ^ 2 * f ^ 2) * p := by
        gcongr
    _ = _ := by ring

end RieszPoincare.Providers.SmoothCase.MidTestCost
