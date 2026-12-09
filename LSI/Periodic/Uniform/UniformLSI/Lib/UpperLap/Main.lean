module

public import Mathlib
public import UniformLSI.Frozen.LabeledGradient
public import UniformLSI.Lib.GroundState.Defs
public import UniformLSI.Lib.GroundState.Identity
public import UniformLSI.Lib.Sobolev.Config
public import UniformLSI.Lib.Poincare.Config
public import UniformLSI.Lib.UpperLap.Cutoff
public import UniformLSI.Lib.UpperLap.Grad
public import UniformLSI.Lib.UpperLap.Lift
public import UniformLSI.Lib.UpperLap.Pointwise

/-!
# An upper Laplacian bound gives a uniform Poincaré coefficient on the torus

For `V ≥ 0` smooth on `(𝕋^d)^N` with `m(V) ≤ K` and `covLap V ≤ L`, the law
`ν = Z⁻¹ e^{-V} m^{⊗N}` (`torusGroundRef V`) satisfies `Var_ν(f) ≤ C ν(|∇f|²)` with `C` depending
only on `d, N, K, L`.

The source's Lipschitz cutoffs `(1 - V/T)_+` and the clipping at `±R` are replaced by the smooth
`upCut (V/T)` and `upClip R`, and the test `T - min(V,T)` by `T e^{-V/T}` (`Lib.UpperLap.Grad`),
so the unweighted Poincaré inequality and periodic integration by parts are applied to smooth
tests only.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace UniformLSI.Lib.UpperLap

open UniformLSI UniformLSI.Lib.GroundState

variable {d N : ℕ}

theorem torusGroundZ_le_one {V : Config d N → ℝ} (hV : IsSmoothTest V) (hV0 : ∀ X, 0 ≤ V X) :
    torusGroundZ V ≤ 1 := by
  unfold torusGroundZ
  calc ∫ X, Real.exp (-V X) ∂configHaar d N ≤ ∫ _X, (1 : ℝ) ∂configHaar d N :=
        integral_mono (integrable_exp_neg hV) (integrable_const 1) fun X =>
          Real.exp_le_one_iff.2 (neg_nonpos.2 (hV0 X))
    _ = 1 := by simp

theorem integrable_of_isSmoothTest {V : Config d N → ℝ} (hV : IsSmoothTest V) :
    Integrable V (configHaar d N) := by
  obtain ⟨C, hC⟩ := exists_bound_of_isSmoothTest hV
  exact integrable_of_bound (measurable_of_isSmoothTest hV) hC

/-- Markov lower bound `Z ≥ e^{-2K}/2`. -/
theorem torusGroundZ_ge {V : Config d N → ℝ} (hV : IsSmoothTest V) (hV0 : ∀ X, 0 ≤ V X)
    {K : ℝ} (hK : 0 < K) (hVK : ∫ X, V X ∂configHaar d N ≤ K) :
    Real.exp (-(2 * K)) / 2 ≤ torusGroundZ V := by
  have hVi := integrable_of_isSmoothTest hV
  have he := Real.exp_pos (-(2 * K))
  have hpt : ∀ X, Real.exp (-(2 * K)) * (1 - V X / (2 * K)) ≤ Real.exp (-V X) := by
    intro X
    by_cases h : V X ≤ 2 * K
    · have h1 : 1 - V X / (2 * K) ≤ 1 := by
        have : 0 ≤ V X / (2 * K) := div_nonneg (hV0 X) (by linarith)
        linarith
      have h2 : Real.exp (-(2 * K)) ≤ Real.exp (-V X) := Real.exp_le_exp.2 (by linarith)
      nlinarith
    · push Not at h
      have h1 : 1 - V X / (2 * K) < 0 := by
        have : 1 < V X / (2 * K) := by rw [lt_div_iff₀ (by linarith)]; linarith
        linarith
      have := Real.exp_pos (-V X)
      nlinarith
  have hI : Integrable (fun X => Real.exp (-(2 * K)) * (1 - V X / (2 * K))) (configHaar d N) :=
    ((integrable_const 1).sub (hVi.div_const _)).const_mul _
  have h := integral_mono hI (integrable_exp_neg hV) hpt
  rw [integral_const_mul, integral_sub (integrable_const 1) (hVi.div_const _), integral_const,
    integral_div] at h
  simp only [probReal_univ, smul_eq_mul, one_mul] at h
  have h3 : (∫ X, V X ∂configHaar d N) / (2 * K) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  unfold torusGroundZ
  nlinarith

/-- `w (a - e)² ≤ 3 w (a - b)² + 3 w (b - c)² + 3 w (c - e)²`, integrated. -/
theorem integral_weighted_split_three_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w a b c : α → ℝ} {e : ℝ} (hw : ∀ x, 0 ≤ w x)
    (h0 : Integrable (fun x => w x * (a x - e) ^ 2) μ)
    (h1 : Integrable (fun x => w x * (a x - b x) ^ 2) μ)
    (h2 : Integrable (fun x => w x * (b x - c x) ^ 2) μ)
    (h3 : Integrable (fun x => w x * (c x - e) ^ 2) μ) :
    ∫ x, w x * (a x - e) ^ 2 ∂μ ≤
      3 * ∫ x, w x * (a x - b x) ^ 2 ∂μ + 3 * ∫ x, w x * (b x - c x) ^ 2 ∂μ +
        3 * ∫ x, w x * (c x - e) ^ 2 ∂μ := by
  have K1 : Integrable (fun x => 3 * (w x * (a x - b x) ^ 2)) μ := h1.const_mul 3
  have K2 : Integrable (fun x => 3 * (w x * (b x - c x) ^ 2)) μ := h2.const_mul 3
  have K3 : Integrable (fun x => 3 * (w x * (c x - e) ^ 2)) μ := h3.const_mul 3
  have K12 : Integrable (fun x => 3 * (w x * (a x - b x) ^ 2) + 3 * (w x * (b x - c x) ^ 2)) μ :=
    K1.add K2
  have K123 : Integrable (fun x => 3 * (w x * (a x - b x) ^ 2) + 3 * (w x * (b x - c x) ^ 2) +
      3 * (w x * (c x - e) ^ 2)) μ := K12.add K3
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add K1 K2, ← integral_add K12 K3]
  refine integral_mono h0 K123 fun x => ?_
  have key : (a x - e) ^ 2 ≤ 3 * (a x - b x) ^ 2 + 3 * (b x - c x) ^ 2 + 3 * (c x - e) ^ 2 := by
    nlinarith [sq_nonneg (a x - b x - (b x - c x)), sq_nonneg (a x - b x - (c x - e)),
      sq_nonneg (b x - c x - (c x - e))]
  calc w x * (a x - e) ^ 2
      ≤ w x * (3 * (a x - b x) ^ 2 + 3 * (b x - c x) ^ 2 + 3 * (c x - e) ^ 2) :=
        mul_le_mul_of_nonneg_left key (hw x)
    _ = 3 * (w x * (a x - b x) ^ 2) + 3 * (w x * (b x - c x) ^ 2) +
        3 * (w x * (c x - e) ^ 2) := by ring

/-- If `∫ w = 1`, `∫ w g = 0` and `∫ w g² = 1`, then `∫ w (g - c)² ≥ 1` for every constant `c`. -/
theorem one_le_integral_weighted_sub_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w g : α → ℝ} (c : ℝ) (Iw2 : Integrable (fun x => w x * g x ^ 2) μ)
    (Iw1 : Integrable (fun x => w x * g x) μ) (Iw0 : Integrable w μ)
    (hwg2 : ∫ x, w x * g x ^ 2 ∂μ = 1) (hwg : ∫ x, w x * g x ∂μ = 0) (hw1 : ∫ x, w x ∂μ = 1) :
    1 ≤ ∫ x, w x * (g x - c) ^ 2 ∂μ := by
  have J1 : Integrable (fun x => 2 * c * (w x * g x)) μ := Iw1.const_mul _
  have J0 : Integrable (fun x => c ^ 2 * w x) μ := Iw0.const_mul _
  have J21 : Integrable (fun x => w x * g x ^ 2 - 2 * c * (w x * g x)) μ := Iw2.sub J1
  have e : ∀ x, w x * (g x - c) ^ 2 = w x * g x ^ 2 - 2 * c * (w x * g x) + c ^ 2 * w x :=
    fun x => by ring
  simp_rw [e]
  rw [integral_add J21 J0, integral_sub Iw2 J1, integral_const_mul, integral_const_mul, hwg2,
    hwg, hw1]
  have := sq_nonneg c
  linarith

/-- Density `e^{-V}/Z` of `torusGroundRef V` with respect to `configHaar`. -/
noncomputable def upW (V : Config d N → ℝ) (X : Config d N) : ℝ :=
  Real.exp (-V X) / torusGroundZ V

theorem upW_pos {V : Config d N → ℝ} (hV : IsSmoothTest V) (X : Config d N) : 0 < upW V X :=
  div_pos (Real.exp_pos _) (torusGroundZ_pos hV)

theorem exp_neg_le_upW {V : Config d N → ℝ} (hV : IsSmoothTest V) (hV0 : ∀ X, 0 ≤ V X)
    (X : Config d N) : Real.exp (-V X) ≤ upW V X :=
  le_div_self (Real.exp_pos _).le (torusGroundZ_pos hV) (torusGroundZ_le_one hV hV0)

theorem upW_le {V : Config d N → ℝ} (hV : IsSmoothTest V) (hV0 : ∀ X, 0 ≤ V X) {K : ℝ}
    (hK : 0 < K) (hVK : ∫ X, V X ∂configHaar d N ≤ K) (X : Config d N) :
    upW V X ≤ 2 * Real.exp (2 * K) := by
  have hZ0 := torusGroundZ_pos hV
  have hZK := torusGroundZ_ge hV hV0 hK hVK
  have h1 : upW V X ≤ 1 / torusGroundZ V :=
    div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 (neg_nonpos.2 (hV0 X))) hZ0.le
  have h2 : 1 / torusGroundZ V ≤ 2 * Real.exp (2 * K) := by
    rw [div_le_iff₀ hZ0]
    have h3 : Real.exp (-(2 * K)) * Real.exp (2 * K) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (2 * K)]
  linarith

theorem liftCont_upW {V : Config d N → ℝ} (hV : IsSmoothTest V) : LiftCont (upW V) :=
  show LiftCont (fun X => Real.exp (-V X) / torusGroundZ V) from
    (liftCont_of_isSmoothTest hV).comp (Φ := fun t => Real.exp (-t) / torusGroundZ V)
      (by fun_prop)

theorem integral_torusGroundRef_eq_upW {V : Config d N → ℝ} (hV : IsSmoothTest V)
    (F : Config d N → ℝ) :
    ∫ X, F X ∂torusGroundRef V = ∫ X, upW V X * F X ∂configHaar d N :=
  integral_torusGroundRef hV F

theorem integral_upW {V : Config d N → ℝ} (hV : IsSmoothTest V) :
    ∫ X, upW V X ∂configHaar d N = 1 := by
  have hνP := torusGroundRef_isProbability hV
  have h := integral_torusGroundRef_eq_upW hV (fun _ => 1)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  exact h.symm

/-- (2.8) with `ν g² = 1`: `m |∇ψ|² ≤ ν |∇g|² + L/2`. -/
theorem psi_grad_estimate {V g : Config d N → ℝ} (hV : IsSmoothTest V) (hg : IsSmoothTest g)
    {L : ℝ} (hVL : ∀ X, covLap V X ≤ L) (hν1 : ∫ X, g X ^ 2 ∂torusGroundRef V = 1) :
    ∫ X, ‖covGrad (torusGroundPsi V g) X‖ ^ 2 ∂configHaar d N ≤
      ∫ X, ‖labeledGradient g hg X‖ ^ 2 ∂torusGroundRef V + L / 2 := by
  set ψ := torusGroundPsi V g with hψdef
  have hψ : IsSmoothTest ψ := isSmoothTest_torusGroundPsi hV hg
  have lψ := liftCont_of_isSmoothTest hψ
  have lψG := liftCont_norm_covGrad hψ
  have lGV := liftCont_norm_covGrad hV
  have hsrc := torus_ground_source hV hg hVL
  rw [hν1, mul_one] at hsrc
  have hIsrc : Integrable (fun X => ‖covGrad ψ X‖ ^ 2
      + 1 / 4 * ‖covGrad V X‖ ^ 2 * ψ X ^ 2
      + 1 / 2 * (L - covLap V X) * ψ X ^ 2) (configHaar d N) :=
    (((lψG.pow 2).add (((LiftCont.const (1 / 4)).mul (lGV.pow 2)).mul (lψ.pow 2))).add
      (((LiftCont.const (1 / 2)).mul ((LiftCont.const L).sub (liftCont_covLap hV))).mul
        (lψ.pow 2))).integrable
  rw [← hsrc]
  refine integral_mono (lψG.pow 2).integrable hIsrc fun X => ?_
  have h1 : 0 ≤ 1 / 4 * ‖covGrad V X‖ ^ 2 * ψ X ^ 2 := by positivity
  have h2 : 0 ≤ 1 / 2 * (L - covLap V X) * ψ X ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith [hVL X])) (sq_nonneg _)
  simp only
  linarith

/-- Integrated clipping tail (eq:common-clipping-tail), before the choice of `s` and `R`. -/
theorem tail_estimate {V g : Config d N → ℝ} (hV : IsSmoothTest V) (hV0 : ∀ X, 0 ≤ V X)
    (hg : IsSmoothTest g) (hν1 : ∫ X, g X ^ 2 ∂torusGroundRef V = 1) {p s R : ℝ} (hp : 2 < p)
    (hs : 0 < s) (hR : 1 < R) :
    ∫ X, upW V X * (g X - upClip R (g X)) ^ 2 ∂configHaar d N ≤
      (∫ X, |torusGroundPsi V g X| ^ p ∂configHaar d N) / s ^ (p - 2) +
        s ^ 2 * (∫ X, V X ∂configHaar d N) / Real.log R + s ^ 2 * 1 / R := by
  set ψ := torusGroundPsi V g with hψdef
  have hψ : IsSmoothTest ψ := isSmoothTest_torusGroundPsi hV hg
  have hψ2 : ∀ X, ψ X ^ 2 = upW V X * g X ^ 2 := torusGroundPsi_sq hV g
  have lψ := liftCont_of_isSmoothTest hψ
  have lg := liftCont_of_isSmoothTest hg
  have lw := liftCont_upW hV
  have hψint : ∫ X, ψ X ^ 2 ∂configHaar d N = 1 := by
    simp_rw [hψ2]; rw [← integral_torusGroundRef_eq_upW hV]; exact hν1
  have lψp : LiftCont (fun X => |ψ X| ^ p) :=
    lψ.comp (Φ := fun t => |t| ^ p) (continuous_abs.rpow_const fun _ => Or.inr (by linarith))
  have lh : LiftCont (fun X => upClip R (g X)) :=
    lg.comp (Φ := upClip R) (contDiff_upClip R).continuous
  have I1 : Integrable (fun X => |ψ X| ^ p / s ^ (p - 2)) (configHaar d N) :=
    lψp.integrable.div_const _
  have I2 : Integrable (fun X => s ^ 2 * V X / Real.log R) (configHaar d N) :=
    ((integrable_of_isSmoothTest hV).const_mul _).div_const _
  have I3 : Integrable (fun X => s ^ 2 * ψ X ^ 2 / R) (configHaar d N) :=
    ((lψ.pow 2).integrable.const_mul _).div_const _
  have I12 : Integrable (fun X => |ψ X| ^ p / s ^ (p - 2) + s ^ 2 * V X / Real.log R)
      (configHaar d N) := I1.add I2
  have I123 : Integrable (fun X => |ψ X| ^ p / s ^ (p - 2) + s ^ 2 * V X / Real.log R +
      s ^ 2 * ψ X ^ 2 / R) (configHaar d N) := I12.add I3
  have h := integral_mono (lw.mul ((lg.sub lh).pow 2)).integrable I123 fun X =>
    tail_pointwise (exp_neg_le_upW hV hV0 X) (hψ2 X) hR hs hp (hV0 X)
  rw [integral_add I12 I3, integral_add I1 I2, integral_div, integral_div, integral_div,
    integral_const_mul, integral_const_mul, hψint] at h
  exact h

/-- Gradient of the smooth cutoff test `F = upCut(V/T) · upClip R g`. -/
theorem cutClip_grad_estimate {V g : Config d N → ℝ} (hV : IsSmoothTest V) (hV0 : ∀ X, 0 ≤ V X)
    {L : ℝ} (hL : 0 ≤ L) (hVL : ∀ X, covLap V X ≤ L) (hg : IsSmoothTest g) {R T C : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hC0 : 0 ≤ C) (hC : ∀ s, |deriv upCut s| ≤ C) :
    ∫ X, ‖labeledGradient _ (isSmoothTest_cutClip hV hg R T) X‖ ^ 2 ∂configHaar d N ≤
      2 * (1 + 4 * C) ^ 2 * Real.exp (2 * T) *
          ∫ X, ‖labeledGradient g hg X‖ ^ 2 ∂torusGroundRef V +
        4 * R ^ 2 * C ^ 2 * Real.exp 2 * L / T := by
  have lV := liftCont_of_isSmoothTest hV
  have lG := liftCont_norm_labeledGradient hg
  have lGV := liftCont_norm_covGrad hV
  have lw := liftCont_upW hV
  have lFG := liftCont_norm_labeledGradient (isSmoothTest_cutClip hV hg R T)
  have Ia : Integrable (fun X => Real.exp (-V X) * ‖labeledGradient g hg X‖ ^ 2)
      (configHaar d N) := ((lV.comp (Φ := fun t => Real.exp (-t)) (by fun_prop)).mul
        (lG.pow 2)).integrable
  have Ib : Integrable (fun X => Real.exp (-(T⁻¹ * V X)) * ‖covGrad V X‖ ^ 2)
      (configHaar d N) := ((lV.comp (Φ := fun t => Real.exp (-(T⁻¹ * t))) (by fun_prop)).mul
        (lGV.pow 2)).integrable
  have Iab : Integrable (fun X => 2 * (1 + 4 * C) ^ 2 * Real.exp (2 * T) *
        (Real.exp (-V X) * ‖labeledGradient g hg X‖ ^ 2) +
      4 * R ^ 2 * C ^ 2 * Real.exp 2 / T ^ 2 *
        (Real.exp (-(T⁻¹ * V X)) * ‖covGrad V X‖ ^ 2)) (configHaar d N) :=
    (Ia.const_mul _).add (Ib.const_mul _)
  have h := integral_mono (lFG.pow 2).integrable Iab fun X =>
    norm_sq_labeledGradient_cutClip_le hV hg hR hT hC0 hC X
  rw [integral_add (Ia.const_mul _) (Ib.const_mul _), integral_const_mul,
    integral_const_mul] at h
  have ha : ∫ X, Real.exp (-V X) * ‖labeledGradient g hg X‖ ^ 2 ∂configHaar d N ≤
      ∫ X, ‖labeledGradient g hg X‖ ^ 2 ∂torusGroundRef V := by
    rw [integral_torusGroundRef_eq_upW hV]
    exact integral_mono Ia (lw.mul (lG.pow 2)).integrable fun X =>
      mul_le_mul_of_nonneg_right (exp_neg_le_upW hV hV0 X) (sq_nonneg _)
  have hb : ∫ X, Real.exp (-(T⁻¹ * V X)) * ‖covGrad V X‖ ^ 2 ∂configHaar d N ≤ L * T :=
    integral_exp_mul_norm_sq_covGrad_le hV hV0 hL hVL hT
  have hc1 : 0 ≤ 2 * (1 + 4 * C) ^ 2 * Real.exp (2 * T) := by positivity
  have hc2 : 0 ≤ 4 * R ^ 2 * C ^ 2 * Real.exp 2 / T ^ 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_left ha hc1
  have e2 := mul_le_mul_of_nonneg_left hb hc2
  have e3 : 4 * R ^ 2 * C ^ 2 * Real.exp 2 / T ^ 2 * (L * T) =
      4 * R ^ 2 * C ^ 2 * Real.exp 2 * L / T := by field_simp
  linarith

/-- The cutoff costs `∫ w (clip g - F)² ≤ 2 A R² K / T`. -/
theorem cutClip_sub_estimate {V g : Config d N → ℝ} (hV : IsSmoothTest V) (hV0 : ∀ X, 0 ≤ V X)
    {K A : ℝ} (hVK : ∫ X, V X ∂configHaar d N ≤ K) (hA0 : 0 ≤ A) (hA : ∀ X, upW V X ≤ A)
    (hg : IsSmoothTest g) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ∫ X, upW V X * (upClip R (g X) - upCut (T⁻¹ * V X) * upClip R (g X)) ^ 2 ∂configHaar d N ≤
      2 * A * R ^ 2 * K / T := by
  have lw := liftCont_upW hV
  have lg := liftCont_of_isSmoothTest hg
  have lh : LiftCont (fun X => upClip R (g X)) :=
    lg.comp (Φ := upClip R) (contDiff_upClip R).continuous
  have lF := liftCont_of_isSmoothTest (isSmoothTest_cutClip hV hg R T)
  have I : Integrable (fun X => A * (2 * R ^ 2) * (T⁻¹ * V X)) (configHaar d N) :=
    ((integrable_of_isSmoothTest hV).const_mul _).const_mul _
  have h := integral_mono (lw.mul ((lh.sub lF).pow 2)).integrable I fun X => by
    have e : upClip R (g X) - upCut (T⁻¹ * V X) * upClip R (g X) =
        upClip R (g X) * (1 - upCut (T⁻¹ * V X)) := by ring
    simp only
    rw [e, mul_pow]
    have h1 := upClip_sq_le hR (g X)
    have h2 := one_sub_upCut_sq_le hT (hV0 X)
    have h3 : 0 ≤ (1 - upCut (T⁻¹ * V X)) ^ 2 := sq_nonneg _
    calc upW V X * (upClip R (g X) ^ 2 * (1 - upCut (T⁻¹ * V X)) ^ 2)
        ≤ A * ((2 * R ^ 2) * (T⁻¹ * V X)) :=
          mul_le_mul (hA X) (mul_le_mul h1 h2 h3 (by positivity)) (by positivity) hA0
      _ = A * (2 * R ^ 2) * (T⁻¹ * V X) := by ring
  rw [integral_const_mul, integral_const_mul] at h
  refine h.trans ?_
  have : A * (2 * R ^ 2) * (T⁻¹ * ∫ X, V X ∂configHaar d N) ≤ A * (2 * R ^ 2) * (T⁻¹ * K) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVK (by positivity)) (by positivity)
  refine this.trans (le_of_eq ?_)
  field_simp

/-- Unweighted Poincaré for the smooth test `F`, transferred through `w ≤ A`. -/
theorem cutClip_poincare_estimate {V g : Config d N → ℝ} (hV : IsSmoothTest V)
    (hg : IsSmoothTest g) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ X, upW V X ≤ A) (R T : ℝ) :
    ∫ X, upW V X * (upCut (T⁻¹ * V X) * upClip R (g X) -
        ∫ Y, upCut (T⁻¹ * V Y) * upClip R (g Y) ∂configHaar d N) ^ 2 ∂configHaar d N ≤
      A * (1 / (4 * Real.pi ^ 2) *
        ∫ X, ‖labeledGradient _ (isSmoothTest_cutClip hV hg R T) X‖ ^ 2 ∂configHaar d N) := by
  have hF := isSmoothTest_cutClip hV hg R T
  set F : Config d N → ℝ := fun X => upCut (T⁻¹ * V X) * upClip R (g X) with hFdef
  have lw := liftCont_upW hV
  have lF := liftCont_of_isSmoothTest hF
  set c₀ := ∫ X, F X ∂configHaar d N with hc₀
  have h := integral_mono (lw.mul ((lF.sub (LiftCont.const c₀)).pow 2)).integrable
    (((lF.sub (LiftCont.const c₀)).pow 2).integrable.const_mul A) fun X =>
      mul_le_mul_of_nonneg_right (hA X) (sq_nonneg (F X - c₀))
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Poincare.poincare_configHaar F hF) hA0)

/-- Normalised form: `ν g = 0`, `ν g² = 1` force `ν |∇g|² ≥ c`. -/
theorem key_lower_bound (d N : ℕ) {K L : ℝ} (hK : 1 ≤ K) (hL : 0 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (V : Config d N → ℝ), IsSmoothTest V → (∀ X, 0 ≤ V X) →
      ∫ X, V X ∂configHaar d N ≤ K → (∀ X, covLap V X ≤ L) →
      ∀ (g : Config d N → ℝ) (hg : IsSmoothTest g),
        ∫ X, g X ∂torusGroundRef V = 0 → ∫ X, g X ^ 2 ∂torusGroundRef V = 1 →
        c ≤ ∫ X, ‖labeledGradient g hg X‖ ^ 2 ∂torusGroundRef V := by
  obtain ⟨p, hp, CS, hCS0, Hsob⟩ := Sobolev.sobolev_configHaar d N
  obtain ⟨Cσ, hCσ0, hCσ⟩ := exists_bound_deriv_upCut
  have hK0 : 0 < K := by linarith
  set D := 1 + 4 * Cσ with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  set A := 2 * Real.exp (2 * K) with hA
  have hA0 : 0 < A := by rw [hA]; positivity
  set CP := 1 / (4 * Real.pi ^ 2) with hCP
  have hCP0 : 0 < CP := by rw [hCP]; positivity
  set B := CS * (2 + L / 2) with hB
  have hB0 : 0 ≤ B := mul_nonneg hCS0 (by linarith)
  set Bp := B ^ (p / 2) with hBp
  have hBp0 : 0 ≤ Bp := Real.rpow_nonneg hB0 _
  set s := max 1 ((64 * Bp + 1) ^ (p - 2)⁻¹) with hs
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs0 : 0 < s := by linarith
  have hsp : 64 * Bp + 1 ≤ s ^ (p - 2) := by
    have h1 : (64 * Bp + 1) ^ (p - 2)⁻¹ ≤ s := le_max_right _ _
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 (by linarith : 0 ≤ p - 2)
    rwa [Real.rpow_inv_rpow (by linarith) (by linarith)] at h2
  set R := Real.exp (64 * s ^ 2 * (K + 1)) with hR
  have hlogR : Real.log R = 64 * s ^ 2 * (K + 1) := by rw [hR, Real.log_exp]
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
  have hpos : (0 : ℝ) < 64 * s ^ 2 * (K + 1) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hs0 2)) (by linarith)
  have hR1 : 1 < R := by
    have h := Real.add_one_lt_exp (ne_of_gt hpos)
    rw [← hR] at h
    linarith
  have hR0 : 0 < R := by linarith
  have hRs : 64 * s ^ 2 ≤ R := by
    have h1 := Real.add_one_le_exp (64 * s ^ 2 * (K + 1))
    rw [← hR] at h1
    have h2 : 64 * s ^ 2 ≤ 64 * s ^ 2 * (K + 1) := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ K + 1)
        (by positivity : (0 : ℝ) ≤ 64 * s ^ 2)
      linarith
    linarith
  set P1 := A * R ^ 2 * K with hP1
  set P2 := A * CP * R ^ 2 * Cσ ^ 2 * Real.exp 2 * L with hP2
  have hP10 : 0 ≤ P1 := by rw [hP1]; positivity
  have hP20 : 0 ≤ P2 := by rw [hP2]; positivity
  set T := 1 + 24 * P1 + 48 * P2 with hT
  have hT0 : 0 < T := by rw [hT]; linarith
  set M := A * CP * D ^ 2 * Real.exp (2 * T) with hM
  have hM0 : 0 < M := by rw [hM]; positivity
  refine ⟨min 1 (1 / (24 * M)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  intro V hV hV0 hVK hVL g hg hν0 hν1
  set E := ∫ X, ‖labeledGradient g hg X‖ ^ 2 ∂torusGroundRef V with hEdef
  by_cases hE1 : 1 ≤ E
  · exact (min_le_left _ _).trans hE1
  push Not at hE1
  refine (min_le_right _ _).trans ?_
  have hwA : ∀ X, upW V X ≤ A := upW_le hV hV0 hK0 hVK
  have lw := liftCont_upW hV
  have lg := liftCont_of_isSmoothTest hg
  have hwg : ∫ X, upW V X * g X ∂configHaar d N = 0 := by
    rw [← integral_torusGroundRef_eq_upW hV]; exact hν0
  have hwg2 : ∫ X, upW V X * g X ^ 2 ∂configHaar d N = 1 := by
    rw [← integral_torusGroundRef_eq_upW hV]; exact hν1
  have hw1 := integral_upW hV
  -- Sobolev for the ground state transform
  have hψ : IsSmoothTest (torusGroundPsi V g) := isSmoothTest_torusGroundPsi hV hg
  have hψint : ∫ X, torusGroundPsi V g X ^ 2 ∂configHaar d N = 1 := by
    simp_rw [torusGroundPsi_sq hV g]; exact hwg2
  have hgradψ : ∫ X, ‖covGrad (torusGroundPsi V g) X‖ ^ 2 ∂configHaar d N ≤ E + L / 2 :=
    psi_grad_estimate hV hg hVL hν1
  have hJ : ∫ X, |torusGroundPsi V g X| ^ p ∂configHaar d N ≤ Bp := by
    have h := Hsob _ hψ
    have hlg : ∀ X, labeledGradient _ hψ X = covGrad (torusGroundPsi V g) X := fun X => rfl
    simp only [hlg, hψint] at h
    have hB' : (∫ X, |torusGroundPsi V g X| ^ p ∂configHaar d N) ^ (2 / p) ≤ B := by
      refine h.trans ?_
      rw [hB]
      exact mul_le_mul_of_nonneg_left (by linarith) hCS0
    have hJ0 : 0 ≤ ∫ X, |torusGroundPsi V g X| ^ p ∂configHaar d N :=
      integral_nonneg fun X => Real.rpow_nonneg (abs_nonneg _) _
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hJ0 _) hB' (by linarith : 0 ≤ p / 2)
    rw [← Real.rpow_mul hJ0, show 2 / p * (p / 2) = 1 by field_simp, Real.rpow_one] at h3
    exact h3
  -- clipping tail
  have hQ : ∫ X, upW V X * (g X - upClip R (g X)) ^ 2 ∂configHaar d N ≤ 3 / 64 := by
    have h := tail_estimate hV hV0 hg hν1 hp hs0 hR1
    have hspos : 0 < s ^ (p - 2) := Real.rpow_pos_of_pos hs0 _
    have t1 : (∫ X, |torusGroundPsi V g X| ^ p ∂configHaar d N) / s ^ (p - 2) ≤ 1 / 64 := by
      rw [div_le_iff₀ hspos]; linarith
    have t2 : s ^ 2 * (∫ X, V X ∂configHaar d N) / Real.log R ≤ 1 / 64 := by
      rw [hlogR, div_le_iff₀ hpos]
      have h1 : s ^ 2 * ∫ X, V X ∂configHaar d N ≤ s ^ 2 * K :=
        mul_le_mul_of_nonneg_left hVK (sq_nonneg _)
      have h2 : 1 / 64 * (64 * s ^ 2 * (K + 1)) = s ^ 2 * K + s ^ 2 := by ring
      have h3 := sq_nonneg s
      rw [h2]; linarith
    have t3 : s ^ 2 * 1 / R ≤ 1 / 64 := by
      rw [div_le_iff₀ hR0]; linarith
    exact h.trans (by linarith only [t1, t2, t3])
  -- the smooth cutoff test `F = upCut(V/T) · clip(g)`
  have hF := isSmoothTest_cutClip hV hg R T
  have hgradF := cutClip_grad_estimate hV hV0 hL hVL hg hR0 hT0 hCσ0 hCσ
  have hhF := cutClip_sub_estimate hV hV0 hVK hA0.le hwA hg hR0 hT0
  have hFc := cutClip_poincare_estimate hV hg hA0.le hwA R T
  set F : Config d N → ℝ := fun X => upCut (T⁻¹ * V X) * upClip R (g X) with hFdef
  have lF := liftCont_of_isSmoothTest hF
  have lh : LiftCont (fun X => upClip R (g X)) :=
    lg.comp (Φ := upClip R) (contDiff_upClip R).continuous
  set c₀ := ∫ X, F X ∂configHaar d N with hc₀
  set GF := ∫ X, ‖labeledGradient F hF X‖ ^ 2 ∂configHaar d N with hGF
  have hlow : 1 ≤ ∫ X, upW V X * (g X - c₀) ^ 2 ∂configHaar d N :=
    one_le_integral_weighted_sub_sq c₀ (lw.mul (lg.pow 2)).integrable (lw.mul lg).integrable
      lw.integrable hwg2 hwg hw1
  have hsplit : ∫ X, upW V X * (g X - c₀) ^ 2 ∂configHaar d N ≤
      3 * ∫ X, upW V X * (g X - upClip R (g X)) ^ 2 ∂configHaar d N +
      3 * ∫ X, upW V X * (upClip R (g X) - F X) ^ 2 ∂configHaar d N +
      3 * ∫ X, upW V X * (F X - c₀) ^ 2 ∂configHaar d N :=
    integral_weighted_split_three_le (fun X => (upW_pos hV X).le)
      (lw.mul ((lg.sub (LiftCont.const c₀)).pow 2)).integrable
      (lw.mul ((lg.sub lh).pow 2)).integrable (lw.mul ((lh.sub lF).pow 2)).integrable
      (lw.mul ((lF.sub (LiftCont.const c₀)).pow 2)).integrable
  have hhF2 : ∫ X, upW V X * (upClip R (g X) - F X) ^ 2 ∂configHaar d N ≤
      2 * A * R ^ 2 * K / T := hhF
  have hFc2 : ∫ X, upW V X * (F X - c₀) ^ 2 ∂configHaar d N ≤ A * (CP * GF) := hFc
  have hgradF2 : GF ≤ 2 * D ^ 2 * Real.exp (2 * T) * E +
      4 * R ^ 2 * Cσ ^ 2 * Real.exp 2 * L / T := hgradF
  -- numerics
  have hT1 : 6 * P1 / T ≤ 1 / 4 := by rw [div_le_iff₀ hT0, hT]; linarith
  have hT2 : 12 * P2 / T ≤ 1 / 4 := by rw [div_le_iff₀ hT0, hT]; linarith
  have hhF' : 3 * (2 * A * R ^ 2 * K / T) = 6 * P1 / T := by rw [hP1]; ring
  have hgr' : 3 * (A * (CP * (4 * R ^ 2 * Cσ ^ 2 * Real.exp 2 * L / T))) = 12 * P2 / T := by
    rw [hP2]; ring
  have hgradF' : A * (CP * GF) ≤
      A * (CP * (2 * D ^ 2 * Real.exp (2 * T) * E)) +
        A * (CP * (4 * R ^ 2 * Cσ ^ 2 * Real.exp 2 * L / T)) := by
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgradF2 hCP0.le) hA0.le
  have hME : A * (CP * (2 * D ^ 2 * Real.exp (2 * T) * E)) = 2 * M * E := by rw [hM]; ring
  have hfinal : 1 ≤ 9 / 64 + 1 / 4 + 1 / 4 + 6 * M * E := by
    linarith only [hlow, hsplit, hQ, hhF2, hFc2, hgradF', hT1, hT2, hhF', hgr', hME]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Upper Laplacian bound ⇒ uniform Poincaré** (torus version). -/
theorem torus_upper_laplacian_pi (d N : ℕ) (K L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Config d N → ℝ) (_hV : IsSmoothTest V), (∀ X, 0 ≤ V X) →
      ∫ X, V X ∂configHaar d N ≤ K → (∀ X, UniformLSI.Lib.GroundState.covLap V X ≤ L) →
      ∀ (f : Config d N → ℝ) (hf : IsSmoothTest f),
        ∫ X, (f X - ∫ Y, f Y ∂UniformLSI.Lib.GroundState.torusGroundRef V) ^ 2
            ∂UniformLSI.Lib.GroundState.torusGroundRef V ≤
          C * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂UniformLSI.Lib.GroundState.torusGroundRef V := by
  obtain ⟨c, hc0, -, hc⟩ := key_lower_bound d N (le_max_right K 1) (le_max_right L 0)
  refine ⟨1 / c, by positivity, ?_⟩
  intro V hV hV0 hVK hVL f hf
  have hνP := torusGroundRef_isProbability hV
  set ν := torusGroundRef V with hνdef
  set a := ∫ Y, f Y ∂ν with ha
  set σ2 := ∫ X, (f X - a) ^ 2 ∂ν with hσ2
  have hfm := measurable_of_isSmoothTest hf
  obtain ⟨Cf, hCf⟩ := exists_bound_of_isSmoothTest hf
  have hfi : Integrable f ν := integrable_of_bound hfm hCf
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun X => sq_nonneg _
  have hE0 : 0 ≤ ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂ν := integral_nonneg fun X => sq_nonneg _
  rcases hσ0.eq_or_lt with hσz | hσp
  · rw [← hσz]; positivity
  set r := Real.sqrt σ2 with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hσp
  have hr2 : r ^ 2 = σ2 := Real.sq_sqrt hσ0
  set g : Config d N → ℝ := fun X => r⁻¹ * (f X - a) with hgdef
  have hg : IsSmoothTest g := by
    unfold IsSmoothTest
    exact contDiff_const.mul (ContDiff.sub hf contDiff_const)
  have hg0 : ∫ X, g X ∂ν = 0 := by
    simp only [hgdef]
    rw [integral_const_mul, integral_sub hfi (integrable_const a), integral_const]
    simp [← ha]
  have hg1 : ∫ X, g X ^ 2 ∂ν = 1 := by
    simp only [hgdef, mul_pow]
    rw [integral_const_mul, ← hσ2, inv_pow, hr2, inv_mul_cancel₀ hσp.ne']
  have hgrad : ∀ X, ‖labeledGradient g hg X‖ ^ 2 = r⁻¹ ^ 2 * ‖labeledGradient f hf X‖ ^ 2 := by
    intro X
    have hfd : DifferentiableAt ℝ (f ∘ coverProj) (coverRep X) :=
      ContDiff.differentiable hf (by simp) _
    have h : HasFDerivAt (g ∘ coverProj) (r⁻¹ • fderiv ℝ (f ∘ coverProj) (coverRep X))
        (coverRep X) := (hfd.hasFDerivAt.sub_const a).const_mul r⁻¹
    have e1 : ‖labeledGradient g hg X‖ = r⁻¹ * ‖labeledGradient f hf X‖ := by
      unfold labeledGradient
      rw [norm_gradient_eq, norm_gradient_eq, h.fderiv, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hr0)]
    rw [e1, mul_pow]
  have key := hc V hV hV0 (hVK.trans (le_max_left _ _)) (fun X => (hVL X).trans (le_max_left _ _))
    g hg hg0 hg1
  simp only [hgrad] at key
  rw [integral_const_mul, inv_pow, hr2] at key
  have h1 : σ2 * c ≤ ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂ν := by
    have := mul_le_mul_of_nonneg_left key hσ0
    rwa [← mul_assoc, mul_inv_cancel₀ hσp.ne', one_mul] at this
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc0]
  exact h1

end UniformLSI.Lib.UpperLap

end
