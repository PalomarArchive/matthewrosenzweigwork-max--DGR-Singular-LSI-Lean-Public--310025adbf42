import RieszPoincare.Providers.BgZone.Interfaces
import RieszPoincare.Providers.BgIbp.Split

set_option autoImplicit false

/-!
# Basic facts for the `BgZone` lanes

* `contDiff_bgGamma`, `fderiv_bgGamma_apply`: `γ = q a_λ χ` is smooth, `∇γ = 2 q a_λ h∇h`.
* `bgCell_eq`: the pointwise split `bgCell = ∑ᵢ ∇b·W + ∑ᵢ gSecond γ b` (the `b`-part of the
  cell drift integrand is the first-order `b`-force plus the per-particle second variation of
  `eq:eu-background-ibp`, source L3404–L3408, L3604–L3607).
* `measurable_Locc`, `integrable_sq_mul_Locc_sq`: `F² L♯²` is integrable for a continuous
  compactly supported `F` under a finite law (domination by `F² L̃²`).
-/

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.BgZone

open RieszPoincare.Providers.WholeMain RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail
open RieszPoincare.EuclidIBP RieszPoincare.Providers.WholeRmeso
open RieszPoincare.Providers.WholeRmesoDrift RieszPoincare.Providers.Rperturb
open RieszPoincare.Providers.BgIbp

variable {n N : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma bgGamma_eq (ξ lam q : ℝ) (j : ℕ) (c : E n) :
    bgGamma n ξ lam q j c = fun x => q * aLoc n ξ lam * profH j c x ^ 2 := rfl

lemma contDiff_bgGamma (ξ lam q : ℝ) (j : ℕ) (c : E n) :
    ContDiff ℝ ∞ (bgGamma n ξ lam q j c) := by
  rw [bgGamma_eq]
  exact contDiff_const.mul ((WholeRmesoDrift.contDiff_profH j c).pow 2)

lemma hasFDerivAt_bgGamma (ξ lam q : ℝ) (j : ℕ) (c x : E n) :
    HasFDerivAt (bgGamma n ξ lam q j c)
      ((q * aLoc n ξ lam) • ((2 * profH j c x) • fderiv ℝ (profH j c) x)) x := by
  rw [bgGamma_eq]
  have hd : DifferentiableAt ℝ (profH j c) x :=
    (WholeRmesoDrift.contDiff_profH j c).differentiable (by simp) x
  have h := (hd.hasFDerivAt.pow 2).const_mul (q * aLoc n ξ lam)
  refine h.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma fderiv_bgGamma_apply (ξ lam q : ℝ) (j : ℕ) (c x v : E n) :
    fderiv ℝ (bgGamma n ξ lam q j c) x v =
      q * aLoc n ξ lam * (2 * profH j c x * fderiv ℝ (profH j c) x v) := by
  rw [(hasFDerivAt_bgGamma ξ lam q j c x).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- `gSecond γ b = q a_λ (h²Δb + h∇h·∇b)`. -/
lemma gSecond_bgGamma (ξ lam q : ℝ) (j : ℕ) (c : E n) (w : (E n) → ℝ) (x : E n) :
    gSecond (bgGamma n ξ lam q j c) w x =
      q * (aLoc n ξ lam * (profH j c x ^ 2 * lap w x +
        profH j c x * fderiv ℝ (profH j c) x (gradient w x))) := by
  unfold gSecond gAccel
  rw [fderiv_bgGamma_apply]
  simp only [bgGamma_eq]
  ring

/-- **Pointwise split of the `b`-part.** `bgCell = ∑ᵢ ∇b·W(xᵢ) + ∑ᵢ gSecond γ b (xᵢ)`. -/
lemma bgCell_eq (ξ lam q : ℝ) (j : ℕ) (c : E n) (w : (E n) → ℝ) (W : (E n) → E n)
    (X : ParticleConfig (n + 1) N) :
    bgCell n ξ lam q j c w W X =
      ∑ i, fderiv ℝ w (ParticlePosition X i) (W (ParticlePosition X i)) +
        ∑ i, gSecond (bgGamma n ξ lam q j c) w (ParticlePosition X i) := by
  unfold bgCell
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gSecond_bgGamma]

/-! ### Integrability of `F² L♯²` -/

lemma measurable_Locc (u : ℝ) (j : ℕ) :
    Measurable fun X : ParticleConfig (n + 1) N => Locc u j X := by
  unfold Locc
  exact measurable_const.max (Measurable.iSup fun p =>
    (WholeRmeso.contDiff_occ (n := 0) u p.1 p.2).continuous.measurable)

/-- `F² L♯²` is integrable for continuous compactly supported `F` under a finite law. -/
lemma integrable_sq_mul_Locc_sq (hN : 1 ≤ N) {P : Measure (ParticleConfig (n + 1) N)}
    (hP : IsFiniteMeasure P) {F : ParticleConfig (n + 1) N → ℝ} (hF : Continuous F)
    (hFc : HasCompactSupport F) (u : ℝ) (j : ℕ) :
    Integrable (fun X => F X ^ 2 * Locc u j X ^ 2) P := by
  have hg := integrable_sq_mul_cont hP hF hFc
    ((WholeRmeso.contDiff_Lsm (n := 0) u j).continuous.pow 2)
  refine hg.mono' ((hF.measurable.pow_const 2).mul
    ((measurable_Locc u j).pow_const 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => ?_)
  have h1 := WholeRmeso.one_le_Locc u j X
  have h2 := WholeRmeso.Locc_le_Lsm u hN j X
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have : Locc u j X ^ 2 ≤ Lsm u j X ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  exact mul_le_mul_of_nonneg_left this (sq_nonneg _)

end RieszPoincare.Providers.BgZone
