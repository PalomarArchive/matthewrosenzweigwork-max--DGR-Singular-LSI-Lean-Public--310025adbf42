import RieszPoincare.Providers.WholeFTR.Basic
import RieszPoincare.Providers.Rperturb.Interfaces

set_option autoImplicit false

/-!
# The quadratic-bounds well class for the perturbed failing-test reduction

Source `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`: `cor:Rperturb`
(L191–L197), §4.6 L3651–L3655 ("the radial lower bound for `V` still implies the uniform
one-body Poincaré comparisons", input (i) of `cor:Rperturb#smooth-background-extension`), with
`sec:closeeu#failing-test-reduction` (L3332–L3343) and `eq:wellbounds` (L2265–L2269).

The audited `th:whole` failing-test reduction (`WholeFTR/*`) uses the Hessian bound `D²V ≤ ΛI`
of `SmoothWellClass` only through the consequences of `eq:wellbounds` proved in
`EuclidMacro.WellBounds` (`ray_lower_bound`, `le_quadratic`, `neg_wellA1_le`,
`norm_gradient_le`), together with the radial bound itself (`eq:eu-cube-moment`).
`QuadBoundsWell d λ Λ C₀ V` collects exactly these consequences, with the SAME constant
expressions (`K = C₀ + Λ`, `G = (2Λ A₁)^{1/2}`, `A₁ = wellA1 λ Λ C₀`, `wellGradConst λ Λ C₀`), so
that the WholeFTR proofs transfer with only the well hypothesis changed.

* `quadBoundsWell_of_class`: a centred `SmoothWellClass` well is in the class (same constants).
* `quadBoundsWell_of_perturbed`: a normalized perturbed well `V₀ − b` (`PerturbedNormClass`, with
  `|b(x) − b(0)| ≤ L|x|`, `|∇b| ≤ L`) is in the class with constants
  `(λ/2, pLam λ Λ C₀ L, pC₀ λ C₀ L)`, depending only on `λ, Λ, C₀, L`.
* `qb_neg_wellA1_le`, `integrable_exp_neg_of_qb`, `isProbabilityMeasure_wholeLaw_qb`: the
  analogues of `EuclidMacro.neg_wellA1_le` and `WholeFTR.integrable_exp_neg_of_class`,
  `WholeFTR.isProbabilityMeasure_wholeLaw` (`WholeFTR/Basic.lean`, sha256
  f7a8087d2c413983e2c50190d2af118613805b8ffa361c6b2abe1467d7743860, L72–L86), adapted by replacing
  `SmoothWellClass d lam Lam C₀ V → V 0 = 0` with `QuadBoundsWell d lam Lam C₀ V` and the call
  `ray_lower_bound …` with the class field.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PFTR

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain
open RieszPoincare.Providers.Rperturb
open RieszPoincare.WholeTail (bracket one_le_bracket)
open RieszPoincare.EuclidMacro (wellA1 wellGradConst ray_lower_bound le_quadratic norm_gradient_le)

variable {d : ℕ}

/-- **Quadratic-bounds wells**: `V` smooth, `V(0) = 0`, and the consequences of `eq:wellbounds`
used by the failing-test reduction: `λ|y|²/2 − (C₀+Λ)|y| ≤ V(y) ≤ G|y| + Λ|y|²/2`
(`G = (2Λ A₁)^{1/2}`), the radial bound `λ|x|² − C₀ ≤ x·∇V(x)`, and `|∇V(x)| ≤ L₀⟨x⟩`
(`L₀ = wellGradConst λ Λ C₀`). -/
def QuadBoundsWell (d : ℕ) (lam Lam C₀ : ℝ) (V : OneParticle d → ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧ V 0 = 0 ∧
    (∀ y, lam / 2 * ‖y‖ ^ 2 - (C₀ + Lam) * ‖y‖ ≤ V y) ∧
    (∀ y, V y ≤ Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * ‖y‖ + Lam / 2 * ‖y‖ ^ 2) ∧
    (∀ x, lam * ‖x‖ ^ 2 - C₀ ≤ ⟪x, gradient V x⟫) ∧
    (∀ x, ‖gradient V x‖ ≤ wellGradConst lam Lam C₀ * bracket x)

section Class

variable {lam Lam C₀ : ℝ} {V : OneParticle d → ℝ}

/-- `−A₁ ≤ V` (`A₁ = (C₀+Λ)²/(2λ)`), from the ray lower bound. -/
theorem qb_neg_wellA1_le (hlam : 0 < lam) (hV : QuadBoundsWell d lam Lam C₀ V)
    (y : OneParticle d) : -wellA1 lam Lam C₀ ≤ V y := by
  have h := hV.2.2.1 y
  unfold wellA1
  have key : 0 ≤ (lam * ‖y‖ - (C₀ + Lam)) ^ 2 / (2 * lam) := by positivity
  have e : (lam * ‖y‖ - (C₀ + Lam)) ^ 2 / (2 * lam) =
      lam / 2 * ‖y‖ ^ 2 - (C₀ + Lam) * ‖y‖ + (C₀ + Lam) ^ 2 / (2 * lam) := by
    field_simp; ring
  linarith

/-- A centred `SmoothWellClass` well is a quadratic-bounds well with the same constants. -/
theorem quadBoundsWell_of_class (hlam : 0 < lam) (hLam : 0 < Lam) (hC₀ : 0 ≤ C₀)
    (hV : SmoothWellClass d lam Lam C₀ V) (h0 : V 0 = 0) : QuadBoundsWell d lam Lam C₀ V := by
  obtain ⟨h1, h2, h3⟩ := hV
  refine ⟨h1, h0, fun y => ?_, le_quadratic h1 hlam hLam hC₀ h2 h3 h0, h3,
    norm_gradient_le h1 hlam hLam hC₀ h2 h3 h0⟩
  have := ray_lower_bound h1 hlam.le hLam.le hC₀ h2 h3 y
  rw [h0] at this; linarith

/-- Analogue of `WholeFTR.integrable_exp_neg_of_class`. -/
theorem integrable_exp_neg_of_qb (hlam : 0 < lam) (hV : QuadBoundsWell d lam Lam C₀ V) :
    Integrable fun x => Real.exp (-V x) :=
  RieszPoincare.EuclidMacro.integrable_exp_neg (K := C₀ + Lam) hV.1.continuous hlam hV.2.2.1

/-- Analogue of `WholeFTR.isProbabilityMeasure_wholeLaw`. -/
theorem isProbabilityMeasure_wholeLaw_qb (hd : 0 < d) {N : ℕ} {s b β : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hV : QuadBoundsWell d lam Lam C₀ V) :
    IsProbabilityMeasure (wholeLaw d N s b β V) :=
  (Norm.gibbsLaw_isProbability hd hs (by positivity) V (integrable_exp_neg_of_qb hlam hV)).1

end Class

/-! ### Perturbed wells -/

/-- The `Λ`-constant of the quadratic-bounds class for `V₀ − b`. -/
noncomputable def pLam (lam Lam C₀ L : ℝ) : ℝ := Lam + lam + wellGradConst lam Lam C₀ + L

/-- The `C₀`-constant of the quadratic-bounds class for `V₀ − b`. -/
noncomputable def pC₀ (lam C₀ L : ℝ) : ℝ := C₀ + L ^ 2 / (2 * lam)

theorem pLam_pos {lam Lam C₀ L : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) (hL : 0 ≤ L) :
    0 < pLam lam Lam C₀ L := by
  unfold pLam
  have : 0 ≤ wellGradConst lam Lam C₀ := Real.sqrt_nonneg _
  linarith

theorem pC₀_nonneg {lam C₀ L : ℝ} (hlam : 0 < lam) (hC₀ : 0 ≤ C₀) : 0 ≤ pC₀ lam C₀ L := by
  unfold pC₀; positivity

theorem wellGradConst_nonneg (lam Lam C₀ : ℝ) : 0 ≤ wellGradConst lam Lam C₀ := by
  unfold wellGradConst; exact Real.sqrt_nonneg _

theorem wellA1_nonneg {lam : ℝ} (hlam : 0 < lam) (Lam C₀ : ℝ) : 0 ≤ wellA1 lam Lam C₀ := by
  unfold wellA1; positivity

/-- `G₀ = (2Λ A₁)^{1/2} ≤ wellGradConst λ Λ C₀`. -/
theorem sqrt_wellA1_le_wellGradConst {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam) :
    Real.sqrt (2 * Lam * wellA1 lam Lam C₀) ≤ wellGradConst lam Lam C₀ := by
  unfold wellGradConst
  refine Real.sqrt_le_sqrt ?_
  have h1 := Real.sqrt_nonneg (2 * Lam * wellA1 lam Lam C₀)
  have h2 := wellA1_nonneg hlam Lam C₀
  nlinarith

/-- `Λ ≤ wellGradConst λ Λ C₀` for `Λ, C₀ ≥ 0`, `λ > 0`. -/
theorem le_wellGradConst {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam) :
    Lam ≤ wellGradConst lam Lam C₀ := by
  unfold wellGradConst
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := Real.sqrt_nonneg (2 * Lam * wellA1 lam Lam C₀)
  have h2 := wellA1_nonneg hlam Lam C₀
  nlinarith

/-- `Λ ≤ (2Λ A₁)^{1/2}` when `λ ≤ Λ`. -/
theorem le_sqrt_wellA1 {lam Lam C₀ : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hC₀ : 0 ≤ C₀)
    (hlL : lam ≤ Lam) : Lam ≤ Real.sqrt (2 * Lam * wellA1 lam Lam C₀) := by
  refine Real.le_sqrt_of_sq_le ?_
  unfold wellA1
  rw [show 2 * Lam * ((C₀ + Lam) ^ 2 / (2 * lam)) = Lam * (C₀ + Lam) ^ 2 / lam by
    field_simp]
  rw [le_div_iff₀ hlam]
  have h1 : Lam ^ 2 ≤ (C₀ + Lam) ^ 2 := pow_le_pow_left₀ hLam (by linarith) 2
  have h2 := mul_le_mul_of_nonneg_left h1 hLam
  have h3 := mul_le_mul_of_nonneg_left hlL (sq_nonneg Lam)
  nlinarith

/-- `|b(y) − b(0)| ≤ L|y|` for a smooth background. -/
theorem abs_sub_le_of_background {L α : ℝ} {w : OneParticle d → ℝ}
    (hw : SmoothBackground d L α w) (y : OneParticle d) : |w y - w 0| ≤ L * ‖y‖ := by
  have hdiff : Differentiable ℝ w := hw.1.differentiable (by simp)
  have h := (convex_univ : Convex ℝ (Set.univ : Set (OneParticle d))).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hdiff x) (fun x _ => hw.2.1 x) (Set.mem_univ 0) (Set.mem_univ y)
  rwa [sub_zero, Real.norm_eq_abs] at h

theorem gradient_sub_eq {f g : OneParticle d → ℝ} {x : OneParticle d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y - g y) x = gradient f x - gradient g x := by
  simp only [gradient]
  rw [fderiv_fun_sub hf hg, map_sub]

/-- **Milestone 1.** A normalized smooth perturbed well `V = V₀ − b` is a quadratic-bounds well
with constants `(λ/2, pLam λ Λ C₀ L, pC₀ λ C₀ L)`. -/
theorem quadBoundsWell_of_perturbed {lam Lam C₀ L α : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) {V : OneParticle d → ℝ}
    (hV : PerturbedNormClass d lam Lam C₀ L α V) :
    QuadBoundsWell d (lam / 2) (pLam lam Lam C₀ L) (pC₀ lam C₀ L) V := by
  obtain ⟨V₀, w, hV₀, h0, hw, hw0, rfl⟩ := hV
  obtain ⟨h1, h2, h3⟩ := hV₀
  have hwc := hw.1
  have hwd : Differentiable ℝ w := hwc.differentiable (by simp)
  have hVd : Differentiable ℝ V₀ := h1.differentiable (by simp)
  have hwb : ∀ y, |w y| ≤ L * ‖y‖ := fun y => by
    simpa [hw0] using abs_sub_le_of_background hw y
  have hgw : ∀ x, ‖gradient w x‖ ≤ L := fun x => by
    have e : ‖gradient w x‖ = ‖fderiv ℝ w x‖ := by simp [gradient]
    rw [e]; exact hw.2.1 x
  have hgrad : ∀ x, gradient (fun y => V₀ y - w y) x = gradient V₀ x - gradient w x :=
    fun x => gradient_sub_eq (hVd x) (hwd x)
  set L₀ := wellGradConst lam Lam C₀ with hL₀
  have hL₀0 : 0 ≤ L₀ := wellGradConst_nonneg _ _ _
  set Λ' := pLam lam Lam C₀ L with hΛ'
  set C' := pC₀ lam C₀ L with hC'
  have hC'0 : 0 ≤ C' := by rw [hC', pC₀]; positivity
  have hΛ'ge : L₀ + L ≤ Λ' := by rw [hΛ', pLam]; linarith
  have hΛ'lam : lam ≤ Λ' := by rw [hΛ', pLam]; linarith
  have hΛ'Lam : Lam + L ≤ Λ' := by rw [hΛ', pLam]; linarith
  have hΛ'0 : 0 < Λ' := by linarith
  have hlam2 : 0 < lam / 2 := by positivity
  have hG₀ := sqrt_wellA1_le_wellGradConst (C₀ := C₀) hlam hLam
  refine ⟨h1.sub hwc, by simp [h0, hw0], fun y => ?_, fun y => ?_, fun x => ?_, fun x => ?_⟩
  · -- ray lower bound
    have hr := ray_lower_bound h1 hlam.le hLam.le hC₀ h2 h3 y
    rw [h0] at hr
    have hy := hwb y
    have hn := norm_nonneg y
    have hL2 : 0 ≤ L ^ 2 / (2 * lam) := by positivity
    have : C₀ + Lam + L ≤ C' + Λ' := by rw [hC', pC₀]; linarith
    have hsq : 0 ≤ lam / 4 * ‖y‖ ^ 2 := by positivity
    have h4 : (C₀ + Lam + L) * ‖y‖ ≤ (C' + Λ') * ‖y‖ := mul_le_mul_of_nonneg_right this hn
    have h5 : w y ≤ L * ‖y‖ := (le_abs_self _).trans hy
    nlinarith
  · -- quadratic upper bound
    have hu := le_quadratic h1 hlam hLam hC₀ h2 h3 h0 y
    have hy := hwb y
    have hn := norm_nonneg y
    have h5 : -w y ≤ L * ‖y‖ := (neg_le_abs _).trans hy
    have hG' : Λ' ≤ Real.sqrt (2 * Λ' * wellA1 (lam / 2) Λ' C') :=
      le_sqrt_wellA1 hlam2 hΛ'0.le hC'0 (by linarith)
    have hGG : Real.sqrt (2 * Lam * wellA1 lam Lam C₀) + L ≤
        Real.sqrt (2 * Λ' * wellA1 (lam / 2) Λ' C') := by linarith
    have h6 : (Real.sqrt (2 * Lam * wellA1 lam Lam C₀) + L) * ‖y‖ ≤
        Real.sqrt (2 * Λ' * wellA1 (lam / 2) Λ' C') * ‖y‖ := mul_le_mul_of_nonneg_right hGG hn
    have h7 : Lam / 2 * ‖y‖ ^ 2 ≤ Λ' / 2 * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  · -- radial bound
    rw [hgrad, inner_sub_right]
    have hr := h3 x
    have hi : ⟪x, gradient w x⟫ ≤ L * ‖x‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hgw x) (norm_nonneg _)
    have key : 0 ≤ (lam * ‖x‖ - L) ^ 2 / (2 * lam) := by positivity
    have e : (lam * ‖x‖ - L) ^ 2 / (2 * lam) =
        lam / 2 * ‖x‖ ^ 2 - L * ‖x‖ + L ^ 2 / (2 * lam) := by
      field_simp; ring
    rw [hC', pC₀]
    linarith
  · -- gradient bound
    rw [hgrad]
    have hb1 := one_le_bracket x
    have hgV := norm_gradient_le h1 hlam hLam hC₀ h2 h3 h0 x
    have hW : Λ' ≤ wellGradConst (lam / 2) Λ' C' := le_wellGradConst hlam2 hΛ'0.le
    calc ‖gradient V₀ x - gradient w x‖ ≤ ‖gradient V₀ x‖ + ‖gradient w x‖ := norm_sub_le _ _
      _ ≤ L₀ * bracket x + L * bracket x := by
          have := hgw x
          nlinarith
      _ = (L₀ + L) * bracket x := by ring
      _ ≤ wellGradConst (lam / 2) Λ' C' * bracket x :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end RieszPoincare.Providers.PFTR
