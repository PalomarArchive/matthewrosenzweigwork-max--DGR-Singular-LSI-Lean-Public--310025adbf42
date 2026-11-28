import RieszPoincare.Providers.EuclidIBP.IBP

/-!
# Generic second-order weighted integration by parts

For a Haar measure `μ` on `EuclideanSpace ℝ ι`, a `C²` weight `σ ≥ 0` (the density is `σ²`),
a `C²` field `Y` and a `C¹` compactly supported `h`, two applications of `weighted_ibp` give

  `∫ σ²h² D_Y div Y - ∫ h² (2n² - 2σ D_Y n) = ∫ σ² (D_Y h)² - ∫ (σ D_Y h + h(σ div Y + 2n))²`

with `n = D_Y σ`; every integrand is continuous with compact support.
If moreover `Dσ = -(σ/2) DU` everywhere, then `σ D_Y U = -2n` and `σ² D_Y² U = 2n² - 2σ D_Y n`
**at every point**, which turns the above into eq:general-second.
-/

open MeasureTheory Measure Filter Topology

namespace RieszPoincare.EuclidIBP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι

/-- Directional derivative `D_Y f`. -/
noncomputable def dD (f : E → ℝ) (Y : E → E) (X : E) : ℝ := fderiv ℝ f X (Y X)

/-- Configuration divergence `Σ_k ∂_k Y_k`. -/
noncomputable def cdiv (Y : E → E) (X : E) : ℝ :=
  ∑ k, (fderiv ℝ Y X (EuclideanSpace.single k 1)) k

omit [DecidableEq ι] in
lemma contDiff_dD {f : E → ℝ} {Y : E → E} (hf : ContDiff ℝ 2 f) (hY : ContDiff ℝ 1 Y) :
    ContDiff ℝ 1 (dD f Y) :=
  (hf.fderiv_right (m := 1) le_rfl).clm_apply hY

lemma contDiff_cdiv {Y : E → E} (hY : ContDiff ℝ 2 Y) : ContDiff ℝ 1 (cdiv Y) := by
  unfold cdiv
  refine ContDiff.sum fun k _ => ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
    ((hY.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)

omit [DecidableEq ι] in
lemma second_order_algebra {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {σ n Dn h Dh dv Ddv : E → ℝ} (hσ : Continuous σ) (hn : Continuous n) (hDn : Continuous Dn)
    (hhC : Continuous h) (hDh : Continuous Dh) (hdv : Continuous dv) (hDdv : Continuous Ddv)
    (hhc : HasCompactSupport h) (hh0 : ∀ X, X ∉ tsupport h → h X = 0)
    (hDh0 : ∀ X, X ∉ tsupport h → Dh X = 0)
    (hI : ∫ X, σ X ^ 2 * (2 * h X * Dh X * dv X + h X ^ 2 * Ddv X) ∂μ =
      -∫ X, h X ^ 2 * dv X * (σ X ^ 2 * dv X + 2 * σ X * n X) ∂μ)
    (hII : ∫ X, 2 * σ X * n X * (2 * h X * Dh X) ∂μ =
      -∫ X, h X ^ 2 * (2 * σ X * n X * dv X + (2 * n X * n X + 2 * σ X * Dn X)) ∂μ) :
    Integrable (fun X => σ X ^ 2 * h X ^ 2 * Ddv X - h X ^ 2 * (2 * n X ^ 2 - 2 * σ X * Dn X))
      μ ∧
    Integrable (fun X => σ X ^ 2 * Dh X ^ 2) μ ∧
    Integrable (fun X => (σ X * Dh X + h X * (σ X * dv X + 2 * n X)) ^ 2) μ ∧
    ∫ X, (σ X ^ 2 * h X ^ 2 * Ddv X - h X ^ 2 * (2 * n X ^ 2 - 2 * σ X * Dn X)) ∂μ =
      ∫ X, σ X ^ 2 * Dh X ^ 2 ∂μ -
        ∫ X, (σ X * Dh X + h X * (σ X * dv X + 2 * n X)) ^ 2 ∂μ := by
  have I : ∀ F : E → ℝ, Continuous F → (∀ X, X ∉ tsupport h → F X = 0) → Integrable F μ :=
    fun F hF hv => integrable_of_vanish hhc hF hv
  have iL : Integrable (fun X => σ X ^ 2 * h X ^ 2 * Ddv X -
      h X ^ 2 * (2 * n X ^ 2 - 2 * σ X * Dn X)) μ :=
    I _ (by fun_prop) fun X hX => by simp [hh0 X hX]
  have iR1 : Integrable (fun X => σ X ^ 2 * Dh X ^ 2) μ :=
    I _ (by fun_prop) fun X hX => by simp [hDh0 X hX]
  have iR2 : Integrable (fun X => (σ X * Dh X + h X * (σ X * dv X + 2 * n X)) ^ 2) μ :=
    I _ (by fun_prop) fun X hX => by simp [hh0 X hX, hDh0 X hX]
  have ia1 : Integrable (fun X => σ X ^ 2 * (2 * h X * Dh X * dv X + h X ^ 2 * Ddv X)) μ :=
    I _ (by fun_prop) fun X hX => by simp [hh0 X hX]
  have ib1 : Integrable (fun X => h X ^ 2 * dv X * (σ X ^ 2 * dv X + 2 * σ X * n X)) μ :=
    I _ (by fun_prop) fun X hX => by simp [hh0 X hX]
  have ia2 : Integrable (fun X => 2 * σ X * n X * (2 * h X * Dh X)) μ :=
    I _ (by fun_prop) fun X hX => by simp [hh0 X hX]
  have ib2 : Integrable (fun X => h X ^ 2 * (2 * σ X * n X * dv X +
      (2 * n X * n X + 2 * σ X * Dn X))) μ :=
    I _ (by fun_prop) fun X hX => by simp [hh0 X hX]
  refine ⟨iL, iR1, iR2, ?_⟩
  have iS : Integrable (fun X => σ X ^ 2 * Dh X ^ 2 -
      (σ X * Dh X + h X * (σ X * dv X + 2 * n X)) ^ 2) μ := iR1.sub iR2
  have i1 : Integrable (fun X => σ X ^ 2 * (2 * h X * Dh X * dv X + h X ^ 2 * Ddv X) +
      h X ^ 2 * dv X * (σ X ^ 2 * dv X + 2 * σ X * n X)) μ := ia1.add ib1
  have i2 : Integrable (fun X => 2 * σ X * n X * (2 * h X * Dh X) +
      h X ^ 2 * (2 * σ X * n X * dv X + (2 * n X * n X + 2 * σ X * Dn X))) μ := ia2.add ib2
  have i12 : Integrable (fun X => (σ X ^ 2 * (2 * h X * Dh X * dv X + h X ^ 2 * Ddv X) +
      h X ^ 2 * dv X * (σ X ^ 2 * dv X + 2 * σ X * n X)) +
      (2 * σ X * n X * (2 * h X * Dh X) +
      h X ^ 2 * (2 * σ X * n X * dv X + (2 * n X * n X + 2 * σ X * Dn X)))) μ := i1.add i2
  have key : ∫ X, (σ X ^ 2 * h X ^ 2 * Ddv X - h X ^ 2 * (2 * n X ^ 2 - 2 * σ X * Dn X)) ∂μ =
      ∫ X, ((σ X ^ 2 * Dh X ^ 2 - (σ X * Dh X + h X * (σ X * dv X + 2 * n X)) ^ 2) +
        ((σ X ^ 2 * (2 * h X * Dh X * dv X + h X ^ 2 * Ddv X) +
          h X ^ 2 * dv X * (σ X ^ 2 * dv X + 2 * σ X * n X)) +
        (2 * σ X * n X * (2 * h X * Dh X) +
          h X ^ 2 * (2 * σ X * n X * dv X + (2 * n X * n X + 2 * σ X * Dn X))))) ∂μ := by
    congr 1; funext X; ring
  rw [integral_add iS i12, integral_sub iR1 iR2, integral_add i1 i2, integral_add ia1 ib1,
    integral_add ia2 ib2, hI, hII] at key
  linarith

/-- Generic second-order weighted IBP (weight `σ²`). -/
theorem weighted_second_order {μ : Measure E} [μ.IsAddHaarMeasure] {σ h : E → ℝ} {Y : E → E}
    (hσ : ContDiff ℝ 2 σ) (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h)
    (hY : ContDiff ℝ 2 Y) :
    Integrable (fun X => σ X ^ 2 * h X ^ 2 * dD (cdiv Y) Y X -
      h X ^ 2 * (2 * dD σ Y X ^ 2 - 2 * σ X * dD (dD σ Y) Y X)) μ ∧
    Integrable (fun X => σ X ^ 2 * dD h Y X ^ 2) μ ∧
    Integrable (fun X => (σ X * dD h Y X + h X * (σ X * cdiv Y X + 2 * dD σ Y X)) ^ 2) μ ∧
    ∫ X, (σ X ^ 2 * h X ^ 2 * dD (cdiv Y) Y X -
      h X ^ 2 * (2 * dD σ Y X ^ 2 - 2 * σ X * dD (dD σ Y) Y X)) ∂μ =
      ∫ X, σ X ^ 2 * dD h Y X ^ 2 ∂μ -
        ∫ X, (σ X * dD h Y X + h X * (σ X * cdiv Y X + 2 * dD σ Y X)) ^ 2 ∂μ := by
  have hY1 : ContDiff ℝ 1 Y := hY.of_le one_le_two
  have hσ1 : ContDiff ℝ 1 σ := hσ.of_le one_le_two
  have hn : ContDiff ℝ 1 (dD σ Y) := contDiff_dD hσ hY1
  have hdv : ContDiff ℝ 1 (cdiv Y) := contDiff_cdiv hY
  have hfz : ∀ X, X ∉ tsupport h → h X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  have cD : ∀ {f : E → ℝ}, ContDiff ℝ 1 f → Continuous (dD f Y) := fun hf =>
    (hf.continuous_fderiv one_ne_zero).clm_apply hY1.continuous
  have dA : ∀ {f : E → ℝ}, ContDiff ℝ 1 f → ∀ X, HasFDerivAt f (fderiv ℝ f X) X :=
    fun hf X => (hf.differentiable one_ne_zero X).hasFDerivAt
  -- derivative computations
  have hD1 : ∀ X, fderiv ℝ (fun X => h X ^ 2 * cdiv Y X) X (Y X) =
      2 * h X * dD h Y X * cdiv Y X + h X ^ 2 * dD (cdiv Y) Y X := by
    intro X
    have hm : HasFDerivAt (fun X => h X ^ 2 * cdiv Y X) _ X := ((dA hh X).pow 2).mul (dA hdv X)
    rw [hm.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dD]
    push_cast; ring
  have hD2 : ∀ X, fderiv ℝ (fun X => σ X ^ 2) X (Y X) = 2 * σ X * dD σ Y X := by
    intro X
    rw [((dA hσ1 X).pow 2).fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, dD]
    push_cast; ring
  have hD3 : ∀ X, fderiv ℝ (fun X => h X ^ 2) X (Y X) = 2 * h X * dD h Y X := by
    intro X
    rw [((dA hh X).pow 2).fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, dD]
    push_cast; ring
  have hD4 : ∀ X, fderiv ℝ (fun X => 2 * σ X * dD σ Y X) X (Y X) =
      2 * dD σ Y X * dD σ Y X + 2 * σ X * dD (dD σ Y) Y X := by
    intro X
    have hm : HasFDerivAt (fun X => 2 * σ X * dD σ Y X) _ X :=
      (((dA hσ1 X).const_mul 2)).mul (dA hn X)
    rw [hm.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dD]
    ring
  have hf1 : ContDiff ℝ 1 (fun X => h X ^ 2 * cdiv Y X) := (hh.pow 2).mul hdv
  have hf1c : HasCompactSupport (fun X => h X ^ 2 * cdiv Y X) := by
    have h2c : HasCompactSupport (fun X => h X ^ 2) :=
      hhc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
    exact h2c.mul_right
  have hf2 : ContDiff ℝ 1 (fun X => h X ^ 2) := hh.pow 2
  have hf2c : HasCompactSupport (fun X => h X ^ 2) :=
    hhc.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have hρ1 : ContDiff ℝ 1 (fun X => σ X ^ 2) := hσ1.pow 2
  have hρ2 : ContDiff ℝ 1 (fun X => 2 * σ X * dD σ Y X) := (contDiff_const.mul hσ1).mul hn
  have h1 := weighted_ibp (μ := μ) hρ1 hf1 hf1c hY1
  have h2 := weighted_ibp (μ := μ) hρ2 hf2 hf2c hY1
  have hcd : ∀ X, ∑ k, ((fderiv ℝ Y X) (EuclideanSpace.single k 1)).ofLp k = cdiv Y X :=
    fun X => rfl
  simp only [hD1, hD2, hD3, hD4, hcd] at h1 h2
  exact second_order_algebra hσ.continuous hn.continuous (cD hn) hh.continuous (cD hh)
    hdv.continuous (cD hdv) hhc hfz
    (fun X hX => by simp [dD, fderiv_eq_zero_of_notMem_tsupport hX]) h1 h2

omit [Fintype ι] [DecidableEq ι] in
/-- If `Dσ = -(σ/2) DU` everywhere, then `σ D_Y U = -2 D_Y σ` everywhere. -/
lemma sigma_dD_U {σ U : E → ℝ} {Y : E → E}
    (hrel : ∀ X, fderiv ℝ σ X = -(σ X / 2) • fderiv ℝ U X) (X : E) :
    σ X * dD U Y X = -2 * dD σ Y X := by
  simp only [dD, hrel X, _root_.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- If `Dσ = -(σ/2) DU` everywhere and `σ ∈ C²`, then
`σ² D_Y(D_Y U) = 2 (D_Y σ)² - 2 σ D_Y(D_Y σ)` at **every** point (both sides vanish where
`σ = 0`). -/
lemma sigma_sq_dD_dD_U {σ U : E → ℝ} {Y : E → E} (hσ : ContDiff ℝ 2 σ) (hY : ContDiff ℝ 1 Y)
    (hrel : ∀ X, fderiv ℝ σ X = -(σ X / 2) • fderiv ℝ U X) (X : E) :
    σ X ^ 2 * dD (dD U Y) Y X = 2 * dD σ Y X ^ 2 - 2 * σ X * dD (dD σ Y) Y X := by
  have hrel' : ∀ X, σ X * dD U Y X = -2 * dD σ Y X := fun X => by
    simp only [dD, hrel X, _root_.smul_apply, smul_eq_mul]
    ring
  by_cases h0 : σ X = 0
  · have hn0 : dD σ Y X = 0 := by simp [dD, hrel X, h0]
    rw [h0, hn0]; ring
  · have hσ1 : ContDiff ℝ 1 σ := hσ.of_le one_le_two
    have hn : ContDiff ℝ 1 (dD σ Y) := contDiff_dD hσ hY
    have hσd : DifferentiableAt ℝ σ X := hσ1.differentiable one_ne_zero X
    have hnd : DifferentiableAt ℝ (dD σ Y) X := hn.differentiable one_ne_zero X
    -- `D_Y U = -2 n / σ` near `X`
    have hev : dD U Y =ᶠ[𝓝 X] fun X' => (-2 * dD σ Y X') * σ⁻¹ X' := by
      filter_upwards [hσ1.continuous.continuousAt.eventually_ne h0] with X' hX'
      have := hrel' X'
      simp only [Pi.inv_apply]
      field_simp
      linarith
    have hgd : DifferentiableAt ℝ (dD U Y) X :=
      (((hnd.const_mul (-2)).mul (hσd.inv h0))).congr_of_eventuallyEq hev
    have hprod : (fun X' => σ X' * dD U Y X') = fun X' => -2 * dD σ Y X' := funext hrel'
    have hder := congrArg (fun F => fderiv ℝ F X (Y X)) hprod
    have hm1 : HasFDerivAt (fun X' => σ X' * dD U Y X') _ X :=
      hσd.hasFDerivAt.mul hgd.hasFDerivAt
    have hm2 : HasFDerivAt (fun X' => -2 * dD σ Y X') _ X :=
      (hnd.hasFDerivAt).const_mul (-2)
    rw [hm1.fderiv, hm2.fderiv] at hder
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at hder
    have h3 : σ X * dD (dD U Y) Y X + dD U Y X * dD σ Y X = -2 * dD (dD σ Y) Y X := by
      simpa [dD] using hder
    have h4 := hrel' X
    have : σ X ^ 2 * dD (dD U Y) Y X =
        σ X * (σ X * dD (dD U Y) Y X + dD U Y X * dD σ Y X) -
          (σ X * dD U Y X) * dD σ Y X := by ring
    rw [this, h3, h4]; ring

end RieszPoincare.EuclidIBP
