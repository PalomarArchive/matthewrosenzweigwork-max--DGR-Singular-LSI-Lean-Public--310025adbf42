import RieszPoincare.Providers.WholeTail.Kraichnan.ParamSecondOrder
import RieszPoincare.Providers.EuclidIBP.SecondOrder

/-!
# The parameter-integrated second-order identity under the Gibbs law (P-form)

Item (2) of the Kraichnan route: `param_second_order` (σ-form, base measure `configHaar`,
`σ = gibbsHalf`) is converted to the Gibbs law `P = configHaar.withDensity ρ`, `ρ = σ²`, using the
audited pointwise identities `sigma_sq_dD_dD_U`, `sigma_dD_U` (valid at every configuration),
for a jointly `C²` family `Y_k = F(k, ·)` and a compact parameter set `S`:

  `E_P[∫_S H²(D_{Y_k} div Y_k − D_{Y_k}² U)] = E_P[∫_S (D_{Y_k}H)²]
      − E_P[∫_S (D_{Y_k}H + H(div Y_k − D_{Y_k}U))²]`,

with all three `X ↦ ∫_S …` integrands `P`-integrable.  The summed version over a finite family
of such parameter fields (`(m,c) ∈ Fin (n+1) × Bool` in the application) follows by linearity.
-/

open MeasureTheory Set Filter Topology Function
open RieszPoincare.EuclidIBP

namespace RieszPoincare.WholeTail.Kraichnan

variable {d N : ℕ} {κ : Type*} [Fintype κ]

local notation "Kp" => EuclideanSpace ℝ κ

/-- P-form integrand `H²(D_Y div Y − D_Y² U)`. -/
noncomputable def gLP (U H : ParticleConfig d N → ℝ) (Y : ParticleConfig d N → ParticleConfig d N)
    (X : ParticleConfig d N) : ℝ :=
  H X ^ 2 * (dD (cdiv Y) Y X - dD (dD U Y) Y X)

/-- P-form integrand `(D_Y H)²`. -/
noncomputable def gR1 (H : ParticleConfig d N → ℝ) (Y : ParticleConfig d N → ParticleConfig d N)
    (X : ParticleConfig d N) : ℝ :=
  dD H Y X ^ 2

/-- P-form integrand `(D_Y H + H(div Y − D_Y U))²`. -/
noncomputable def gR2 (U H : ParticleConfig d N → ℝ) (Y : ParticleConfig d N → ParticleConfig d N)
    (X : ParticleConfig d N) : ℝ :=
  (dD H Y X + H X * (cdiv Y X - dD U Y X)) ^ 2

/-- **Parameter-integrated eq:general-second under the Gibbs law** (P-form). -/
theorem param_gibbs_second_order (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    (V : OneParticle d → ℝ) (hV : ContDiff ℝ 2 V) {S : Set Kp} (hS : IsCompact S)
    {H : ParticleConfig d N → ℝ} (hH : ContDiff ℝ 1 H) (hHc : HasCompactSupport H)
    {F : Kp × ParticleConfig d N → ParticleConfig d N} (hF : ContDiff ℝ 2 F) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0
    let U := gibbsEnergy d N V s coupling
    Integrable (fun X => ∫ k in S, gLP U H (fun X => F (k, X)) X) P ∧
    Integrable (fun X => ∫ k in S, gR1 H (fun X => F (k, X)) X) P ∧
    Integrable (fun X => ∫ k in S, gR2 U H (fun X => F (k, X)) X) P ∧
    ∫ X, (∫ k in S, gLP U H (fun X => F (k, X)) X) ∂P =
      ∫ X, (∫ k in S, gR1 H (fun X => F (k, X)) X) ∂P -
        ∫ X, (∫ k in S, gR2 U H (fun X => F (k, X)) X) ∂P ∧
    (∀ᵐ X ∂P, IntegrableOn (fun k => gLP U H (fun X => F (k, X)) X) S ∧
      IntegrableOn (fun k => gR1 H (fun X => F (k, X)) X) S ∧
      IntegrableOn (fun k => gR2 U H (fun X => F (k, X)) X) S) := by
  intro P U
  set σ := gibbsHalf d N V s coupling with hσdef
  set ρ := gibbsDensity d N V s coupling with hρdef
  have hP : P = (configHaar d N).withDensity fun X => ENNReal.ofReal (ρ X) :=
    gibbsLaw_eq_withDensity V hV.continuous hs hc hN
  have hσ : ContDiff ℝ 2 σ := contDiff_gibbsHalf hV hs hc hN
  have hρ : ContDiff ℝ 1 ρ := contDiff_gibbsDensity (hV.of_le one_le_two) hs hc hN
  have hρ0 : ∀ X, 0 ≤ ρ X := gibbsDensity_nonneg V s coupling
  have hρm : Measurable ρ := hρ.continuous.measurable
  have hρσ : ∀ X, ρ X = σ X ^ 2 := fun X => (gibbsHalf_sq V s coupling X).symm
  have hrel : ∀ X, fderiv ℝ σ X = -(σ X / 2) • fderiv ℝ U X := fderiv_gibbsHalf hV hs hc hN
  have hY1 : ∀ k, ContDiff ℝ 1 (fun X => F (k, X)) := fun k =>
    (hF.comp (contDiff_const.prodMk contDiff_id)).of_le one_le_two
  obtain ⟨iL, iR₁, iR₂, heq⟩ := param_second_order (μ := configHaar d N) hS hσ hH hHc hF
  simp only at iL iR₁ iR₂ heq
  -- pointwise conversions σ-form ← ρ · P-form
  have e1 : ∀ k X, ρ X * gLP U H (fun X => F (k, X)) X =
      σ X ^ 2 * H X ^ 2 * dD (cdiv fun X => F (k, X)) (fun X => F (k, X)) X -
        H X ^ 2 * (2 * dD σ (fun X => F (k, X)) X ^ 2 -
          2 * σ X * dD (dD σ (fun X => F (k, X))) (fun X => F (k, X)) X) := by
    intro k X
    have := sigma_sq_dD_dD_U hσ (hY1 k) hrel X
    rw [hρσ]; unfold gLP
    linear_combination (-H X ^ 2) * this
  have e2 : ∀ k X, ρ X * gR1 H (fun X => F (k, X)) X =
      σ X ^ 2 * dD H (fun X => F (k, X)) X ^ 2 := by
    intro k X; rw [hρσ]; rfl
  have e3 : ∀ k X, ρ X * gR2 U H (fun X => F (k, X)) X =
      (σ X * dD H (fun X => F (k, X)) X + H X * (σ X * cdiv (fun X => F (k, X)) X +
        2 * dD σ (fun X => F (k, X)) X)) ^ 2 := by
    intro k X
    have := sigma_dD_U (U := U) (Y := fun X => F (k, X)) hrel X
    rw [hρσ]; unfold gR2
    set Y : ParticleConfig d N → ParticleConfig d N := fun X => F (k, X)
    linear_combination (-H X * (2 * (σ X * dD H Y X + H X * σ X * cdiv Y X) -
      H X * σ X * dD U Y X + 2 * H X * dD σ Y X)) * this
  have m1 : ∀ X, ρ X * ∫ k in S, gLP U H (fun X => F (k, X)) X =
      ∫ k in S, (σ X ^ 2 * H X ^ 2 * dD (cdiv fun X => F (k, X)) (fun X => F (k, X)) X -
        H X ^ 2 * (2 * dD σ (fun X => F (k, X)) X ^ 2 -
          2 * σ X * dD (dD σ (fun X => F (k, X))) (fun X => F (k, X)) X)) := by
    intro X; rw [← integral_const_mul]; simp_rw [e1]
  have m2 : ∀ X, ρ X * ∫ k in S, gR1 H (fun X => F (k, X)) X =
      ∫ k in S, σ X ^ 2 * dD H (fun X => F (k, X)) X ^ 2 := by
    intro X; rw [← integral_const_mul]; simp_rw [e2]
  have m3 : ∀ X, ρ X * ∫ k in S, gR2 U H (fun X => F (k, X)) X =
      ∫ k in S, (σ X * dD H (fun X => F (k, X)) X + H X * (σ X * cdiv (fun X => F (k, X)) X +
        2 * dD σ (fun X => F (k, X)) X)) ^ 2 := by
    intro X; rw [← integral_const_mul]; simp_rw [e3]
  -- a.e. slice integrability
  have hPac : P ≪ configHaar d N := by rw [hP]; exact withDensity_absolutelyContinuous _ _
  have hpos : ∀ᵐ X ∂P, ρ X ≠ 0 := by
    rw [hP, ae_iff]
    simp only [ne_eq, not_not]
    rw [withDensity_apply _ (measurableSet_eq_fun hρm measurable_const)]
    refine (setLIntegral_congr_fun (measurableSet_eq_fun hρm measurable_const) ?_).trans
      (lintegral_zero)
    intro X hX; simp only [mem_setOf_eq] at hX; simp [hX]
  have hsl : ∀ᵐ X ∂P, IntegrableOn (fun k => gLP U H (fun X => F (k, X)) X) S ∧
      IntegrableOn (fun k => gR1 H (fun X => F (k, X)) X) S ∧
      IntegrableOn (fun k => gR2 U H (fun X => F (k, X)) X) S := by
    filter_upwards [hpos, hPac.ae_le iL.prod_left_ae, hPac.ae_le iR₁.prod_left_ae,
      hPac.ae_le iR₂.prod_left_ae] with X hX h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · refine (h1.const_mul (ρ X)⁻¹).congr (Eventually.of_forall fun k => ?_)
      simp only [uncurry]; rw [← e1, ← mul_assoc, inv_mul_cancel₀ hX, one_mul]
    · refine (h2.const_mul (ρ X)⁻¹).congr (Eventually.of_forall fun k => ?_)
      simp only [uncurry]; rw [← e2, ← mul_assoc, inv_mul_cancel₀ hX, one_mul]
    · refine (h3.const_mul (ρ X)⁻¹).congr (Eventually.of_forall fun k => ?_)
      simp only [uncurry]; rw [← e3, ← mul_assoc, inv_mul_cancel₀ hX, one_mul]
  suffices hmain : Integrable (fun X => ∫ k in S, gLP U H (fun X => F (k, X)) X) P ∧
      Integrable (fun X => ∫ k in S, gR1 H (fun X => F (k, X)) X) P ∧
      Integrable (fun X => ∫ k in S, gR2 U H (fun X => F (k, X)) X) P ∧
      ∫ X, (∫ k in S, gLP U H (fun X => F (k, X)) X) ∂P =
        ∫ X, (∫ k in S, gR1 H (fun X => F (k, X)) X) ∂P -
          ∫ X, (∫ k in S, gR2 U H (fun X => F (k, X)) X) ∂P from
    ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2, hsl⟩
  rw [hP, integrable_withDensity_ofReal hρm hρ0, integrable_withDensity_ofReal hρm hρ0,
    integrable_withDensity_ofReal hρm hρ0, integral_withDensity_ofReal hρm hρ0,
    integral_withDensity_ofReal hρm hρ0, integral_withDensity_ofReal hρm hρ0]
  simp_rw [m1, m2, m3]
  exact ⟨iL.integral_prod_right, iR₁.integral_prod_right, iR₂.integral_prod_right, heq⟩

end RieszPoincare.WholeTail.Kraichnan
