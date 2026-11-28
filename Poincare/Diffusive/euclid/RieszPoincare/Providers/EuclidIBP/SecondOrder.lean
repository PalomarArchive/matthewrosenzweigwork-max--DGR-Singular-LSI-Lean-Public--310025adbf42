import RieszPoincare.Providers.EuclidIBP.FlatSmooth
import RieszPoincare.Providers.EuclidIBP.SecondOrderGeneric
import RieszPoincare.Providers.EuclidIBP.Corollaries

/-!
# eq:general-second for the singular Euclidean Gibbs law

The Gibbs density is `ρ = σ²` with `σ = gibbsHalf` (the same construction at half coupling and
half potential), which is `C²` for `V ∈ C²` because the flat pair factor is `C^n`; and
`Dσ = -(σ/2) DU` at every configuration.  `weighted_second_order` then gives

  `E[h²(D_Y div Y - D_Y² U)] = E[(D_Y h)²] - E[(D_Y h + h(div Y - D_Y U))²] ≤ E[(D_Y h)²]`

for any `C²` configuration field `Y` (and, specialised to `Y_i = v(x_i)`, source L352–L360),
with every integrand proved `P`-integrable.
-/

open MeasureTheory Measure Filter Topology

namespace RieszPoincare.EuclidIBP

variable {d N : ℕ}

/-- `√ρ`: the Gibbs density at half coupling and half potential. -/
noncomputable def gibbsHalf (d N : ℕ) (V : OneParticle d → ℝ) (s coupling : ℝ)
    (X : ParticleConfig d N) : ℝ :=
  √((GibbsPartition (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0)⁻¹) *
    ((∏ i, √((ReferencePartition V (fun _ => 1))⁻¹) * Real.exp (-V (ParticlePosition X i) / 2)) *
      InteractionWeight s (coupling / 2) 0 X)

lemma interactionWeight_half_sq (s coupling : ℝ) (X : ParticleConfig d N) :
    InteractionWeight s (coupling / 2) 0 X ^ 2 = InteractionWeight s coupling 0 X := by
  unfold InteractionWeight
  by_cases hc0 : coupling = 0
  · subst hc0; simp
  · have hc2 : coupling / 2 ≠ 0 := by positivity
    simp only [hc0, hc2, if_false]
    split_ifs
    · simp
    · rw [sq, ← Real.exp_add]
      congr 1
      unfold PairInteraction
      ring

lemma gibbsHalf_sq (V : OneParticle d → ℝ) (s coupling : ℝ) (X : ParticleConfig d N) :
    gibbsHalf d N V s coupling X ^ 2 = gibbsDensity d N V s coupling X := by
  have hZ : 0 ≤ (ReferencePartition V (fun _ : OneParticle d => (1 : ℝ)))⁻¹ :=
    inv_nonneg.mpr (integral_nonneg fun y => by positivity)
  have hZg := inv_nonneg.mpr (gibbsPartition_nonneg (N := N) V s coupling)
  unfold gibbsHalf gibbsDensity refDensity
  rw [mul_pow, mul_pow, Real.sq_sqrt hZg, interactionWeight_half_sq, ← Finset.prod_pow]
  have : ∀ i : Fin N, (√((ReferencePartition V (fun _ => 1))⁻¹) *
      Real.exp (-V (ParticlePosition X i) / 2)) ^ 2 =
      (ReferencePartition V (fun _ => 1))⁻¹ * (1 * Real.exp (-V (ParticlePosition X i))) := by
    intro i
    rw [mul_pow, Real.sq_sqrt hZ, sq, ← Real.exp_add]
    ring_nf
  simp only [this]
  ring

lemma gibbsHalf_nonneg (V : OneParticle d → ℝ) (s coupling : ℝ) (X : ParticleConfig d N) :
    0 ≤ gibbsHalf d N V s coupling X := by
  unfold gibbsHalf
  have := interactionWeight_nonneg (N := N) s (coupling / 2) X
  have hp : 0 ≤ ∏ i, √((ReferencePartition V (fun _ => 1))⁻¹) *
      Real.exp (-V (ParticlePosition X i) / 2) :=
    Finset.prod_nonneg fun i _ => by positivity
  positivity

theorem contDiff_gibbsHalf {V : OneParticle d → ℝ} (hV : ContDiff ℝ 2 V) {s coupling : ℝ}
    (hs : 0 < s) (hc : 0 ≤ coupling) (hN : 0 < N) :
    ContDiff ℝ 2 (gibbsHalf d N V s coupling) := by
  obtain ⟨W, hW, hIW⟩ := interactionWeight_eq_cases_nat (d := d) (N := N) hs
    (by positivity : 0 ≤ coupling / 2) hN 2
  have : gibbsHalf d N V s coupling = fun X =>
      √((GibbsPartition (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0)⁻¹) *
        ((∏ i, √((ReferencePartition V (fun _ => 1))⁻¹) *
          Real.exp (-V (ParticlePosition X i) / 2)) * W X) := by
    funext X; simp only [gibbsHalf, hIW]
  rw [this]
  refine contDiff_const.mul (ContDiff.mul (contDiff_prod fun i _ => ?_) hW)
  exact contDiff_const.mul (((hV.comp (posCLM d N i).contDiff).neg.div_const 2).exp)

/-- `Dσ = -(σ/2) DU` at every configuration. -/
theorem fderiv_gibbsHalf {V : OneParticle d → ℝ} (hV : ContDiff ℝ 2 V) {s coupling : ℝ}
    (hs : 0 < s) (hc : 0 ≤ coupling) (hN : 0 < N) (X : ParticleConfig d N) :
    fderiv ℝ (gibbsHalf d N V s coupling) X =
      -(gibbsHalf d N V s coupling X / 2) • fderiv ℝ (gibbsEnergy d N V s coupling) X := by
  set σ := gibbsHalf d N V s coupling
  have hσd : DifferentiableAt ℝ σ X :=
    (contDiff_gibbsHalf hV hs hc hN).differentiable two_ne_zero X
  have hρ := fderiv_gibbsDensity (hV.of_le one_le_two) s coupling X
  have hρσ : gibbsDensity d N V s coupling = fun X => σ X ^ 2 :=
    funext fun X => (gibbsHalf_sq V s coupling X).symm
  have hsq : HasFDerivAt (fun X => σ X ^ 2) _ X := hσd.hasFDerivAt.pow 2
  rw [hρσ, hsq.fderiv] at hρ
  by_cases h0 : σ X = 0
  · have hmin : IsLocalMin σ X := Eventually.of_forall fun Y => by
      rw [h0]; exact gibbsHalf_nonneg V s coupling Y
    rw [hmin.fderiv_eq_zero, h0]; simp
  · ext v
    have hv := congrArg (fun L => L v) hρ
    simp only [_root_.smul_apply, smul_eq_mul] at hv ⊢
    push_cast at hv
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero h0)
    linear_combination hv

/-- **eq:general-second for a general `C²` configuration field** (Euclidean law). -/
theorem gibbs_eq_general_second_general_field (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (V : OneParticle d → ℝ) (hV : ContDiff ℝ 2 V)
    (h : ParticleConfig d N → ℝ) (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h)
    (Y : ParticleConfig d N → ParticleConfig d N) (hY : ContDiff ℝ 2 Y) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0
    let U : ParticleConfig d N → ℝ := fun X =>
      ∑ i, V (ParticlePosition X i) + PairInteraction s coupling 0 X
    let divY : ParticleConfig d N → ℝ := fun X =>
      ∑ k, (fderiv ℝ Y X (EuclideanSpace.single k 1)) k
    let DYU : ParticleConfig d N → ℝ := fun X => fderiv ℝ U X (Y X)
    Integrable (fun X => h X ^ 2 * (fderiv ℝ divY X (Y X) - fderiv ℝ DYU X (Y X))) P ∧
    Integrable (fun X => fderiv ℝ h X (Y X) ^ 2) P ∧
    Integrable (fun X => (fderiv ℝ h X (Y X) + h X * (divY X - DYU X)) ^ 2) P ∧
    ∫ X, h X ^ 2 * (fderiv ℝ divY X (Y X) - fderiv ℝ DYU X (Y X)) ∂P =
      ∫ X, fderiv ℝ h X (Y X) ^ 2 ∂P -
        ∫ X, (fderiv ℝ h X (Y X) + h X * (divY X - DYU X)) ^ 2 ∂P ∧
    ∫ X, h X ^ 2 * (fderiv ℝ divY X (Y X) - fderiv ℝ DYU X (Y X)) ∂P ≤
      ∫ X, fderiv ℝ h X (Y X) ^ 2 ∂P := by
  intro P U divY DYU
  set σ := gibbsHalf d N V s coupling with hσdef
  set ρ := gibbsDensity d N V s coupling with hρdef
  have hP : P = (configHaar d N).withDensity fun X => ENNReal.ofReal (ρ X) :=
    gibbsLaw_eq_withDensity V hV.continuous hs hc hN
  have hσ : ContDiff ℝ 2 σ := contDiff_gibbsHalf hV hs hc hN
  have hρ : ContDiff ℝ 1 ρ := contDiff_gibbsDensity (hV.of_le one_le_two) hs hc hN
  have hρ0 : ∀ X, 0 ≤ ρ X := gibbsDensity_nonneg V s coupling
  have hρm : Measurable ρ := hρ.continuous.measurable
  have hρσ : ∀ X, ρ X = σ X ^ 2 := fun X => (gibbsHalf_sq V s coupling X).symm
  have hrel : ∀ X, fderiv ℝ σ X = -(σ X / 2) • fderiv ℝ (gibbsEnergy d N V s coupling) X :=
    fderiv_gibbsHalf hV hs hc hN
  have hY1 : ContDiff ℝ 1 Y := hY.of_le one_le_two
  obtain ⟨i1, i2, i3, heq⟩ := weighted_second_order (μ := configHaar d N) hσ hh hhc hY
  have e1 : (fun X => ρ X * (h X ^ 2 * (fderiv ℝ divY X (Y X) - fderiv ℝ DYU X (Y X)))) =
      fun X => σ X ^ 2 * h X ^ 2 * dD (cdiv Y) Y X -
        h X ^ 2 * (2 * dD σ Y X ^ 2 - 2 * σ X * dD (dD σ Y) Y X) := by
    funext X
    have := sigma_sq_dD_dD_U hσ hY1 hrel X
    have hA : fderiv ℝ divY X (Y X) = dD (cdiv Y) Y X := rfl
    have hB : fderiv ℝ DYU X (Y X) = dD (dD (gibbsEnergy d N V s coupling) Y) Y X := rfl
    rw [hρσ, hA, hB]
    linear_combination (-h X ^ 2) * this
  have e2 : (fun X => ρ X * fderiv ℝ h X (Y X) ^ 2) = fun X => σ X ^ 2 * dD h Y X ^ 2 := by
    funext X; rw [hρσ]; rfl
  have e3 : (fun X => ρ X * (fderiv ℝ h X (Y X) + h X * (divY X - DYU X)) ^ 2) =
      fun X => (σ X * dD h Y X + h X * (σ X * cdiv Y X + 2 * dD σ Y X)) ^ 2 := by
    funext X
    have := sigma_dD_U (U := gibbsEnergy d N V s coupling) (Y := Y) hrel X
    have hC : DYU X = dD (gibbsEnergy d N V s coupling) Y X := rfl
    have hD : divY X = cdiv Y X := rfl
    have hE : fderiv ℝ h X (Y X) = dD h Y X := rfl
    rw [hρσ, hC, hD, hE]
    linear_combination (-h X * (2 * (σ X * dD h Y X + h X * σ X * cdiv Y X) -
      h X * σ X * dD (gibbsEnergy d N V s coupling) Y X + 2 * h X * dD σ Y X)) * this
  rw [hP, integrable_withDensity_ofReal hρm hρ0, integrable_withDensity_ofReal hρm hρ0,
    integrable_withDensity_ofReal hρm hρ0, integral_withDensity_ofReal hρm hρ0,
    integral_withDensity_ofReal hρm hρ0, integral_withDensity_ofReal hρm hρ0, e1, e2, e3]
  refine ⟨i1, i2, i3, heq, ?_⟩
  rw [heq]
  have : 0 ≤ ∫ X, (σ X * dD h Y X + h X * (σ X * cdiv Y X + 2 * dD σ Y X)) ^ 2
      ∂(configHaar d N) := integral_nonneg fun X => sq_nonneg _
  linarith

/-- **eq:general-second** for the common deformation `Y_i = v(x_i)` (source L352–L360):
`E[h²(D_v div_{X_N} D_v - D_v² U)] = E[|D_v h|² - |D_v h + h(div_{X_N} D_v - D_v U)|²]
 ≤ E[|D_v h|²]`, with `div_{X_N} D_v = Σ_i div v(x_i)`. -/
theorem gibbs_eq_general_second_common (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) (V : OneParticle d → ℝ) (hV : ContDiff ℝ 2 V)
    (h : ParticleConfig d N → ℝ) (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h)
    (v : OneParticle d → OneParticle d) (hv : ContDiff ℝ 2 v) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0
    let U : ParticleConfig d N → ℝ := fun X =>
      ∑ i, V (ParticlePosition X i) + PairInteraction s coupling 0 X
    let divDv : ParticleConfig d N → ℝ := fun X =>
      ∑ i, ∑ k, (fderiv ℝ v (ParticlePosition X i) (EuclideanSpace.single k 1)) k
    let DvU : ParticleConfig d N → ℝ := fun X => fderiv ℝ U X (commonField v X)
    ∫ X, h X ^ 2 * (fderiv ℝ divDv X (commonField v X) -
        fderiv ℝ DvU X (commonField v X)) ∂P =
      ∫ X, fderiv ℝ h X (commonField v X) ^ 2 ∂P -
        ∫ X, (fderiv ℝ h X (commonField v X) + h X * (divDv X - DvU X)) ^ 2 ∂P ∧
    ∫ X, h X ^ 2 * (fderiv ℝ divDv X (commonField v X) -
        fderiv ℝ DvU X (commonField v X)) ∂P ≤
      ∫ X, fderiv ℝ h X (commonField v X) ^ 2 ∂P := by
  intro P U divDv DvU
  have hY : ContDiff ℝ 2 (commonField (N := N) v) :=
    (configEquiv d N).contDiff.comp (contDiff_pi.mpr fun i => hv.comp (posCLM d N i).contDiff)
  obtain ⟨-, -, -, h4, h5⟩ :=
    gibbs_eq_general_second_general_field hN hs hc V hV h hh hhc _ hY
  have hdivX : ∀ X, ∑ k, (fderiv ℝ (commonField (N := N) v) X
      (EuclideanSpace.single k 1)) k = divDv X :=
    fun X => div_commonField (hv.of_le one_le_two) X
  simp only [hdivX] at h4 h5
  exact ⟨h4, h5⟩

end RieszPoincare.EuclidIBP
