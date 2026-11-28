import RieszPoincare.Providers.WSMobile.Basic

/-!
# The slot disintegration on `ℝ^d` (E-45): `wsSlot : WSSlotStmt`

Source L2493–L2494 ("Given the other mobile positions, the tagged law is `ν_Y`"): under
`P = κ gasW σ^{⊗N}`, `gasW(X) = gasW(Y) e^{-U_Y(x_i)}`, so label `i` has conditional law
`ν_Y = Z_Y^{-1} e^{-U_Y} σ` given `Y = X_{-i}` (`EuclidBulkCore.lintegral_gas_disint`, generic in
the probability `σ`).


`RieszPoincare/Providers/EuclidMobile/Slot.lean`
(sha256 `88991d5b218d51cd0c94328e5cb47326175ebbbb033c103d1fdfad4e449c6c76`, identical in
`frozen/euclid`).  Substitutions: `bulkSigma d N q ↦` an abstract probability `σ`;
`cubeLaw ↦ κ • (σ^{⊗N}).withDensity gasW` (so `cubeLaw_eq_smul` is dropped: the Gibbs form is
the hypothesis shape of `WSSlotStmt`); `tagLaw ↦ tagLawS σ`, `tagZ ↦ tagZs σ`;
`measurable_lintegral_tagLaw ↦ measurable_lintegral_tagLawS`, `tagLaw_update ↦ tagLawS_update`;
the premises `hd hs hq0 hq1 hqm hΩ` are dropped (only `0 ≤ b`, `0 ≤ β` are used).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.WSMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.TagEuclid
open RieszPoincare.Providers.WSLarge (tagZs)
open RieszPoincare.Providers.EuclidBulkCore (tagPot measurable_tagPot tagW_eq lintegral_gas_disint
  measurable_gasW' integrable_of_abs_le)
open RieszPoincare.Providers.EuclidCondVar (tagPot_nonneg')

/-- **Slot disintegration** of every Gibbs form `κ • gasW σ^{⊗N}` (L2493–L2494). -/
theorem wsSlot : WSSlotStmt := by
  intro d N σ hσ hN s b β hb hβ κ
  refine ⟨fun i X y => tagLawS_update σ s b β i X y,
    fun i φ hφ => measurable_lintegral_tagLawS σ s b β i measurable_id hφ, ?_⟩
  intro i R G hR hG hRi
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set θ : ℝ := β / ((n + 1 : ℕ) : ℝ) with hθ
  set T : (Fin (n + 1) → OneParticle d) → ℝ≥0∞ := fun X =>
    ∫⁻ x, G (Function.update X i x) ∂tagLawS σ s b β i X with hT
  have hTm : Measurable T := measurable_lintegral_tagLawS σ s b β i measurable_id
    (φ := fun p => G (Function.update p.1 i p.2)) (hG.comp measurable_update')
  have hTi : ∀ X y, T (Function.update X i y) = T X := by
    intro X y; simp only [hT, tagLawS_update, Function.update_idem]
  have hgm := measurable_gasW' (d := d) (N := n + 1) s b θ
  have hfib : ∀ Y : Fin n → OneParticle d,
      ∫⁻ x, tagW (rieszG s b) θ x Y * (R (ins i x Y) * T (ins i x Y)) ∂σ =
        ∫⁻ x, tagW (rieszG s b) θ x Y * (R (ins i x Y) * G (ins i x Y)) ∂σ := by
    intro Y
    set X₀ := ins i (0 : OneParticle d) Y with hX₀
    have hins : ∀ x, ins i x Y = Function.update X₀ i x := fun x => (update_ins i 0 x Y).symm
    have hU : ∀ x, tagW (rieszG s b) θ x Y =
        ENNReal.ofReal (Real.exp (-tagPot s b β i X₀ x)) := fun x => tagW_eq s b β i Y 0 x
    simp_rw [hins, hU, hRi, hTi]
    have hem : Measurable fun x => Real.exp (-tagPot s b β i X₀ x) :=
      ((measurable_tagPot s b β i).comp (f := fun z => (X₀, z)) (by fun_prop)).neg.exp
    have hint : Integrable (fun x => Real.exp (-tagPot s b β i X₀ x)) σ :=
      integrable_of_abs_le σ hem (C := 1) fun x => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (tagPot_nonneg' hb hβ i X₀ x))
    set Z := tagZs σ s b β i X₀ with hZdef
    have hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-tagPot s b β i X₀ x)) ∂σ = ENNReal.ofReal Z :=
      (ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).symm
    have hZpos : 0 < Z := integral_exp_pos hint
    have hGm : Measurable fun x => G (Function.update X₀ i x) := hG.comp (measurable_update X₀)
    have hT0 : T X₀ = ∫⁻ x, ENNReal.ofReal (Real.exp (-tagPot s b β i X₀ x) / Z) *
        G (Function.update X₀ i x) ∂σ := by
      simp only [hT, tagLawS]
      exact lintegral_withDensity_eq_lintegral_mul _
        (ENNReal.measurable_ofReal.comp (hem.div_const _)) hGm
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (-tagPot s b β i X₀ x)) * (R X₀ * T X₀) ∂σ
        = (∫⁻ x, ENNReal.ofReal (Real.exp (-tagPot s b β i X₀ x)) ∂σ) * (R X₀ * T X₀) :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hem)
      _ = R X₀ * (ENNReal.ofReal Z * T X₀) := by rw [hZ]; ring
      _ = R X₀ * ∫⁻ x, ENNReal.ofReal (Real.exp (-tagPot s b β i X₀ x)) *
            G (Function.update X₀ i x) ∂σ := by
          rw [hT0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun x => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul hZpos.le, mul_div_cancel₀ _ hZpos.ne']
      _ = _ := by
          have hm : Measurable fun x => ENNReal.ofReal (Real.exp (-tagPot s b β i X₀ x)) *
              G (Function.update X₀ i x) := (ENNReal.measurable_ofReal.comp hem).mul hGm
          rw [← lintegral_const_mul (R X₀) hm]
          exact lintegral_congr fun x => by ring
  show ∫⁻ X, R X * T X ∂(κ • (Measure.pi fun _ : Fin (n + 1) => σ).withDensity
      (gasW (rieszG s b) θ)) = ∫⁻ X, R X * G X ∂(κ • (Measure.pi fun _ : Fin (n + 1) => σ).withDensity
      (gasW (rieszG s b) θ))
  have w1 : ∫⁻ X, R X * T X ∂(Measure.pi fun _ => σ).withDensity (gasW (rieszG s b) θ) =
      ∫⁻ X, gasW (rieszG s b) θ X * (R X * T X) ∂(Measure.pi fun _ => σ) :=
    lintegral_withDensity_eq_lintegral_mul _ hgm (hR.mul hTm)
  have w2 : ∫⁻ X, R X * G X ∂(Measure.pi fun _ => σ).withDensity (gasW (rieszG s b) θ) =
      ∫⁻ X, gasW (rieszG s b) θ X * (R X * G X) ∂(Measure.pi fun _ => σ) :=
    lintegral_withDensity_eq_lintegral_mul _ hgm (hR.mul hG)
  rw [lintegral_smul_measure, lintegral_smul_measure, w1, w2]
  congr 1
  have e1 := lintegral_gas_disint σ s b θ i (fun X => R X * T X) (hR.mul hTm)
  have e2 := lintegral_gas_disint σ s b θ i (fun X => R X * G X) (hR.mul hG)
  calc ∫⁻ X, gasW (rieszG s b) θ X * (R X * T X) ∂(Measure.pi fun _ => σ)
      = ∫⁻ X, R X * T X * gasW (rieszG s b) θ X ∂(Measure.pi fun _ => σ) :=
        lintegral_congr fun X => by ring
    _ = _ := e1
    _ = ∫⁻ Y, gasW (rieszG s b) θ Y * ∫⁻ x, tagW (rieszG s b) θ x Y *
          (R (ins i x Y) * G (ins i x Y)) ∂σ ∂(Measure.pi fun _ => σ) := by
        simp_rw [hfib]
    _ = ∫⁻ X, R X * G X * gasW (rieszG s b) θ X ∂(Measure.pi fun _ => σ) := e2.symm
    _ = _ := lintegral_congr fun X => by ring

end RieszPoincare.Providers.WSMobile
