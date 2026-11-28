import RieszPoincare.Providers.EuclidMobile.Tools

/-!
# The slot disintegration (E-22): `SlotStmt`

Source L2493–L2494 ("Given the other mobile positions, the tagged law is `ν_Y(·|Q)`"; App. A
L4403–L4410): under `P^Ω = κ gasW σ^{⊗N}`, `gasW(X) = gasW(Y) e^{-U_Y(x_i)}`, so label `i` has
conditional law `ν_Y = Z_Y^{-1} e^{-U_Y} σ` given `Y = X_{-i}`
(`EuclidBulkCore.lintegral_gas_disint`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.EuclidMobile

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.EuclidBulkCore
  RieszPoincare.Providers.TagEuclid RieszPoincare.Providers.EuclidCondVar

/-- **Slot disintegration** (`SlotStmt`). -/
theorem slot : SlotStmt := by
  intro d N s b β q hd hN hs hb hβ hq0 hq1 hqm hΩ i R G hR hG hRi
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have := referenceLaw_isProbability q (fun x => (hq0 x).le) hq1
  have hσ : IsProbabilityMeasure (bulkSigma d (n + 1) q) := by
    unfold bulkSigma; exact cond_isProbabilityMeasure hΩ
  obtain ⟨κ, hκ⟩ := cubeLaw_eq_smul (N := n + 1) hd hs hb hβ (fun x => (hq0 x).le) hq1 hΩ
  set σ := bulkSigma d (n + 1) q with hσdef
  set θ : ℝ := β / ((n + 1 : ℕ) : ℝ) with hθ
  set T : (Fin (n + 1) → OneParticle d) → ℝ≥0∞ := fun X =>
    ∫⁻ x, G (Function.update X i x) ∂tagLaw d (n + 1) s b β q i X with hT
  have hTm : Measurable T := measurable_lintegral_tagLaw (q := q) s b β i
    (hG.comp measurable_update')
  have hTi : ∀ X y, T (Function.update X i y) = T X := by
    intro X y; simp only [hT, tagLaw_update, Function.update_idem]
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
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (tagPot_nonneg' hb.le hβ i X₀ x))
    set Z := tagZ d (n + 1) s b β q i X₀ with hZdef
    have hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-tagPot s b β i X₀ x)) ∂σ = ENNReal.ofReal Z :=
      (ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).symm
    have hZpos : 0 < Z := integral_exp_pos hint
    have hGm : Measurable fun x => G (Function.update X₀ i x) := hG.comp (measurable_update X₀)
    have hT0 : T X₀ = ∫⁻ x, ENNReal.ofReal (Real.exp (-tagPot s b β i X₀ x) / Z) *
        G (Function.update X₀ i x) ∂σ := by
      simp only [hT, tagLaw]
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
  show ∫⁻ X, R X * T X ∂cubeLaw d (n + 1) s b β q = ∫⁻ X, R X * G X ∂cubeLaw d (n + 1) s b β q
  have w1 : ∫⁻ X, R X * T X ∂(Measure.pi fun _ => σ).withDensity (gasW (rieszG s b) θ) =
      ∫⁻ X, gasW (rieszG s b) θ X * (R X * T X) ∂(Measure.pi fun _ => σ) :=
    lintegral_withDensity_eq_lintegral_mul _ hgm (hR.mul hTm)
  have w2 : ∫⁻ X, R X * G X ∂(Measure.pi fun _ => σ).withDensity (gasW (rieszG s b) θ) =
      ∫⁻ X, gasW (rieszG s b) θ X * (R X * G X) ∂(Measure.pi fun _ => σ) :=
    lintegral_withDensity_eq_lintegral_mul _ hgm (hR.mul hG)
  rw [hκ, lintegral_smul_measure, lintegral_smul_measure, w1, w2]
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

end RieszPoincare.Providers.EuclidMobile
