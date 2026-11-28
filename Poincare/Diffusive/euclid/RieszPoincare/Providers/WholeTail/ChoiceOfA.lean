import RieszPoincare.Providers.WholeTail.WholeTailReduction

/-!
# `prop:whole-tail#choice-of-a` and assembly: `WeightedForce → WholeTailCore`

Absorption (source L2216–L2231): from
`λ E[f²A_N] ≤ M(E f² + E(f)) + K a Λ E[f²A_N]` with `K a Λ ≤ λ/2` one gets
`E[f²A_N] ≤ (2M/λ)(E f² + E(f))`; then `prop:whole-tail#log-max-consequences` gives the other two
assertions.  `wholeTailCore_of_weightedForce` has the explicit premise `WeightedForce`
(source reading of `eq:weighted-force`), which is NOT proved here.
-/

open MeasureTheory RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.WholeTail

/-- Pure arithmetic of the absorption step. -/
lemma absorb_arith {lam IA I0 E C₀ dd a Ka Cw' Λ B cf K Fb : ℝ}
    (h : lam * IA - C₀ * I0 ≤ (dd + a) * I0 + (I0 + E)
      + Ka * (Cw' * (E + (1 + Λ + B) * I0 + a * Λ * IA)) + cf * I0)
    (hI0 : 0 ≤ I0) (hE : 0 ≤ E) (hIA : 0 ≤ IA) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hdd : 0 ≤ dd) (hK : 0 ≤ K) (hFb : 0 ≤ Fb)
    (hKa : Ka * Cw' ≤ K) (hcf : cf ≤ Fb) :
    lam * IA ≤ (|C₀| + dd + 3 + K * (2 + Λ + B) + Fb) * (I0 + E) + K * a * Λ * IA := by
  have hQ : 0 ≤ E + (1 + Λ + B) * I0 + a * Λ * IA := by positivity
  have h1 : Ka * (Cw' * (E + (1 + Λ + B) * I0 + a * Λ * IA))
      ≤ K * (E + (1 + Λ + B) * I0 + a * Λ * IA) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hKa hQ
  have h2 : cf * I0 ≤ Fb * I0 := mul_le_mul_of_nonneg_right hcf hI0
  have h3 : C₀ * I0 ≤ |C₀| * I0 := mul_le_mul_of_nonneg_right (le_abs_self C₀) hI0
  have h4 : a * I0 ≤ I0 := by nlinarith
  have e : (|C₀| + dd + 3 + K * (2 + Λ + B) + Fb) * (I0 + E) + K * a * Λ * IA
      = |C₀| * I0 + dd * I0 + 3 * I0 + K * (E + (1 + Λ + B) * I0 + a * Λ * IA) + K * I0
        + Fb * I0 + (|C₀| * E + dd * E + 3 * E + K * (1 + Λ + B) * E + Fb * E) := by ring
  have h5 : 0 ≤ |C₀| * E + dd * E + 2 * E + K * (1 + Λ + B) * E + Fb * E := by positivity
  have h6 : 0 ≤ K * I0 := mul_nonneg hK hI0
  rw [e]
  linarith

/-- Absorption: from the pre-absorption inequality with `K a Λ ≤ λ/2`. -/
lemma absorb_final {lam IA M Q K a Λ : ℝ} (hlam : 0 < lam) (hIA : 0 ≤ IA)
    (h : lam * IA ≤ M * Q + K * a * Λ * IA) (haK : K * a * Λ ≤ lam / 2) :
    IA ≤ 2 * M / lam * Q := by
  have : lam / 2 * IA ≤ M * Q := by
    have := mul_le_mul_of_nonneg_right haK hIA
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
  linarith

/-- **`prop:whole-tail` (core form) from `eq:weighted-force`** — helper with the explicit
premise `WeightedForce`; it does NOT prove `WholeTailCore` outright. -/
theorem wholeTailCore_of_weightedForce (hWF : WeightedForce) : WholeTailCore := by
  intro d s b B lam C₀ Λ hpar
  obtain ⟨hd, hs2, hsd, hb, hB, hlam⟩ := hpar
  obtain ⟨t, c₁, Cw, hst, htd, hc₁, hWF'⟩ :=
    hWF d s b B lam C₀ Λ ⟨hd, hs2, hsd, hb, hB, hlam⟩
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have hct : 0 < c₁ ^ (t - s) := Real.rpow_pos_of_pos hc₁ _
  have hcf : 0 < c₁ ^ (-s - 1) := Real.rpow_pos_of_pos hc₁ _
  obtain ⟨Λ', hΛ'⟩ : ∃ x : ℝ, x = max Λ 0 := ⟨_, rfl⟩
  have hΛ'0 : 0 ≤ Λ' := hΛ' ▸ le_max_right _ _
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = 2 * b * s * c₁ ^ (t - s) * max Cw 0 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; have := le_max_right Cw 0; positivity
  obtain ⟨Fb, hFb⟩ : ∃ x : ℝ, x = 2 * B * b * s * c₁ ^ (-s - 1) := ⟨_, rfl⟩
  have hFb0 : 0 ≤ Fb := by rw [hFb]; positivity
  obtain ⟨M, hM⟩ : ∃ x : ℝ, x = |C₀| + d + 3 + K * (2 + Λ' + B) + Fb := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ x : ℝ, x = min 1 (lam / (2 * (K * Λ' + 1))) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact lt_min one_pos (by positivity)
  have ha1 : a ≤ 1 := by rw [ha]; exact min_le_left _ _
  have haK : K * a * Λ' ≤ lam / 2 := by
    have h1 : a ≤ lam / (2 * (K * Λ' + 1)) := by rw [ha]; exact min_le_right _ _
    have hpos : 0 < 2 * (K * Λ' + 1) := by positivity
    have h2 : a * (2 * (K * Λ' + 1)) ≤ lam := (le_div_iff₀ hpos).mp h1
    nlinarith [mul_nonneg hK0 hΛ'0, ha0.le]
  refine ⟨a, 2 * M / lam, ha0, ?_⟩
  intro N hN2 β hβ0 hβB V hV f hf hfc P rhs
  have hN : 0 < N := by omega
  have hcpl : 0 ≤ β * b * s := by positivity
  have hV1 : ContDiff ℝ 1 V := hV.1.of_le (by norm_cast)
  have hfz : ∀ X, X ∉ tsupport f → f X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  have hΛ0 : 0 ≤ Λ := by
    have h := hV.2.2.1 0
    have := one_le_bracket (0 : OneParticle d)
    nlinarith [norm_nonneg (gradient V 0)]
  have hΛeq : Λ' = Λ := by rw [hΛ']; exact max_eq_left hΛ0
  subst hΛeq
  have hI0 : Integrable (fun X => f X ^ 2) P :=
    integrable_gibbs_of_vanish hN hs hcpl hV1 hfc (hf.continuous.pow 2)
      fun X hX => by simp [hfz X hX]
  have hIA : Integrable (fun X => f X ^ 2 * softmaxMean a (radii X)) P :=
    integrable_gibbs_of_vanish hN hs hcpl hV1 hfc
      ((hf.continuous.pow 2).mul (continuous_softmaxMean hN a)) fun X hX => by simp [hfz X hX]
  set I0 := ∫ X, f X ^ 2 ∂P with hI0def
  set IA := ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P with hIAdef
  set E := PhysicalEnergy P f with hEdef
  have hI0n : 0 ≤ I0 := integral_nonneg fun X => sq_nonneg _
  have hEn : 0 ≤ E := integral_nonneg fun X => sq_nonneg _
  have hAn : ∀ X : ParticleConfig d N, 1 ≤ softmaxMean a (radii X) := by
    intro X
    calc (1 : ℝ) = ∑ i, softmaxWeight a (radii X) i * 1 := by
          simp [sum_softmaxWeight hN]
      _ ≤ softmaxMean a (radii X) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (one_le_bracket _) (softmaxWeight_pos hN a _ i).le
  have hIAn : 0 ≤ IA := integral_nonneg fun X =>
    mul_nonneg (sq_nonneg _) (by linarith [hAn X])
  have hcore := outward_core_ineq hN2 hs hb hβ0 ha0 hst hc₁ hΛ0 hB V hV f hf hfc
    (hWF' a ha0 ha1 N hN2 β hβ0 hβB V hV f hf hfc)
  simp only at hcore
  have hKa : (1 + a) * b * s * c₁ ^ (t - s) * max Cw 0 ≤ K := by
    rw [hK]
    have h0 : 0 ≤ b * s * c₁ ^ (t - s) * max Cw 0 := by
      have := le_max_right Cw 0; positivity
    nlinarith
  have hcfB : 2 * β * b * s * c₁ ^ (-s - 1) ≤ Fb := by
    rw [hFb]
    have : 0 < 2 * b * s * c₁ ^ (-s - 1) := by positivity
    nlinarith
  have hmain := absorb_arith hcore hI0n hEn hIAn hΛ0 hB ha0.le ha1 (by positivity) hK0 hFb0
    hKa hcfB
  rw [← hM] at hmain
  have hIAb : IA ≤ 2 * M / lam * (I0 + E) := absorb_final hlam hIAn hmain haK
  clear hcore hmain
  have hIAeq : ∫⁻ X, ENNReal.ofReal (f X ^ 2 * softmaxMean a (radii X)) ∂P
      = ENNReal.ofReal IA :=
    (ofReal_integral_eq_lintegral_ofReal hIA (Filter.Eventually.of_forall fun X =>
      mul_nonneg (sq_nonneg _) (by linarith [hAn X]))).symm
  have hrhs : rhs = I0 + E := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hIAeq, hrhs]; exact ENNReal.ofReal_le_ofReal hIAb
  · calc ∫⁻ X, ENNReal.ofReal (f X ^ 2 * Real.log (softmaxNorm a (radii X) / N)) ∂P
        ≤ ∫⁻ X, ENNReal.ofReal (a * (f X ^ 2 * softmaxMean a (radii X))) ∂P := by
          refine lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (log_softmaxNorm_div_le hN a (radii X))
            (sq_nonneg (f X))
          linarith
      _ = ENNReal.ofReal a * ENNReal.ofReal IA := by
          simp_rw [ENNReal.ofReal_mul ha0.le]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hIAeq]
      _ ≤ ENNReal.ofReal (a * (2 * M / lam * rhs)) := by
          rw [← ENNReal.ofReal_mul ha0.le, hrhs]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hIAb ha0.le)
  · have hlogN : 0 ≤ a⁻¹ * Real.log N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have := Real.log_nonneg this
      positivity
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    calc ∫⁻ X, ENNReal.ofReal (f X ^ 2 * ⨆ i, radii X i) ∂P
        ≤ ∫⁻ X, ENNReal.ofReal (f X ^ 2 * softmaxMean a (radii X)
            + a⁻¹ * Real.log N * f X ^ 2) ∂P := by
          refine lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_
          have hsup : ⨆ i, radii X i ≤ softmaxMean a (radii X) + a⁻¹ * Real.log N :=
            ciSup_le fun i => ((logMaxConsequences hN ha0 (radii X)).2.2.2 i).1.trans
              ((logMaxConsequences hN ha0 (radii X)).2.2.2 i).2
          have := mul_le_mul_of_nonneg_left hsup (sq_nonneg (f X))
          linarith
      _ = ENNReal.ofReal (IA + a⁻¹ * Real.log N * I0) := by
          rw [hIAdef, hI0def, ← integral_const_mul, ← integral_add hIA (hI0.const_mul _)]
          refine (ofReal_integral_eq_lintegral_ofReal
            (f := fun X => f X ^ 2 * softmaxMean a (radii X) + a⁻¹ * Real.log N * f X ^ 2)
            (hIA.add (hI0.const_mul _)) (Filter.Eventually.of_forall fun X => ?_)).symm
          have := hAn X
          have : 0 ≤ f X ^ 2 * softmaxMean a (radii X) := mul_nonneg (sq_nonneg _) (by linarith)
          exact add_nonneg this (mul_nonneg hlogN (sq_nonneg _))
      _ ≤ _ := by
          rw [hrhs]
          exact ENNReal.ofReal_le_ofReal (by linarith)

end RieszPoincare.WholeTail
