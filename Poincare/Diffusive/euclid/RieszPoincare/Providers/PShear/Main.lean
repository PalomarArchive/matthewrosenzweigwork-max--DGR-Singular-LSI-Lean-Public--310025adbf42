import RieszPoincare.Providers.PShear.WeightedForceAt
import RieszPoincare.Providers.PFixedScale.Assembly
import RieszPoincare.Providers.EuclidMacroCore.EuMoment

set_option autoImplicit false

/-!
# Lane (a) of `cor:Rperturb`'s fixed-scale exclusion: `PGlobalShearMomentStmt`, proved

`pGlobalShearMoment : PFixedScale.PGlobalShearMomentStmt` (graph node
`cor:Rperturb#global-shear-moment`, source L3492–L3521), at `t = (s+1−α+d)/2`.


directly at `a = 0` instead of `a ↓ 0` with Fatou; proof-route deviation, no limit in `a`):
* `pWeightedForce_at` at `a = 0` (constant envelope; softmax weights `1/N`):
  `(β/N) E[f² closePairSum₀ t c₁] ≤ C(ℰ + E f² + E[f² N⁻¹∑Rᵢ])`, at exactly
  `t = (s+1−α+d)/2`;
* `E[f² N⁻¹∑Rᵢ] ≤ |Cm|(E f² + ℰ)` from the proved `PFixedScale.pFirstMoment_bound`;
* `∑_{i≠j}|z|^{-t} ≤ N closePairSum₀ + N² c₁^{-t}` (`EuclidMacroCore.distinctPairSum_le`, which
  rests on `closePairSum_zero`), so far pairs cost `β c₁^{-t} E f² ≤ B c₁^{-t} E f²`.

The final integral manipulation follows the same-root audited
`RieszPoincare/Providers/EuclidMacroCore/EuMoment.lean` (`euMoment`, file sha256
062c5ea645d0a0164a0f3f72aadde91cce9a985a752a267628bed1764acc7000), rewritten for the
present constants (no line copied verbatim beyond the `calc` skeleton: `eumoment_pt` replaced by
`shear_pt`, `finiteCutoff_bound`/`M → ∞` replaced by `pWeightedForce_at`, `eumoment_arith`
replaced by `shear_arith`).
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PShear

open RieszPoincare.WholeTail RieszPoincare.Providers.Rperturb RieszPoincare.EuclidMacro
open RieszPoincare.EuclidMacroCore RieszPoincare.Providers.PFixedScale

/-- At `a = 0` the softmax mean is the plain mean. -/
lemma softmaxMean_zero {N : ℕ} (R : Fin N → ℝ) :
    softmaxMean 0 R = (N : ℝ)⁻¹ * ∑ i, R i := by
  have hw : ∀ i, softmaxWeight 0 R i = (N : ℝ)⁻¹ := fun i => by
    simp [softmaxWeight, softmaxNorm]
  unfold softmaxMean
  simp only [hw]
  rw [Finset.mul_sum]

/-- Pointwise comparison: `(β/N²) F D ≤ (β/N) F Q + β c F` when `D ≤ N Q + N² c`. -/
lemma shear_pt {N : ℕ} (hN : 0 < N) {β F D Q c : ℝ} (hβ : 0 ≤ β) (hF : 0 ≤ F)
    (hD : D ≤ N * Q + (N : ℝ) ^ 2 * c) :
    β / (N : ℝ) ^ 2 * (F * D) ≤ β / N * (F * Q) + β * c * F := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e : β / N * (F * Q) + β * c * F = β / (N : ℝ) ^ 2 * (F * (N * Q + (N : ℝ) ^ 2 * c)) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hF) (by positivity)

/-- Final arithmetic. -/
lemma shear_arith {C Cm c β B I0 En IA : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hβB : β ≤ B)
    (hB : 0 ≤ B) (hI0 : 0 ≤ I0) (hEn : 0 ≤ En) (hIA : IA ≤ |Cm| * (I0 + En)) :
    C * (En + I0 + IA) + β * c * I0 ≤ (C * (1 + |Cm|) + B * c) * (I0 + En) := by
  have h1 : C * IA ≤ C * (|Cm| * (I0 + En)) := mul_le_mul_of_nonneg_left hIA hC
  have h2 : 0 ≤ (B - β) * c * I0 := mul_nonneg (mul_nonneg (by linarith) hc) hI0
  have h3 : 0 ≤ B * c * En := mul_nonneg (mul_nonneg hB hc) hEn
  have e : (C * (1 + |Cm|) + B * c) * (I0 + En) - (C * (En + I0 + IA) + β * c * I0) =
      (C * (|Cm| * (I0 + En)) - C * IA) + (B - β) * c * I0 + B * c * En := by ring
  linarith

/-- **`cor:Rperturb#global-shear-moment`** (L3492–L3521), lane (a) of the fixed-scale
exclusion, in the frozen form `PFixedScale.PGlobalShearMomentStmt`. -/
theorem pGlobalShearMoment : PGlobalShearMomentStmt := by
  intro d s b B lam Lam C₀ L α hP
  by_cases hB : 0 ≤ B
  swap
  · exact ⟨0, fun N _ β hβ0 hβB => absurd (hβ0.trans hβB) hB⟩
  obtain ⟨⟨hd, hs, hsd, hb, hlam, hLam, hC₀⟩, hL, hα0, hα1, hsα⟩ := id hP
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  obtain ⟨c₁, C, hc₁, hC, hW⟩ := pWeightedForce_at (d := d) (s := s) (b := b) (B := B)
    (lam := lam) (C₀ := lam + C₀) (Λ := max Lam (wellGradConst lam Lam C₀)) (L := L) (α := α)
    ⟨hd, hs, hsd, hb, hB, hlam⟩ hL hα0 hα1 hsα
  obtain ⟨Cm, hCm⟩ := pFirstMoment_bound hP hB
  set t : ℝ := (s + 1 - α + d) / 2 with htdef
  have ht0 : 0 ≤ t := by rw [htdef]; linarith
  have hct : 0 ≤ c₁ ^ (-t) := Real.rpow_nonneg hc₁.le _
  refine ⟨C * (1 + |Cm|) + B * c₁ ^ (-t), fun N hN2 β hβ0 hβB V hV f hf hfc => ?_⟩
  have hN : 0 < N := by omega
  set P := macroLaw d N s b β V with hPdef
  rcases hβ0.eq_or_lt with hβ | hβ
  · subst hβ; simp
  have h1 : ∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum 0 t c₁ X)) ∂P
      ≤ ENNReal.ofReal (C * (PhysicalEnergy P f + ∫ X, f X ^ 2 ∂P
          + ∫ X, f X ^ 2 * softmaxMean 0 (radii X) ∂P)) :=
    hW 0 le_rfl zero_le_one N hN2 β hβ0 hβB V (perturbedTailWell_of_norm hlam hLam hC₀ hV) f hf hfc
  have h2 := hCm N hN2 β hβ0 hβB V hV f hf hfc
  obtain ⟨V₀, w, hV₀, -, hw, -, hVeq⟩ := hV
  have hV1 : ContDiff ℝ 1 V := by rw [hVeq]; exact (hV₀.1.sub hw.1).of_le (by norm_cast)
  have hfz : ∀ X, X ∉ tsupport f → f X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  have hfi : Integrable (fun X => f X ^ 2) P :=
    integrable_gibbs_of_vanish hN hs0 (by positivity) hV1 hfc (hf.continuous.pow 2)
      fun X hX => by simp [hfz X hX]
  set I0 := ∫ X, f X ^ 2 ∂P with hI0def
  set En := PhysicalEnergy P f with hEndef
  set IA := ∫ X, f X ^ 2 * softmaxMean 0 (radii X) ∂P with hIAdef
  have hI0 : 0 ≤ I0 := integral_nonneg fun X => sq_nonneg _
  have hEn : 0 ≤ En := integral_nonneg fun X => sq_nonneg _
  -- the mean term, through the first-moment bound
  have hIA : IA ≤ |Cm| * (I0 + En) := by
    have e : ∀ X, f X ^ 2 * softmaxMean 0 (radii X) = f X ^ 2 * empiricalPairing X bracket :=
      fun X => by rw [softmaxMean_zero, empiricalPairing_bracket_eq]
    have hnn : ∀ X : ParticleConfig d N, 0 ≤ f X ^ 2 * empiricalPairing X bracket := fun X => by
      refine mul_nonneg (sq_nonneg _) ?_
      rw [empiricalPairing_bracket_eq]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
        le_trans zero_le_one (one_le_bracket _))
    rw [hIAdef, integral_congr_ae (Eventually.of_forall e),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
        ((hf.continuous.pow 2).mul continuous_empiricalPairing_bracket).aestronglyMeasurable]
    calc _ ≤ (ENNReal.ofReal (Cm * (I0 + En))).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
      _ = max (Cm * (I0 + En)) 0 := ENNReal.toReal_ofReal'
      _ ≤ |Cm| * (I0 + En) := max_le (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
          (by positivity)
  -- pointwise comparison
  have hpt : ∀ X : ParticleConfig d N,
      ENNReal.ofReal (β / (N : ℝ) ^ 2 * (f X ^ 2 * distinctPairSum t X)) ≤
        ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum 0 t c₁ X)) +
          ENNReal.ofReal (β * c₁ ^ (-t) * f X ^ 2) := fun X =>
    le_trans (ENNReal.ofReal_le_ofReal (shear_pt hN hβ.le (sq_nonneg (f X))
      (distinctPairSum_le ht0 hc₁ X))) ENNReal.ofReal_add_le
  have hm2 : Measurable fun X : ParticleConfig d N => ENNReal.ofReal (β * c₁ ^ (-t) * f X ^ 2) :=
    (measurable_const.mul (hf.continuous.measurable.pow_const 2)).ennreal_ofReal
  have hβN : 0 ≤ β / (N : ℝ) ^ 2 := by positivity
  have hRHS : 0 ≤ C * (En + I0 + |Cm| * (I0 + En)) := by positivity
  calc ENNReal.ofReal (β / (N : ℝ) ^ 2) * ∫⁻ X, ENNReal.ofReal (f X ^ 2 * distinctPairSum t X) ∂P
      = ∫⁻ X, ENNReal.ofReal (β / (N : ℝ) ^ 2 * (f X ^ 2 * distinctPairSum t X)) ∂P :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm.trans
          (lintegral_congr fun X => (ENNReal.ofReal_mul hβN).symm)
    _ ≤ ∫⁻ X, (ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum 0 t c₁ X)) +
          ENNReal.ofReal (β * c₁ ^ (-t) * f X ^ 2)) ∂P := lintegral_mono hpt
    _ = ∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum 0 t c₁ X)) ∂P +
          ∫⁻ X, ENNReal.ofReal (β * c₁ ^ (-t) * f X ^ 2) ∂P := lintegral_add_right _ hm2
    _ ≤ ENNReal.ofReal (C * (En + I0 + |Cm| * (I0 + En))) +
          ENNReal.ofReal (β * c₁ ^ (-t) * I0) := by
        gcongr
        · exact h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hC))
        · rw [← ofReal_integral_eq_lintegral_ofReal (hfi.const_mul _)
            (Eventually.of_forall fun X => mul_nonneg (mul_nonneg hβ.le hct) (sq_nonneg _)),
            integral_const_mul]
    _ ≤ ENNReal.ofReal ((C * (1 + |Cm|) + B * c₁ ^ (-t)) * (I0 + En)) := by
        rw [← ENNReal.ofReal_add hRHS (mul_nonneg (mul_nonneg hβ.le hct) hI0)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := shear_arith (Cm := Cm) (IA := |Cm| * (I0 + En)) hC hct hβB hB hI0 hEn le_rfl
        linarith

end RieszPoincare.Providers.PShear
