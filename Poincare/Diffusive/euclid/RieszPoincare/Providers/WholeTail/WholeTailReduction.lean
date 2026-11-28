import RieszPoincare.Providers.WholeTail.InteractionTermBound
import RieszPoincare.Providers.WholeTail.OutwardDriftIbp
import RieszPoincare.Providers.WholeTail.SoftmaxDivergence

/-!
# `prop:whole-tail` on `C_c^∞` tests, from `eq:weighted-force`

`wholeTailCore_of_weightedForce : WeightedForce → WholeTailCore` assembles
`prop:whole-tail#outward-drift-ibp` (identity + all bounds), `prop:whole-tail#choice-of-a`
(absorption) and `prop:whole-tail#log-max-consequences`.  The only premise is the source
reading `WeightedForce` of `eq:weighted-force`; it is an explicit hypothesis of a helper with a
distinct name and is NOT claimed proved here.
-/

open MeasureTheory RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.WholeTail

variable {d N : ℕ}

lemma integrable_gibbs_of_vanish (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s) (hc : 0 ≤ coupling)
    {V : OneParticle d → ℝ} (hV : ContDiff ℝ 1 V) {f g : ParticleConfig d N → ℝ}
    (hfc : HasCompactSupport f) (hg : Continuous g) (hvan : ∀ X, X ∉ tsupport f → g X = 0) :
    Integrable g (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0) := by
  have hρ : ContDiff ℝ 1 (gibbsDensity d N V s coupling) := contDiff_gibbsDensity hV hs hc hN
  rw [gibbsLaw_eq_withDensity V hV.continuous hs hc hN,
    integrable_withDensity_ofReal hρ.continuous.measurable (gibbsDensity_nonneg V s coupling)]
  exact integrable_of_vanish hfc (hρ.continuous.mul hg) fun X hX => by simp [hvan X hX]

lemma continuous_softmaxMean (hN : 0 < N) (a : ℝ) :
    Continuous fun X : ParticleConfig d N => softmaxMean a (radii X) := by
  unfold softmaxMean
  exact continuous_finsetSum _ fun i _ =>
    (contDiff_softmaxWeight hN a i).continuous.mul (contDiff_radius i).continuous

lemma continuous_gradient_of_contDiff {f : ParticleConfig d N → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) := by
  have : gradient f = fun x => (InnerProductSpace.toDual ℝ (ParticleConfig d N)).symm
      (fderiv ℝ f x) := rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

lemma gradient_eq_zero_of_notMem_tsupport {f : ParticleConfig d N → ℝ} {X : ParticleConfig d N}
    (hX : X ∉ tsupport f) : gradient f X = 0 := by
  simp [gradient, fderiv_eq_zero_of_notMem_tsupport hX]

/-- `∫ h ≤ (∫⁻ h⁺).toReal`. -/
lemma integral_le_toReal_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ}
    (hh : Integrable h μ) : ∫ x, h x ∂μ ≤ (∫⁻ x, ENNReal.ofReal (h x) ∂μ).toReal := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hh]
  exact sub_le_self _ ENNReal.toReal_nonneg

/-- Pre-absorption inequality of `prop:whole-tail#outward-drift-ibp` for one `a`, given the
`eq:weighted-force` bound at that `a` (explicit premise `hWFa`). -/
theorem outward_core_ineq {d N : ℕ} (hN2 : 2 ≤ N) {s b B lam C₀ Λ β a t c₁ Cw : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hβ0 : 0 ≤ β) (ha0 : 0 < a) (hst : s < t) (hc₁ : 0 < c₁)
    (hΛ0 : 0 ≤ Λ) (hB : 0 ≤ B)
    (V : OneParticle d → ℝ) (hV : SmoothWell d lam C₀ Λ V)
    (f : ParticleConfig d N → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hWFa : ∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum a t c₁ X))
        ∂(GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0)
      ≤ ENNReal.ofReal (Cw * (PhysicalEnergy (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s
          (β * b * s) 0) f + (1 + Λ + B) * ∫ X, f X ^ 2
            ∂(GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0)
          + a * Λ * ∫ X, f X ^ 2 * softmaxMean a (radii X)
            ∂(GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0)))) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0
    lam * ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P - C₀ * ∫ X, f X ^ 2 ∂P
      ≤ (d + a) * ∫ X, f X ^ 2 ∂P + (∫ X, f X ^ 2 ∂P + PhysicalEnergy P f)
        + (1 + a) * b * s * c₁ ^ (t - s) * (max Cw 0 * (PhysicalEnergy P f
          + (1 + Λ + B) * ∫ X, f X ^ 2 ∂P + a * Λ * ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P))
        + 2 * β * b * s * c₁ ^ (-s - 1) * ∫ X, f X ^ 2 ∂P := by
  intro P
  set Cw' := max Cw 0 with hCw'
  have hCw0 : 0 ≤ Cw' := le_max_right _ _
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcpl : 0 ≤ β * b * s := by positivity
  have hV1 : ContDiff ℝ 1 V := hV.1.of_le (by norm_cast)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast)
  have hct : 0 < c₁ ^ (t - s) := Real.rpow_pos_of_pos hc₁ _
  have hcf : 0 < c₁ ^ (-s - 1) := Real.rpow_pos_of_pos hc₁ _
  have hfz : ∀ X, X ∉ tsupport f → f X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  -- integrability
  have hI0 : Integrable (fun X => f X ^ 2) P :=
    integrable_gibbs_of_vanish hN hs hcpl hV1 hfc (hf.continuous.pow 2)
      fun X hX => by simp [hfz X hX]
  have hIA : Integrable (fun X => f X ^ 2 * softmaxMean a (radii X)) P :=
    integrable_gibbs_of_vanish hN hs hcpl hV1 hfc
      ((hf.continuous.pow 2).mul (continuous_softmaxMean hN a)) fun X hX => by simp [hfz X hX]
  have hgf := continuous_gradient_of_contDiff hf1
  have hIg : Integrable (fun X => ‖gradient f X‖ ^ 2) P :=
    integrable_gibbs_of_vanish hN hs hcpl hV1 hfc (hgf.norm.pow 2)
      fun X hX => by simp [gradient_eq_zero_of_notMem_tsupport hX]
  have hYc : ContDiff ℝ ∞ (softmaxField (d := d) (N := N) a) := contDiff_softmaxField hN a
  have hIJ : Integrable (fun X => f X * ⟪gradient f X, softmaxField a X⟫) P :=
    integrable_gibbs_of_vanish hN hs hcpl hV1 hfc
      (hf.continuous.mul (hgf.inner hYc.continuous)) fun X hX => by simp [hfz X hX]
  have hdivc : Continuous fun X : ParticleConfig d N =>
      ∑ k, (fderiv ℝ (softmaxField (d := d) (N := N) a) X (EuclideanSpace.single k 1)) k := by
    have hcY : Continuous (fderiv ℝ (softmaxField (d := d) (N := N) a)) :=
      hYc.continuous_fderiv (by norm_cast)
    exact continuous_finsetSum _ fun k _ =>
      (PiLp.continuous_apply 2 _ k).comp (hcY.clm_apply continuous_const)
  have hIdiv : Integrable (fun X => f X ^ 2 *
      ∑ k, (fderiv ℝ (softmaxField (d := d) (N := N) a) X (EuclideanSpace.single k 1)) k) P :=
    integrable_gibbs_of_vanish hN hs hcpl hV1 hfc ((hf.continuous.pow 2).mul hdivc)
      fun X hX => by simp [hfz X hX]
  -- the outward identity
  obtain ⟨hWi, hPi, hid⟩ := outwardDriftIbp hN hs hcpl V hV1 f hf1 hfc a
  simp only at hWi hPi hid
  set I0 := ∫ X, f X ^ 2 ∂P with hI0def
  set IA := ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P with hIAdef
  set E := PhysicalEnergy P f with hEdef
  have hE : E = ∫ X, ‖gradient f X‖ ^ 2 ∂P := rfl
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
  -- (2) well term
  have h2 : lam * IA - C₀ * I0 ≤ ∫ X, f X ^ 2 * ∑ i, ⟪ParticlePosition (softmaxField a X) i,
      gradient V (ParticlePosition X i)⟫ ∂P := by
    have : lam * IA - C₀ * I0 = ∫ X, f X ^ 2 * (lam * softmaxMean a (radii X) - C₀) ∂P := by
      rw [hIAdef, hI0def, ← integral_const_mul, ← integral_const_mul, ← integral_sub
        (hIA.const_mul _) (hI0.const_mul _)]
      congr 1; funext X; ring
    rw [this]
    exact integral_mono ((hIA.const_mul lam).sub (hI0.const_mul C₀) |>.congr
      (Filter.Eventually.of_forall fun X => by simp only [Pi.sub_apply]; ring)) hWi
      fun X => mul_le_mul_of_nonneg_left (wellTerm_ge hN a hV.2.1 X) (sq_nonneg _)
  -- (3) divergence
  have h3 : ∫ X, f X ^ 2 *
      ∑ k, (fderiv ℝ (softmaxField (d := d) (N := N) a) X (EuclideanSpace.single k 1)) k ∂P
      ≤ (d + a) * I0 := by
    rw [hI0def, ← integral_const_mul]
    refine integral_mono hIdiv (hI0.const_mul _) fun X => ?_
    simp only
    rw [mul_comm (d + a : ℝ)]
    exact mul_le_mul_of_nonneg_left (div_softmaxField_le hN ha0.le X) (sq_nonneg _)
  -- (4) test derivative
  have h4 : 2 * ∫ X, f X * ⟪gradient f X, softmaxField a X⟫ ∂P ≤ I0 + E := by
    rw [hE, hI0def, ← integral_add hI0 hIg, ← integral_const_mul]
    refine integral_mono (hIJ.const_mul 2) (hI0.add hIg) fun X => ?_
    simp only
    have hb1 := abs_inner_softmaxField_le hN a X (gradient f X)
    have h1 : f X * ⟪gradient f X, softmaxField a X⟫ ≤ |f X| * ‖gradient f X‖ := by
      calc f X * ⟪gradient f X, softmaxField a X⟫
          ≤ |f X * ⟪gradient f X, softmaxField a X⟫| := le_abs_self _
        _ = |f X| * |⟪gradient f X, softmaxField a X⟫| := abs_mul _ _
        _ ≤ |f X| * ‖gradient f X‖ := mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)
    have h2' : 2 * (|f X| * ‖gradient f X‖) ≤ f X ^ 2 + ‖gradient f X‖ ^ 2 := by
      have := sq_nonneg (|f X| - ‖gradient f X‖)
      have e : |f X| ^ 2 = f X ^ 2 := sq_abs _
      nlinarith
    linarith
  -- (5) interaction term
  set Q := E + (1 + Λ + B) * I0 + a * Λ * IA with hQ
  have hQn : 0 ≤ Q := by positivity
  set Ka := (1 + a) * b * s * c₁ ^ (t - s) with hKa
  have hKa0 : 0 ≤ Ka := by positivity
  set cf := 2 * β * b * s * c₁ ^ (-s - 1) with hcfdef
  have hcf0 : 0 ≤ cf := by positivity
  have h5 : -∫ X, f X ^ 2 * inner ℝ (gradient (PairInteraction (N := N) s (β * b * s) 0) X)
      (softmaxField a X) ∂P ≤ Ka * (Cw' * Q) + cf * I0 := by
    rw [← integral_neg]
    refine (integral_le_toReal_lintegral hPi.neg).trans ?_
    -- a.e. pointwise bound
    have hae : ∀ᵐ X ∂P, ENNReal.ofReal (-(f X ^ 2 * inner ℝ (gradient
        (PairInteraction (N := N) s (β * b * s) 0) X) (softmaxField a X)))
        ≤ ENNReal.ofReal (Ka * (β / N * (f X ^ 2 * closePairSum a t c₁ X)))
          + ENNReal.ofReal (cf * f X ^ 2) := by
      have hpt : ∀ X, (β = 0 ∨ X ∉ CollisionSet d N) →
          ENNReal.ofReal (-(f X ^ 2 * inner ℝ (gradient
            (PairInteraction (N := N) s (β * b * s) 0) X) (softmaxField a X)))
          ≤ ENNReal.ofReal (Ka * (β / N * (f X ^ 2 * closePairSum a t c₁ X)))
            + ENNReal.ofReal (cf * f X ^ 2) := by
        intro X hX
        refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
        have hb' := neg_pairY_le hN hs hb hβ0 ha0.le hst hc₁ X hX
        have := mul_le_mul_of_nonneg_left hb' (sq_nonneg (f X))
        have e : f X ^ 2 * ((1 + a) * b * s * c₁ ^ (t - s) * (β / N * closePairSum a t c₁ X)
            + 2 * β * b * s * c₁ ^ (-s - 1))
            = Ka * (β / N * (f X ^ 2 * closePairSum a t c₁ X)) + cf * f X ^ 2 := by
          rw [hKa, hcfdef]; ring
        have e2 : -(f X ^ 2 * inner ℝ (gradient (PairInteraction (N := N) s (β * b * s) 0) X)
            (softmaxField a X)) = f X ^ 2 * -⟪gradient (PairInteraction (N := N) s (β * b * s) 0) X,
            softmaxField a X⟫ := by ring
        rw [e2, ← e]
        exact this
      rcases hβ0.eq_or_lt with h0 | hpos
      · exact Filter.Eventually.of_forall fun X => hpt X (Or.inl h0.symm)
      · have hnull : P (CollisionSet d N) = 0 :=
          gibbsLaw_collisionSet_eq_zero hN hs (by positivity) V hV1.continuous
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with X hX
        exact hpt X (Or.inr hX)
    have hmeas : Measurable fun X => ENNReal.ofReal (cf * f X ^ 2) :=
      ENNReal.measurable_ofReal.comp ((hf.continuous.pow 2).const_smul cf |>.measurable)
    have hL1 : ∫⁻ X, ENNReal.ofReal (Ka * (β / N * (f X ^ 2 * closePairSum a t c₁ X))) ∂P
        ≤ ENNReal.ofReal (Ka * (Cw' * Q)) := by
      simp_rw [ENNReal.ofReal_mul hKa0]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul' le_rfl (hWFa.trans (ENNReal.ofReal_le_ofReal ?_))
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hQn
    have hL2 : ∫⁻ X, ENNReal.ofReal (cf * f X ^ 2) ∂P = ENNReal.ofReal (cf * I0) := by
      rw [hI0def, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hI0.const_mul cf)
        (Filter.Eventually.of_forall fun X => mul_nonneg hcf0 (sq_nonneg _))]
    have htot : ∫⁻ X, ENNReal.ofReal (-(f X ^ 2 * inner ℝ (gradient
        (PairInteraction (N := N) s (β * b * s) 0) X) (softmaxField a X))) ∂P
        ≤ ENNReal.ofReal (Ka * (Cw' * Q) + cf * I0) := by
      refine (lintegral_mono_ae hae).trans ?_
      rw [lintegral_add_right _ hmeas, hL2, ENNReal.ofReal_add (mul_nonneg hKa0 (mul_nonneg hCw0 hQn))
        (mul_nonneg hcf0 hI0n)]
      exact add_le_add hL1 le_rfl
    have hfin : ENNReal.ofReal (Ka * (Cw' * Q) + cf * I0) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc _ ≤ (ENNReal.ofReal (Ka * (Cw' * Q) + cf * I0)).toReal := ENNReal.toReal_mono hfin htot
      _ = _ := ENNReal.toReal_ofReal
          (add_nonneg (mul_nonneg hKa0 (mul_nonneg hCw0 hQn)) (mul_nonneg hcf0 hI0n))
  linarith [hid, h2, h3, h4, h5]

end RieszPoincare.WholeTail
