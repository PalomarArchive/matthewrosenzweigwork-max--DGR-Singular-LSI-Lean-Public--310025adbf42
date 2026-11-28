import RieszPoincare.Providers.Rperturb.Interfaces
import RieszPoincare.Providers.WholeTail.ChoiceOfA

set_option autoImplicit false

/-!
# `cor:Rperturb#confining-estimate`: reduction to the perturbed weighted force


`#outward-drift-perturbed`).

Named steps:
* **perturbed weighted force** `PWeightedForce` (source L3432–L3473): for `V = V₀ − b`,
  `Y_f = (β/N)E[f² ∑_{i<j,|z|≤c₁}(pᵢ+pⱼ)|z|^{-t}] ≤ C(ℰ(f) + E f² + X_f)` with
  `max(s, s+1−α) < t < d`.  Its proof (other files) uses the background integration by parts
  `eq:eu-background-ibp` for the `b`-part of `∑_w D_w² ∑ V` and the pair bound.
* **outward drift for the perturbed potential** (`outward_core_ineq_pert`, proved here): the
  integration by parts with `Yᵢ = pᵢ∇R(xᵢ)` for any smooth `V` with `∇V·∇R ≥ λR − C₀'`, whose
  close-pair force is measured at a radius `c₁' ≤ c₁` (this gives the `ε Y_f` of L3474–L3478,
  since `(1+a)bs c₁'^{t−s} → 0`).  `perturbed_conf` proves the radial bound for `V₀ − b` with
  `C₀' = C₀ + L` (the loss `L E f²` of L3476).
* the absorption (L3479–L3487) and `prop:whole-tail#log-max-consequences`
  (`pConfiningEstimate_of_pWeightedForce`).

`outward_core_ineq_pert` is copy-adapted from the same-root audited
`WholeTail/WholeTailReduction.lean` (`outward_core_ineq`, file sha256
2a17b6905fb237652cb6f8e70fea286b62506d6d6203f3708d8302ea5c8a0c55); substitutions: the
hypothesis `SmoothWell` replaced by `ContDiff ℝ ∞ V` and the radial bound `hconf`; the premise
`hWFa` replaced by a bound `Yb` on the close-pair lintegral at radius `c₁`, while the interaction
term is bounded at radius `c₁' ≤ c₁` (`closePairSum_mono`).  The assembly is copy-adapted from
`WholeTail/ChoiceOfA.lean` (`wholeTailCore_of_weightedForce`, file sha256
950e2093cb1c84580d2e4e0051cc311bc8b5aceb57a7f7ba8899fdbde5d1d71a), with `a = 1` and the choice
of `c₁'` in place of the choice of `a`.
-/

open MeasureTheory RieszPoincare.EuclidIBP
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.PConfining

open RieszPoincare.WholeTail RieszPoincare.Providers.Rperturb

variable {d N : ℕ}

/-- **Perturbed weighted force** (source L3432–L3473, `#confining-pair-bound`). -/
def PWeightedForce : Prop :=
  ∀ (d : ℕ) (s b B lam C₀ Λ L α : ℝ), TailParams d s b B lam →
  0 ≤ L → 0 ≤ α → α ≤ 1 → s + 1 - α < d →
  ∃ t c₁ C : ℝ, s < t ∧ t < d ∧ 0 < c₁ ∧ 0 ≤ C ∧
  ∀ a : ℝ, 0 < a → a ≤ 1 →
  ∀ (N : ℕ), 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, PerturbedTailWell d lam C₀ Λ L α V →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0
    ∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum a t c₁ X)) ∂P
      ≤ ENNReal.ofReal (C * (PhysicalEnergy P f + ∫ X, f X ^ 2 ∂P
          + ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P))

lemma closePairSum_mono (hN : 0 < N) (a t : ℝ) {c c' : ℝ} (hcc : c' ≤ c)
    (X : ParticleConfig d N) : closePairSum a t c' X ≤ closePairSum a t c X := by
  unfold closePairSum
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have := softmaxWeight_pos hN a (radii X) i
  have := softmaxWeight_pos hN a (radii X) j
  have := Real.rpow_nonneg (norm_nonneg (ParticlePosition X i - ParticlePosition X j)) (-t)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.trans hcc⟩ h2
  · positivity
  · exact le_rfl

lemma norm_gradient_eq_norm_fderiv (w : OneParticle d → ℝ) (x : OneParticle d) :
    ‖gradient w x‖ = ‖fderiv ℝ w x‖ := by
  simp [gradient]

/--
L3474–L3478): the radial bound for `V₀ − b` with `C₀ + L`. -/
theorem perturbed_conf {lam C₀ Λ L α : ℝ} {V₀ w : OneParticle d → ℝ}
    (hV₀ : SmoothWell d lam C₀ Λ V₀) (hw : SmoothBackground d L α w) (x : OneParticle d) :
    lam * bracket x - (C₀ + L) ≤
      ⟪gradient (fun x => V₀ x - w x) x, gradient (bracket (d := d)) x⟫ := by
  have hV₀d : DifferentiableAt ℝ V₀ x := (hV₀.1.differentiable (by simp)) x
  have hwd : DifferentiableAt ℝ w x := (hw.1.differentiable (by simp)) x
  have hg : gradient (fun x => V₀ x - w x) x = gradient V₀ x - gradient w x := by
    simp only [gradient, fderiv_fun_sub hV₀d hwd, map_sub]
  rw [hg, inner_sub_left]
  have h1 := hV₀.2.1 x
  have h2 : ⟪gradient w x, gradient (bracket (d := d)) x⟫ ≤ L := by
    calc _ ≤ ‖gradient w x‖ * ‖gradient (bracket (d := d)) x‖ := real_inner_le_norm _ _
      _ ≤ L * 1 := by
          rw [gradient_bracket]
          exact mul_le_mul (by rw [norm_gradient_eq_norm_fderiv]; exact hw.2.1 x)
            (norm_inv_bracket_smul_le x) (norm_nonneg _)
            ((norm_nonneg _).trans (by rw [norm_gradient_eq_norm_fderiv]; exact hw.2.1 x))
      _ = L := mul_one L
  linarith

/-- Pre-absorption outward-drift inequality for a smooth `V` with radial bound `hconf`, the
close-pair force taken at radius `c₁' ≤ c₁` and the close-pair lintegral at radius `c₁` bounded
by `Yb` (copy-adapted from `outward_core_ineq`). -/
theorem outward_core_ineq_pert {d N : ℕ} (hN2 : 2 ≤ N) {s b lam C₀ β a t c₁ c₁' Yb : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hβ0 : 0 ≤ β) (ha0 : 0 < a) (hst : s < t) (hc₁' : 0 < c₁')
    (hc₁c : c₁' ≤ c₁) (hYb : 0 ≤ Yb)
    (V : OneParticle d → ℝ) (hV : ContDiff ℝ ∞ V)
    (hconf : ∀ x, lam * bracket x - C₀ ≤ ⟪gradient V x, gradient (bracket (d := d)) x⟫)
    (f : ParticleConfig d N → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hWFa : ∫⁻ X, ENNReal.ofReal (β / N * (f X ^ 2 * closePairSum a t c₁ X))
        ∂(GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0)
      ≤ ENNReal.ofReal Yb) :
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0
    lam * ∫ X, f X ^ 2 * softmaxMean a (radii X) ∂P - C₀ * ∫ X, f X ^ 2 ∂P
      ≤ (d + a) * ∫ X, f X ^ 2 ∂P + (∫ X, f X ^ 2 ∂P + PhysicalEnergy P f)
        + (1 + a) * b * s * c₁' ^ (t - s) * Yb
        + 2 * β * b * s * c₁' ^ (-s - 1) * ∫ X, f X ^ 2 ∂P := by
  intro P
  have hN : 0 < N := by omega
  have hcpl : 0 ≤ β * b * s := by positivity
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by norm_cast)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast)
  have hct : 0 < c₁' ^ (t - s) := Real.rpow_pos_of_pos hc₁' _
  have hcf : 0 < c₁' ^ (-s - 1) := Real.rpow_pos_of_pos hc₁' _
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
      fun X => mul_le_mul_of_nonneg_left (wellTerm_ge hN a hconf X) (sq_nonneg _)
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
  -- (5) interaction term, at radius `c₁'`
  set Ka := (1 + a) * b * s * c₁' ^ (t - s) with hKa
  have hKa0 : 0 ≤ Ka := by positivity
  set cf := 2 * β * b * s * c₁' ^ (-s - 1) with hcfdef
  have hcf0 : 0 ≤ cf := by positivity
  have h5 : -∫ X, f X ^ 2 * inner ℝ (gradient (PairInteraction (N := N) s (β * b * s) 0) X)
      (softmaxField a X) ∂P ≤ Ka * Yb + cf * I0 := by
    rw [← integral_neg]
    refine (integral_le_toReal_lintegral hPi.neg).trans ?_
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
        have hb' := neg_pairY_le hN hs hb hβ0 ha0.le hst hc₁' X hX
        have := mul_le_mul_of_nonneg_left hb' (sq_nonneg (f X))
        have hmono : β / N * (f X ^ 2 * closePairSum a t c₁' X) ≤
            β / N * (f X ^ 2 * closePairSum a t c₁ X) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (closePairSum_mono hN a t hc₁c X) (sq_nonneg _)) (by positivity)
        have e : f X ^ 2 * ((1 + a) * b * s * c₁' ^ (t - s) * (β / N * closePairSum a t c₁' X)
            + 2 * β * b * s * c₁' ^ (-s - 1))
            = Ka * (β / N * (f X ^ 2 * closePairSum a t c₁' X)) + cf * f X ^ 2 := by
          rw [hKa, hcfdef]; ring
        have e2 : -(f X ^ 2 * inner ℝ (gradient (PairInteraction (N := N) s (β * b * s) 0) X)
            (softmaxField a X)) = f X ^ 2 * -⟪gradient (PairInteraction (N := N) s (β * b * s) 0) X,
            softmaxField a X⟫ := by ring
        rw [e2]
        have := mul_le_mul_of_nonneg_left hmono hKa0
        linarith
      rcases hβ0.eq_or_lt with h0 | hpos
      · exact Filter.Eventually.of_forall fun X => hpt X (Or.inl h0.symm)
      · have hnull : P (CollisionSet d N) = 0 :=
          gibbsLaw_collisionSet_eq_zero hN hs (by positivity) V hV1.continuous
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with X hX
        exact hpt X (Or.inr hX)
    have hmeas : Measurable fun X => ENNReal.ofReal (cf * f X ^ 2) :=
      ENNReal.measurable_ofReal.comp ((hf.continuous.pow 2).const_smul cf |>.measurable)
    have hL1 : ∫⁻ X, ENNReal.ofReal (Ka * (β / N * (f X ^ 2 * closePairSum a t c₁ X))) ∂P
        ≤ ENNReal.ofReal (Ka * Yb) := by
      simp_rw [ENNReal.ofReal_mul hKa0]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl hWFa
    have hL2 : ∫⁻ X, ENNReal.ofReal (cf * f X ^ 2) ∂P = ENNReal.ofReal (cf * I0) := by
      rw [hI0def, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hI0.const_mul cf)
        (Filter.Eventually.of_forall fun X => mul_nonneg hcf0 (sq_nonneg _))]
    have htot : ∫⁻ X, ENNReal.ofReal (-(f X ^ 2 * inner ℝ (gradient
        (PairInteraction (N := N) s (β * b * s) 0) X) (softmaxField a X))) ∂P
        ≤ ENNReal.ofReal (Ka * Yb + cf * I0) := by
      refine (lintegral_mono_ae hae).trans ?_
      rw [lintegral_add_right _ hmeas, hL2, ENNReal.ofReal_add (mul_nonneg hKa0 hYb)
        (mul_nonneg hcf0 hI0n)]
      exact add_le_add hL1 le_rfl
    have hfin : ENNReal.ofReal (Ka * Yb + cf * I0) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc _ ≤ (ENNReal.ofReal (Ka * Yb + cf * I0)).toReal := ENNReal.toReal_mono hfin htot
      _ = _ := ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hKa0 hYb) (mul_nonneg hcf0 hI0n))
  linarith [hid, h2, h3, h4, h5]

/-- Absorption arithmetic for `a = 1`. -/
lemma absorb_pert {lam IA I0 E C₀ dd Ka Cw cf Fb : ℝ} (hlam : 0 < lam)
    (h : lam * IA - C₀ * I0 ≤ (dd + 1) * I0 + (I0 + E) + Ka * (Cw * (E + I0 + IA)) + cf * I0)
    (hI0 : 0 ≤ I0) (hE : 0 ≤ E) (hIA : 0 ≤ IA) (hdd : 0 ≤ dd)
    (hKa : 0 ≤ Ka) (hKC : Ka * Cw ≤ lam / 2) (hcf : cf ≤ Fb) (hFb : 0 ≤ Fb) :
    IA ≤ 2 * (|C₀| + dd + 2 + lam / 2 + Fb) / lam * (I0 + E) := by
  have hQ : 0 ≤ E + I0 + IA := by positivity
  have h1 : Ka * (Cw * (E + I0 + IA)) ≤ lam / 2 * (E + I0 + IA) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hKC hQ
  have h2 : cf * I0 ≤ Fb * I0 := mul_le_mul_of_nonneg_right hcf hI0
  have h3 : C₀ * I0 ≤ |C₀| * I0 := mul_le_mul_of_nonneg_right (le_abs_self C₀) hI0
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
  have h4 : 0 ≤ (|C₀| + dd + Fb) * E := by positivity
  have h5 : 0 ≤ lam * E := mul_nonneg hlam.le hE
  have h6 : 0 ≤ lam * I0 := mul_nonneg hlam.le hI0
  have e1 : lam / 2 * (E + I0 + IA) = lam / 2 * E + lam / 2 * I0 + lam / 2 * IA := by ring
  have e2 : 2 * (|C₀| + dd + 2 + lam / 2 + Fb) * (I0 + E) = 2 * (|C₀| * I0) + 2 * (dd * I0)
      + 4 * I0 + lam * I0 + 2 * (Fb * I0) + 2 * ((|C₀| + dd + 2 + Fb) * E) + lam * E := by ring
  have e3 : (dd + 1) * I0 = dd * I0 + I0 := by ring
  rw [e2, mul_comm IA lam]
  linarith

/-- **`cor:Rperturb#confining-estimate` from the perturbed weighted force** (helper with the
explicit premise `PWeightedForce`). -/
theorem pConfiningEstimate_of_pWeightedForce (hWF : PWeightedForce) :
    PConfiningEstimateStmt := by
  intro d s b B lam C₀ Λ L α hpar hL hα0 hα1 hsα
  obtain ⟨hd, hs2, hsd, hb, hB, hlam⟩ := hpar
  obtain ⟨t, c₁, Cw, hst, htd, hc₁, hCw, hWF'⟩ :=
    hWF d s b B lam C₀ Λ L α ⟨hd, hs2, hsd, hb, hB, hlam⟩ hL hα0 hα1 hsα
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have hts : 0 < t - s := by linarith
  -- choice of `c₁'`
  set q := lam / (4 * b * s * (Cw + 1)) with hq
  have hq0 : 0 < q := by positivity
  set c₁' := min c₁ (q ^ (t - s)⁻¹) with hc₁'def
  have hc₁' : 0 < c₁' := lt_min hc₁ (Real.rpow_pos_of_pos hq0 _)
  have hc₁c : c₁' ≤ c₁ := min_le_left _ _
  have hpow : c₁' ^ (t - s) ≤ q := by
    calc c₁' ^ (t - s) ≤ (q ^ (t - s)⁻¹) ^ (t - s) :=
          Real.rpow_le_rpow hc₁'.le (min_le_right _ _) hts.le
      _ = q := Real.rpow_inv_rpow hq0.le hts.ne'
  set Ka := (1 + 1) * b * s * c₁' ^ (t - s) with hKa
  have hKa0 : 0 ≤ Ka := by have := Real.rpow_pos_of_pos hc₁' (t - s); positivity
  have hKC : Ka * Cw ≤ lam / 2 := by
    have h1 : Ka ≤ 2 * b * s * q := by
      rw [hKa]; have : 0 < b * s := by positivity
      nlinarith
    have h2 : 2 * b * s * q * Cw ≤ lam / 2 := by
      rw [hq]
      have hpos : 0 < 4 * b * s * (Cw + 1) := by positivity
      rw [show 2 * b * s * (lam / (4 * b * s * (Cw + 1))) * Cw =
        lam / 2 * (Cw / (Cw + 1)) by field_simp; ring]
      have : Cw / (Cw + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    calc Ka * Cw ≤ 2 * b * s * q * Cw := mul_le_mul_of_nonneg_right h1 hCw
      _ ≤ _ := h2
  set Fb := 2 * B * b * s * c₁' ^ (-s - 1) with hFb
  have hFb0 : 0 ≤ Fb := by have := Real.rpow_pos_of_pos hc₁' (-s - 1); positivity
  set M := |C₀ + L| + (d : ℝ) + 2 + lam / 2 + Fb with hM
  refine ⟨1, 2 * M / lam, one_pos, ?_⟩
  intro N hN2 β hβ0 hβB V hV f hf hfc P rhs
  have hN : 0 < N := by omega
  have hcpl : 0 ≤ β * b * s := by positivity
  obtain ⟨V₀, w, hV₀, hw, rfl⟩ := hV
  have hVs : ContDiff ℝ ∞ (fun x => V₀ x - w x) := hV₀.1.sub hw.1
  have hV1 : ContDiff ℝ 1 (fun x => V₀ x - w x) := hVs.of_le (by norm_cast)
  have hfz : ∀ X, X ∉ tsupport f → f X = 0 := fun X hX => image_eq_zero_of_notMem_tsupport hX
  have hI0 : Integrable (fun X => f X ^ 2) P :=
    integrable_gibbs_of_vanish hN hs hcpl hV1 hfc (hf.continuous.pow 2)
      fun X hX => by simp [hfz X hX]
  have hIA : Integrable (fun X => f X ^ 2 * softmaxMean 1 (radii X)) P :=
    integrable_gibbs_of_vanish hN hs hcpl hV1 hfc
      ((hf.continuous.pow 2).mul (continuous_softmaxMean hN 1)) fun X hX => by simp [hfz X hX]
  set I0 := ∫ X, f X ^ 2 ∂P with hI0def
  set IA := ∫ X, f X ^ 2 * softmaxMean 1 (radii X) ∂P with hIAdef
  set E := PhysicalEnergy P f with hEdef
  have hI0n : 0 ≤ I0 := integral_nonneg fun X => sq_nonneg _
  have hEn : 0 ≤ E := integral_nonneg fun X => sq_nonneg _
  have hAn : ∀ X : ParticleConfig d N, 1 ≤ softmaxMean 1 (radii X) := by
    intro X
    calc (1 : ℝ) = ∑ i, softmaxWeight 1 (radii X) i * 1 := by
          simp [sum_softmaxWeight hN]
      _ ≤ softmaxMean 1 (radii X) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (one_le_bracket _) (softmaxWeight_pos hN 1 _ i).le
  have hIAn : 0 ≤ IA := integral_nonneg fun X =>
    mul_nonneg (sq_nonneg _) (by linarith [hAn X])
  have hWFb := hWF' 1 one_pos le_rfl N hN2 β hβ0 hβB _ ⟨V₀, w, hV₀, hw, rfl⟩ f hf hfc
  simp only at hWFb
  have hcore := outward_core_ineq_pert hN2 hs hb hβ0 one_pos hst hc₁' hc₁c
    (by positivity : 0 ≤ Cw * (E + I0 + IA)) _ hVs (perturbed_conf hV₀ hw) f hf hfc
    hWFb
  simp only at hcore
  have hcfB : 2 * β * b * s * c₁' ^ (-s - 1) ≤ Fb := by
    rw [hFb]
    have : 0 < 2 * b * s * c₁' ^ (-s - 1) := by
      have := Real.rpow_pos_of_pos hc₁' (-s - 1); positivity
    nlinarith
  have hIAb : IA ≤ 2 * M / lam * (I0 + E) := by
    rw [hM]
    refine absorb_pert hlam ?_ hI0n hEn hIAn (Nat.cast_nonneg d) hKa0 hKC hcfB hFb0
    have e : (1 + 1) * b * s * c₁' ^ (t - s) * (Cw * (E + I0 + IA)) = Ka * (Cw * (E + I0 + IA)) :=
      by rw [hKa]
    linarith [hcore]
  have hIAeq : ∫⁻ X, ENNReal.ofReal (f X ^ 2 * softmaxMean 1 (radii X)) ∂P
      = ENNReal.ofReal IA :=
    (ofReal_integral_eq_lintegral_ofReal hIA (Filter.Eventually.of_forall fun X =>
      mul_nonneg (sq_nonneg _) (by linarith [hAn X]))).symm
  have hrhs : rhs = I0 + E := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hIAeq, hrhs]; exact ENNReal.ofReal_le_ofReal hIAb
  · calc ∫⁻ X, ENNReal.ofReal (f X ^ 2 * Real.log (softmaxNorm 1 (radii X) / N)) ∂P
        ≤ ∫⁻ X, ENNReal.ofReal (1 * (f X ^ 2 * softmaxMean 1 (radii X))) ∂P := by
          refine lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (log_softmaxNorm_div_le hN 1 (radii X))
            (sq_nonneg (f X))
          linarith
      _ = ENNReal.ofReal IA := by simp_rw [one_mul]; exact hIAeq
      _ ≤ ENNReal.ofReal (1 * (2 * M / lam * rhs)) := by
          rw [one_mul, hrhs]; exact ENNReal.ofReal_le_ofReal hIAb
  · have hlogN : 0 ≤ (1 : ℝ)⁻¹ * Real.log N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have := Real.log_nonneg this
      positivity
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    calc ∫⁻ X, ENNReal.ofReal (f X ^ 2 * ⨆ i, radii X i) ∂P
        ≤ ∫⁻ X, ENNReal.ofReal (f X ^ 2 * softmaxMean 1 (radii X)
            + (1 : ℝ)⁻¹ * Real.log N * f X ^ 2) ∂P := by
          refine lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_
          have hsup : ⨆ i, radii X i ≤ softmaxMean 1 (radii X) + (1 : ℝ)⁻¹ * Real.log N :=
            ciSup_le fun i => ((logMaxConsequences hN one_pos (radii X)).2.2.2 i).1.trans
              ((logMaxConsequences hN one_pos (radii X)).2.2.2 i).2
          have := mul_le_mul_of_nonneg_left hsup (sq_nonneg (f X))
          linarith
      _ = ENNReal.ofReal (IA + (1 : ℝ)⁻¹ * Real.log N * I0) := by
          rw [hIAdef, hI0def, ← integral_const_mul, ← integral_add hIA (hI0.const_mul _)]
          refine (ofReal_integral_eq_lintegral_ofReal
            (f := fun X => f X ^ 2 * softmaxMean 1 (radii X) + (1 : ℝ)⁻¹ * Real.log N * f X ^ 2)
            (hIA.add (hI0.const_mul _)) (Filter.Eventually.of_forall fun X => ?_)).symm
          have := hAn X
          have : 0 ≤ f X ^ 2 * softmaxMean 1 (radii X) := mul_nonneg (sq_nonneg _) (by linarith)
          exact add_nonneg this (mul_nonneg hlogN (sq_nonneg _))
      _ ≤ _ := by
          rw [hrhs]
          exact ENNReal.ofReal_le_ofReal (by linarith)

end RieszPoincare.Providers.PConfining
