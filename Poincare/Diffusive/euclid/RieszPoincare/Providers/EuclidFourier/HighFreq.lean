import RieszPoincare.Providers.EuclidFourier.LimitPrep

/-!
# `LimitHighFreqStmt` from the finite-`N` annular shear bound

`ShearFiniteStmt` is the finite-`N` straight-shear inequality of `pr:macroeu#annular-shear-bound`
(source L2655–L2657: "the local covariance of this second family is constant in `R`; its kinetic
cost is at most `C N 𝓔`"), stated for the annular family with uniform weights on
`R ≤ |k| ≤ 2R`, `R ≥ 1`.  It is a residual interface (NOT a source node) and is proved in
`ShearFinite.lean`.

`limitHighFreq_of_shearFinite : ShearFiniteStmt → LimitHighFreqStmt` follows the source
(L2671–L2707): the cut-off kernel `cutK` passes to the limit through `LawLimit`; the uniform
diagonal error is controlled by `eq:eumoment`; for `Θ`-a.e. `μ` the annular identity and `euMult`
bound `∫ min(|ℓ|²,R²)|ℓ|^{-p}|μ̂|²`; `δ ↓ 0`, then `R ↑ ∞` by monotone convergence; finally
`μ̂ ∈ L²` gives `μ ≪ vol` (`absolutelyContinuous_of_charFun`).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal BoundedContinuousFunction ContDiff

namespace RieszPoincare.EuclidFourier

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidLimReg RieszPoincare.EuclidMacro

variable {d : ℕ}

/-- **Finite-`N` annular straight-shear bound** (residual interface). -/
def ShearFiniteStmt : Prop :=
  ∀ (d : ℕ) (s b Lam : ℝ), KernelRange d s b → 0 < Lam → ∀ (N : ℕ), 0 < N → ∀ (β : ℝ), 0 < β →
  ∀ V : OneParticle d → ℝ, ContDiff ℝ ∞ V →
    (∀ x u, fderiv ℝ (fderiv ℝ V) x u u ≤ Lam * ‖u‖ ^ 2) →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ R : ℝ, 1 ≤ R →
    Integrable (fun X => f X ^ 2 * pairNegT s R X) (macroLaw d N s b β V) ∧
    β * b * ∫ X, f X ^ 2 * pairNegT s R X ∂(macroLaw d N s b β V) ≤
      2 * (N : ℝ) ^ 2 * ((d : ℝ) - 1) * (PhysicalEnergy (macroLaw d N s b β V) f +
        Lam * ∫ X, f X ^ 2 ∂(macroLaw d N s b β V))

/-- The mean pair energy is integrable over the limit law (source L2667–L2669), in the
monotone-limit form of E-15's `limit_finitePairEnergy`. -/
lemma limit_pairEnergy_lintegral {d : ℕ} {s b B lam Lam C₀ : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ} {β : ℝ}
    {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ} {f : ∀ k, ParticleConfig d (N k) → ℝ}
    (hset : MacroSetting d s b B lam Lam C₀ N βs β Vs V f) (hβ : 0 < β) {σ : ℕ → ℕ}
    (hσ : StrictMono σ) {Θ : Measure (ProbabilityMeasure (OneParticle d))}
    [IsProbabilityMeasure Θ]
    (hlaw : LawLimit (fun k => testLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k)) (f (σ k))) Θ)
    {t₀ : ℝ} (hst : s < t₀) (htd : t₀ < d) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∫⁻ μ, (⨆ m : ℕ, ENNReal.ofReal (pairF t₀ (1 / ((m : ℝ) + 1)) μ)) ∂Θ ≤ ENNReal.ofReal Cb := by
  obtain ⟨hK, hN, hβB, hβlim, hW, hfs, hfc, hf1, hE⟩ := hset
  obtain ⟨hlam, hLam, hC0, hVs, hH, hrad, h0, -⟩ := hW
  obtain ⟨hd, hs1, hsd, hb⟩ := hK
  have hs : 0 < s := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                        linarith
  have ht0 : 0 ≤ t₀ := by linarith
  have hB0 : 0 ≤ B := (hβB 0).1.trans (hβB 0).2
  obtain ⟨C, hC⟩ := euMoment d s b B lam Lam C₀ t₀ ⟨hd, hs1, hsd, hb⟩ hB0 hlam hLam hC0 hst htd
  set C' := max C 0 * (1 + (Lam + B)) with hC'
  have hC'0 : 0 ≤ C' := mul_nonneg (le_max_right _ _) (by linarith)
  set Cb := 2 / β * C' with hCb
  have hNσ : StrictMono (N ∘ σ) := hN.comp hσ
  have hev : ∀ᶠ k in atTop, 2 ≤ N (σ k) ∧ β / 2 < βs (σ k) ∧
      PhysicalEnergy (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) (f (σ k)) ≤ 1 := by
    have e1 : ∀ᶠ k in atTop, 2 ≤ N (σ k) :=
      eventually_atTop.2 ⟨2, fun k hk => le_trans hk (hNσ.id_le k)⟩
    have e2 : ∀ᶠ k in atTop, β / 2 < βs (σ k) :=
      (hβlim.comp hσ.tendsto_atTop).eventually (lt_mem_nhds (by linarith))
    have e3 : ∀ᶠ k in atTop,
        PhysicalEnergy (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) (f (σ k)) ≤ 1 :=
      (hE.comp hσ.tendsto_atTop).eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [e1, e2, e3] with k h1 h2 h3 using ⟨h1, h2, h3⟩
  have hbound : ∀ ε (hε : 0 < ε), ∀ᶠ k in atTop,
      ∫ X, pairFb t₀ ε ht0 hε (empiricalProb X) ∂(testLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))
        (f (σ k))) ≤ Cb + ε ^ (-t₀) / (N (σ k) : ℝ) := by
    intro ε hε
    filter_upwards [hev] with k ⟨hk2, hkβ, hkE⟩
    have hβk : 0 < βs (σ k) := by linarith
    have hEn : 0 ≤ PhysicalEnergy (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) (f (σ k)) :=
      integral_nonneg fun X => sq_nonneg _
    have hA := hC (N (σ k)) hk2 (βs (σ k)) (hβB _).1 (hβB _).2 (Vs (σ k)) (hVs _) (hH _)
      (hrad _) (h0 _) (f (σ k)) (hfs _) (hfc _)
    rw [hf1 (σ k), mul_one] at hA
    have hA' := hA.trans (ENNReal.ofReal_le_ofReal (show C * (PhysicalEnergy
        (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) (f (σ k)) + (Lam + βs (σ k))) ≤ C' by
      have hX : 0 ≤ PhysicalEnergy (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) (f (σ k)) +
          (Lam + βs (σ k)) := by linarith
      have hY : PhysicalEnergy (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) (f (σ k)) +
          (Lam + βs (σ k)) ≤ 1 + (Lam + B) := by linarith [(hβB (σ k)).2]
      calc C * _ ≤ max C 0 * _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
        _ ≤ C' := mul_le_mul_of_nonneg_left hY (le_max_right _ _)))
    have hmain := expect_pairF_le (by omega) hs hb hβk ht0 hε hC'0 (hVs (σ k)).continuous
      (hfs (σ k)).continuous (hf1 (σ k)) hA'
    have hdiv : C' / βs (σ k) ≤ Cb := by
      rw [hCb, div_le_iff₀ hβk]
      have : 2 / β * βs (σ k) ≥ 1 := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hβ]; linarith
      nlinarith
    calc ∫ X, pairFb t₀ ε ht0 hε (empiricalProb X) ∂_ = ∫ X, pairF t₀ ε (empiricalProb X) ∂_ := rfl
      _ ≤ _ := hmain
      _ ≤ _ := by linarith
  have hlimit : ∀ ε (hε : 0 < ε), ∫ μ, pairF t₀ ε μ ∂Θ ≤ Cb := by
    intro ε hε
    have h1 := hlaw (pairFb t₀ ε ht0 hε)
    have hNt : Tendsto (fun k => (N (σ k) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hNσ.tendsto_atTop
    have h2 : Tendsto (fun k => Cb + ε ^ (-t₀) / (N (σ k) : ℝ)) atTop (𝓝 Cb) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hNt)
    exact le_of_tendsto_of_tendsto h1 h2 (hbound ε hε)
  set G : ℕ → ProbabilityMeasure (OneParticle d) → ℝ≥0∞ :=
    fun m μ => ENNReal.ofReal (pairF t₀ (1 / ((m : ℝ) + 1)) μ) with hG
  have hGmeas : ∀ m, Measurable (G m) := fun m =>
    ENNReal.measurable_ofReal.comp (continuous_pairF ht0 (one_div_succ_pos m)).measurable
  have hGmono : Monotone G := fun m m' h μ =>
    ENNReal.ofReal_le_ofReal (pairF_anti ht0 (one_div_succ_pos m') (one_div_succ_anti h) μ)
  have hGint : ∀ m, ∫⁻ μ, G m μ ∂Θ ≤ ENNReal.ofReal Cb := fun m => by
    simp only [hG]
    rw [← ofReal_integral_eq_lintegral_ofReal (show Integrable
      (fun μ => pairF t₀ (1 / ((m : ℝ) + 1)) μ) Θ from
        (pairFb t₀ _ ht0 (one_div_succ_pos m)).integrable Θ)
      (Eventually.of_forall fun μ => pairF_nonneg (one_div_succ_pos m) μ)]
    exact ENNReal.ofReal_le_ofReal (hlimit _ (one_div_succ_pos m))
  refine ⟨Cb, by positivity, ?_⟩
  rw [lintegral_iSup hGmeas hGmono]; exact iSup_le hGint


lemma continuous_particlePosition {N : ℕ} (i : Fin N) :
    Continuous fun X : ParticleConfig d N => ParticlePosition X i :=
  (EuclidIBP.posCLM d N i).continuous.congr fun X => EuclidIBP.posCLM_apply i X

lemma measurable_distinctPairSum {N : ℕ} (t : ℝ) :
    Measurable (distinctPairSum (d := d) (N := N) t) := by
  unfold distinctPairSum
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  by_cases hij : i = j
  · simp only [hij, ne_eq, not_true_eq_false, if_false]; exact measurable_const
  · simp only [ne_eq, hij, not_false_eq_true, if_true]
    exact (((continuous_particlePosition i).sub (continuous_particlePosition j)).norm.measurable).pow_const _

/-- **Expected cut-off pair functional under `ν_N = f² P_N`.** -/
lemma expect_cutF_le {n : ℕ} (hn : 0 < n) {s b β R δ t Q1 Q2 : ℝ} (hs : 0 < s) (hd : 1 ≤ d)
    (hR : 0 < R) (hδ : 0 < δ) (hst : s ≤ t) {V : OneParticle d → ℝ}
    {f : ParticleConfig d n → ℝ} (hf : Continuous f) (hQ2 : 0 ≤ Q2)
    (h1 : ∫ X, f X ^ 2 ∂(macroLaw d n s b β V) = 1)
    (hneg : Integrable (fun X => f X ^ 2 * pairNegT s R X) (macroLaw d n s b β V))
    (hnegb : ∫ X, f X ^ 2 * pairNegT s R X ∂(macroLaw d n s b β V) ≤ (n : ℝ) ^ 2 * Q1)
    (hdps : ∫⁻ X, ENNReal.ofReal (f X ^ 2 * distinctPairSum t X) ∂(macroLaw d n s b β V) ≤
      ENNReal.ofReal ((n : ℝ) ^ 2 * Q2)) :
    ∫ X, cutF s R δ (empiricalProb X) ∂(testLaw d n s b β V f) ≤
      Q1 + cK d s * (2 * R) ^ 2 * (2 * δ) ^ (t - s) * Q2 := by
  set P := macroLaw d n s b β V
  set c := cK d s * (2 * R) ^ 2 * (2 * δ) ^ (t - s) with hc
  have hc0 : 0 ≤ c := by
    have := cK_nonneg (d := d) hs hd
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * δ) (t - s)
    positivity
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [testLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun X => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  have hf2 : Integrable (fun X => f X ^ 2) P :=
    Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  have hcont : Continuous fun X : ParticleConfig d n => cutF s R δ (empiricalProb X) :=
    (continuous_cutF hs hd hR hδ).comp continuous_empiricalProb
  have hL : Integrable (fun X => f X ^ 2 * cutF s R δ (empiricalProb X)) P := by
    have := hf2.bdd_mul (c := cK d s * (2 * R) ^ 2 * δ ^ (-s)) hcont.aestronglyMeasurable
      (Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs]; exact abs_cutF_le hs hd hR hδ _)
    exact this.congr (Eventually.of_forall fun X => by simp only; ring)
  have hdm : Measurable fun X => f X ^ 2 * distinctPairSum (d := d) t X :=
    (hf.measurable.pow_const 2).mul (measurable_distinctPairSum t)
  have hdnn : ∀ X, 0 ≤ f X ^ 2 * distinctPairSum (d := d) t X := fun X =>
    mul_nonneg (sq_nonneg _) (distinctPairSum_nonneg t X)
  have hdI : Integrable (fun X => f X ^ 2 * distinctPairSum (d := d) t X) P := by
    refine ⟨hdm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hdnn)]
    exact lt_of_le_of_lt hdps ENNReal.ofReal_lt_top
  have hdint : ∫ X, f X ^ 2 * distinctPairSum (d := d) t X ∂P ≤ (n : ℝ) ^ 2 * Q2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hdnn) hdm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hdps
  calc ∫ X, f X ^ 2 * cutF s R δ (empiricalProb X) ∂P
      ≤ ∫ X, ((n : ℝ) ^ 2)⁻¹ * (f X ^ 2 * pairNegT s R X +
          c * (f X ^ 2 * distinctPairSum t X)) ∂P := by
        refine integral_mono hL ((hneg.add (hdI.const_mul c)).const_mul _) fun X => ?_
        have h := cutF_empirical_le hn hs hd hR hδ hst X
        have := mul_le_mul_of_nonneg_left h (sq_nonneg (f X))
        calc f X ^ 2 * cutF s R δ (empiricalProb X)
            ≤ f X ^ 2 * (((n : ℝ) ^ 2)⁻¹ * (pairNegT s R X + c * distinctPairSum t X)) := this
          _ = _ := by ring
    _ = ((n : ℝ) ^ 2)⁻¹ * (∫ X, f X ^ 2 * pairNegT s R X ∂P +
          c * ∫ X, f X ^ 2 * distinctPairSum t X ∂P) := by
        rw [integral_const_mul, integral_add hneg (hdI.const_mul c), integral_const_mul]
    _ ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) ^ 2 * Q1 + c * ((n : ℝ) ^ 2 * Q2)) := by gcongr
    _ = Q1 + c * Q2 := by field_simp


lemma negb_aux {n d : ℕ} {β βk b Lam E Xv : ℝ} (hβ : 0 < β) (hb : 0 < b) (hkβ : β / 2 < βk)
    (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hLam : 0 < Lam) (hd : (2 : ℝ) ≤ d)
    (h : βk * b * Xv ≤ 2 * (n : ℝ) ^ 2 * ((d : ℝ) - 1) * (E + Lam)) :
    Xv ≤ (n : ℝ) ^ 2 * (4 * (((d : ℝ) - 1) * (1 + Lam)) / (β * b)) := by
  have hd10 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hY : 2 * (n : ℝ) ^ 2 * ((d : ℝ) - 1) * (E + Lam) ≤
      2 * (n : ℝ) ^ 2 * (((d : ℝ) - 1) * (1 + Lam)) := by
    have := mul_le_mul_of_nonneg_left (show E + Lam ≤ 1 + Lam by linarith) hd10
    have h2 : 0 ≤ 2 * (n : ℝ) ^ 2 := by positivity
    calc 2 * (n : ℝ) ^ 2 * ((d : ℝ) - 1) * (E + Lam)
        = 2 * (n : ℝ) ^ 2 * (((d : ℝ) - 1) * (E + Lam)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this h2
  have hP : 0 ≤ ((d : ℝ) - 1) * (1 + Lam) := mul_nonneg hd10 (by linarith)
  have hXv := h.trans hY
  have hbb : β / 2 * b ≤ βk * b := by gcongr
  by_cases hX0 : Xv ≤ 0
  · have : 0 ≤ (n : ℝ) ^ 2 * (4 * (((d : ℝ) - 1) * (1 + Lam)) / (β * b)) := by positivity
    linarith
  · push Not at hX0
    have h2 : β / 2 * b * Xv ≤ 2 * (n : ℝ) ^ 2 * (((d : ℝ) - 1) * (1 + Lam)) :=
      le_trans (mul_le_mul_of_nonneg_right hbb hX0.le) hXv
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith

lemma dps_aux {β βk C' : ℝ} (hβ : 0 < β) (hkβ : β / 2 < βk) (hC'0 : 0 ≤ C') {n : ℕ}
    (hn : 0 < n) {L : ℝ≥0∞} (hA : ENNReal.ofReal (βk / (n : ℝ) ^ 2) * L ≤ ENNReal.ofReal C') :
    L ≤ ENNReal.ofReal ((n : ℝ) ^ 2 * (2 * C' / β)) := by
  have hβk : 0 < βk := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  · have e1 : ENNReal.ofReal ((n : ℝ) ^ 2 / βk) * ENNReal.ofReal (βk / (n : ℝ) ^ 2) = 1 := by
      rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hβk.le)]
      rw [show (n : ℝ) ^ 2 / βk * (βk / (n : ℝ) ^ 2) = 1 by field_simp]
      simp
    calc L = ENNReal.ofReal ((n : ℝ) ^ 2 / βk) * (ENNReal.ofReal (βk / (n : ℝ) ^ 2) * L) := by
          rw [← mul_assoc, e1, one_mul]
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ 2 / βk) * ENNReal.ofReal C' := by gcongr
      _ = ENNReal.ofReal ((n : ℝ) ^ 2 / βk * C') := by
          rw [ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hβk.le)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : (n : ℝ) ^ 2 / βk ≤ (n : ℝ) ^ 2 * (2 / β) := by
            rw [div_le_iff₀ hβk]
            have : 2 / β * βk ≥ 1 := by
              rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hβ]; linarith
            nlinarith [sq_nonneg (n : ℝ)]
          calc (n : ℝ) ^ 2 / βk * C' ≤ (n : ℝ) ^ 2 * (2 / β) * C' := by gcongr
            _ = _ := by ring

/-- **`LimitHighFreqStmt` from the finite-`N` annular shear bound.** -/
theorem limitHighFreq_of_shearFinite (hF : ShearFiniteStmt) : LimitHighFreqStmt := by
  intro d s b B lam Lam C₀ N βs β Vs V f hset hβ σ hσ Θ hΘ hlaw
  have hset' := hset
  obtain ⟨hK, hN, hβB, hβlim, hW, hfs, hfc, hf1, hE⟩ := hset
  obtain ⟨hlam, hLam, hC0, hVs, hH, hrad, h0, -⟩ := hW
  obtain ⟨hd, hs1, hsd, hb⟩ := hK
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  set t₀ : ℝ := (s + d) / 2 with ht₀
  have hst : s < t₀ := by rw [ht₀]; linarith
  have htd : t₀ < d := by rw [ht₀]; linarith
  have ht0 : 0 < t₀ := by linarith
  have hB0 : 0 ≤ B := (hβB 0).1.trans (hβB 0).2
  obtain ⟨C, hC⟩ := euMoment d s b B lam Lam C₀ t₀ ⟨hd, hs1, hsd, hb⟩ hB0 hlam hLam hC0 hst htd
  obtain ⟨ce, hce, hmult⟩ := euMult d s hd hs1 hsd
  obtain ⟨Cb, hCb0, hCb⟩ := limit_pairEnergy_lintegral hset' hβ hσ hlaw hst htd
  set S : ProbabilityMeasure (OneParticle d) → ℝ≥0∞ :=
    fun μ => ⨆ m : ℕ, ENNReal.ofReal (pairF t₀ (1 / ((m : ℝ) + 1)) μ) with hS
  have hSm : Measurable S := Measurable.iSup fun m =>
    ENNReal.measurable_ofReal.comp (continuous_pairF ht0.le (one_div_succ_pos m)).measurable
  have hSfin : ∀ᵐ μ ∂Θ, S μ < ⊤ := ae_lt_top hSm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hCb)
  set C' : ℝ := max C 0 * (1 + (Lam + B)) with hC'
  have hC'0 : 0 ≤ C' := mul_nonneg (le_max_right _ _) (by linarith)
  set B0 : ℝ := 4 * (((d : ℝ) - 1) * (1 + Lam)) / (β * b) with hB0def
  set B1 : ℝ := 2 * C' / β with hB1def
  have hB1 : 0 ≤ B1 := by positivity
  have hB00 : 0 ≤ B0 := by
    have : 0 ≤ ((d : ℝ) - 1) * (1 + Lam) := mul_nonneg (by linarith) (by linarith)
    positivity
  set K : ℝ≥0∞ := ENNReal.ofReal (Real.Gamma (s / 2) / (cRiesz d s * ce)) with hKdef
  have hNσ : StrictMono (N ∘ σ) := hN.comp hσ
  have hev : ∀ᶠ k in atTop, 2 ≤ N (σ k) ∧ β / 2 < βs (σ k) ∧
      PhysicalEnergy (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) (f (σ k)) ≤ 1 := by
    have e1 : ∀ᶠ k in atTop, 2 ≤ N (σ k) :=
      eventually_atTop.2 ⟨2, fun k hk => le_trans hk (hNσ.id_le k)⟩
    have e2 : ∀ᶠ k in atTop, β / 2 < βs (σ k) :=
      (hβlim.comp hσ.tendsto_atTop).eventually (lt_mem_nhds (by linarith))
    have e3 : ∀ᶠ k in atTop,
        PhysicalEnergy (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) (f (σ k)) ≤ 1 :=
      (hE.comp hσ.tendsto_atTop).eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [e1, e2, e3] with k h1 h2 h3 using ⟨h1, h2, h3⟩
  -- (B) the limit of the cut-off functional
  have hcut : ∀ R : ℝ, 1 ≤ R → ∀ δ (hδ : 0 < δ), ∫ μ, cutF s R δ μ ∂Θ ≤
      B0 + cK d s * (2 * R) ^ 2 * (2 * δ) ^ (t₀ - s) * B1 := by
    intro R hR δ hδ
    have hR0 : 0 < R := by linarith
    have h1 := hlaw (cutFB (d := d) hs hd1 hR0 hδ)
    refine le_of_tendsto h1 ?_
    filter_upwards [hev] with k ⟨hk2, hkβ, hkE⟩
    set n := N (σ k)
    have hn : 0 < n := by omega
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hβk : 0 < βs (σ k) := by linarith
    have hEn : 0 ≤ PhysicalEnergy (macroLaw d n s b (βs (σ k)) (Vs (σ k))) (f (σ k)) :=
      integral_nonneg fun X => sq_nonneg _
    obtain ⟨hneg, hnegb0⟩ := hF d s b Lam ⟨hd, hs1, hsd, hb⟩ hLam n hn (βs (σ k)) hβk
      (Vs (σ k)) (hVs _) (hH _) (f (σ k)) (hfs _) (hfc _) R hR
    rw [hf1 (σ k), mul_one] at hnegb0
    have hnegb : ∫ X, f (σ k) X ^ 2 * pairNegT s R X ∂(macroLaw d n s b (βs (σ k)) (Vs (σ k))) ≤
        (n : ℝ) ^ 2 * B0 :=
      negb_aux hβ hb hkβ hEn hkE hLam hd2 hnegb0
    have hA := hC n hk2 (βs (σ k)) (hβB _).1 (hβB _).2 (Vs (σ k)) (hVs _) (hH _)
      (hrad _) (h0 _) (f (σ k)) (hfs _) (hfc _)
    rw [hf1 (σ k), mul_one] at hA
    have hA' := hA.trans (ENNReal.ofReal_le_ofReal (show C * (PhysicalEnergy
        (macroLaw d n s b (βs (σ k)) (Vs (σ k))) (f (σ k)) + (Lam + βs (σ k))) ≤ C' by
      have hX : 0 ≤ PhysicalEnergy (macroLaw d n s b (βs (σ k)) (Vs (σ k))) (f (σ k)) +
          (Lam + βs (σ k)) := by linarith
      have hY : PhysicalEnergy (macroLaw d n s b (βs (σ k)) (Vs (σ k))) (f (σ k)) +
          (Lam + βs (σ k)) ≤ 1 + (Lam + B) := by linarith [(hβB (σ k)).2]
      calc C * _ ≤ max C 0 * _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
        _ ≤ C' := mul_le_mul_of_nonneg_left hY (le_max_right _ _)))
    have hdps : ∫⁻ X, ENNReal.ofReal (f (σ k) X ^ 2 * distinctPairSum t₀ X)
        ∂(macroLaw d n s b (βs (σ k)) (Vs (σ k))) ≤ ENNReal.ofReal ((n : ℝ) ^ 2 * B1) :=
      dps_aux hβ hkβ hC'0 hn hA'
    exact expect_cutF_le hn hs hd1 hR0 hδ hst.le (hfs _).continuous hB1 (hf1 (σ k)) hneg hnegb
      hdps
  -- (C) the Fourier bound for `Θ`-a.e. `μ`
  have hgood : ∀ R : ℝ, 1 ≤ R → ∀ δ : ℝ, 0 < δ → ∀ μ : ProbabilityMeasure (OneParticle d),
      S μ < ⊤ → Jfun s R (μ : Measure (OneParticle d)) ≤
        K * ENNReal.ofReal (cutF s R δ μ + cK d s * (2 * R) ^ 2 * (2 * δ) ^ (t₀ - s) *
          (S μ).toReal) ∧
        0 ≤ cutF s R δ μ + cK d s * (2 * R) ^ 2 * (2 * δ) ^ (t₀ - s) * (S μ).toReal := by
    intro R hR δ hδ μ hSμ
    have hR0 : 0 < R := by linarith
    set cδ := cK d s * (2 * R) ^ 2 * (2 * δ) ^ (t₀ - s) with hcδ
    have hcδ0 : 0 ≤ cδ := by
      have := cK_nonneg (d := d) hs hd1
      have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * δ) (t₀ - s)
      positivity
    have hpe : pairEnergy t₀ (μ : Measure (OneParticle d)) ≤ S μ := pairEnergy_le_iSup ht0 μ
    have hpe' : pairEnergy t₀ (μ : Measure (OneParticle d)) < ⊤ := lt_of_le_of_lt hpe hSμ
    have hEs := sEnergy_lt_top μ hs hst.le hpe'
    obtain ⟨hint, hintF, hid⟩ := annular_identity (μ : Measure (OneParticle d)) hs hsd hd1 hR0 hEs
    have hJ := Jfun_le (μ : Measure (OneParticle d)) hs hsd hd1 hR0 hce (hmult R hR0) hEs
    -- nonnegativity of the pair functional
    have hnn : 0 ≤ ∫ p, negT s R (p.1 - p.2) ∂((μ : Measure (OneParticle d)).prod μ) := by
      have hF0 : 0 ≤ ∫ ℓ, -annularMultiplier d s R ℓ * ‖charFun (μ : Measure (OneParticle d)) ℓ‖ ^ 2 := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_ne_point hd1 0] with ℓ hℓ
        refine mul_nonneg (le_trans ?_ (hmult R hR0 ℓ hℓ)) (sq_nonneg _)
        have := Real.rpow_nonneg (norm_nonneg ℓ) (-((d : ℝ) - s))
        have : 0 ≤ min (‖ℓ‖ ^ 2) (R ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
        positivity
      have hG := Real.Gamma_pos_of_pos (by linarith : 0 < s / 2)
      have hcR := cRiesz_pos (d := d) hsd
      have : 0 ≤ Real.Gamma (s / 2) * ∫ p, negT s R (p.1 - p.2) ∂((μ : Measure (OneParticle d)).prod μ) := by
        rw [hid]; positivity
      exact nonneg_of_mul_nonneg_right this hG
    -- the diagonal error
    have hpow : ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (-t₀)) ∂((μ : Measure (OneParticle d)).prod μ) ≤
        pairEnergy t₀ (μ : Measure (OneParticle d)) := by
      rw [pairEnergy_eq_prod]; exact lintegral_mono fun p => ofReal_rpow_le_edist ht0 p.1 p.2
    have hpm : Measurable fun p : OneParticle d × OneParticle d => ‖p.1 - p.2‖ ^ (-t₀) := by
      fun_prop
    have hpI : Integrable (fun p : OneParticle d × OneParticle d => ‖p.1 - p.2‖ ^ (-t₀))
        ((μ : Measure (OneParticle d)).prod μ) := by
      refine ⟨hpm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p =>
        Real.rpow_nonneg (norm_nonneg _) _)]
      exact lt_of_le_of_lt hpow hpe'
    have hpInt : ∫ p, ‖p.1 - p.2‖ ^ (-t₀) ∂((μ : Measure (OneParticle d)).prod μ) ≤ (S μ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p =>
        Real.rpow_nonneg (norm_nonneg _) _) hpm.aestronglyMeasurable]
      exact ENNReal.toReal_mono hSμ.ne (hpow.trans hpe)
    have hcI : Integrable (fun p : OneParticle d × OneParticle d => cutK s R δ (p.1 - p.2))
        ((μ : Measure (OneParticle d)).prod μ) :=
      (cutKB (d := d) hs hd1 hR0 hδ).integrable _
    have hle : ∫ p, negT s R (p.1 - p.2) ∂((μ : Measure (OneParticle d)).prod μ) ≤
        cutF s R δ μ + cδ * (S μ).toReal := by
      have h1 : ∫ p, negT s R (p.1 - p.2) ∂((μ : Measure (OneParticle d)).prod μ) ≤
          ∫ p, (cutK s R δ (p.1 - p.2) + cδ * ‖p.1 - p.2‖ ^ (-t₀))
            ∂((μ : Measure (OneParticle d)).prod μ) := by
        refine integral_mono hint (hcI.add (hpI.const_mul cδ)) fun p => ?_
        have := abs_negT_sub_cutK_le hs hd1 hR0 hδ hst.le (p.1 - p.2)
        rw [abs_le] at this
        simp only; linarith [this.2]
      rw [integral_add hcI (hpI.const_mul cδ), integral_const_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left hpInt hcδ0
      unfold cutF
      linarith
    refine ⟨hJ.trans ?_, le_trans hnn hle⟩
    gcongr
  -- (D) integrated bound for fixed `R`, `δ`
  have hint_S : Integrable (fun μ => (S μ).toReal) Θ :=
    integrable_toReal_of_lintegral_ne_top hSm.aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hCb)
  have hS_int : ∫ μ, (S μ).toReal ∂Θ ≤ Cb := by
    rw [integral_toReal hSm.aemeasurable hSfin]
    exact ENNReal.toReal_le_of_le_ofReal hCb0 hCb
  have hD : ∀ R : ℝ, 1 ≤ R → ∀ δ : ℝ, 0 < δ →
      ∫⁻ μ, Jfun s R (μ : Measure (OneParticle d)) ∂Θ ≤
        K * ENNReal.ofReal (B0 + cK d s * (2 * R) ^ 2 * (2 * δ) ^ (t₀ - s) * (B1 + Cb)) := by
    intro R hR δ hδ
    have hR0 : 0 < R := by linarith
    set cδ := cK d s * (2 * R) ^ 2 * (2 * δ) ^ (t₀ - s) with hcδ
    have hcδ0 : 0 ≤ cδ := by
      have := cK_nonneg (d := d) hs hd1
      have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * δ) (t₀ - s)
      positivity
    have hHI : Integrable (fun μ => cutF s R δ μ + cδ * (S μ).toReal) Θ :=
      ((cutFB (d := d) hs hd1 hR0 hδ).integrable Θ).add (hint_S.const_mul cδ)
    have hae := hSfin.mono fun μ hμ => hgood R hR δ hδ μ hμ
    calc ∫⁻ μ, Jfun s R (μ : Measure (OneParticle d)) ∂Θ
        ≤ ∫⁻ μ, K * ENNReal.ofReal (cutF s R δ μ + cδ * (S μ).toReal) ∂Θ :=
          lintegral_mono_ae (hae.mono fun μ h => h.1)
      _ = K * ENNReal.ofReal (∫ μ, (cutF s R δ μ + cδ * (S μ).toReal) ∂Θ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ofReal_integral_eq_lintegral_ofReal hHI (hae.mono fun μ h => h.2)]
      _ ≤ K * ENNReal.ofReal (B0 + cδ * (B1 + Cb)) := by
          gcongr
          rw [integral_add (f := fun μ => cutF s R δ μ) (g := fun μ => cδ * (S μ).toReal)
            ((cutFB (d := d) hs hd1 hR0 hδ).integrable Θ) (hint_S.const_mul cδ),
            integral_const_mul]
          have h1 : ∫ μ, cutF s R δ μ ∂Θ ≤ B0 + cδ * B1 := hcut R hR δ hδ
          have h2 := mul_le_mul_of_nonneg_left hS_int hcδ0
          linarith
  -- (E) `δ ↓ 0`
  have hE' : ∀ R : ℝ, 1 ≤ R → ∫⁻ μ, Jfun s R (μ : Measure (OneParticle d)) ∂Θ ≤
      K * ENNReal.ofReal B0 := by
    intro R hR
    have hlim : Tendsto (fun m : ℕ => K * ENNReal.ofReal (B0 + cK d s * (2 * R) ^ 2 *
        (2 * (1 / ((m : ℝ) + 1))) ^ (t₀ - s) * (B1 + Cb))) atTop (𝓝 (K * ENNReal.ofReal B0)) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
      refine ENNReal.tendsto_ofReal ?_
      have h1 : Tendsto (fun m : ℕ => 2 * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
        rwa [mul_zero] at this
      have h2 : Tendsto (fun m : ℕ => (2 * (1 / ((m : ℝ) + 1))) ^ (t₀ - s)) atTop (𝓝 0) := by
        have := ((Real.continuous_rpow_const (by linarith : 0 ≤ t₀ - s)).tendsto 0).comp h1
        rw [Real.zero_rpow (by linarith)] at this
        exact this
      have := ((h2.const_mul (cK d s * (2 * R) ^ 2)).mul_const (B1 + Cb)).const_add B0
      convert this using 2
      ring
    refine ge_of_tendsto' hlim fun m => ?_
    exact hD R hR (1 / ((m : ℝ) + 1)) (one_div_succ_pos m)
  -- (F) `R ↑ ∞`
  set J : ℕ → ProbabilityMeasure (OneParticle d) → ℝ≥0∞ :=
    fun n μ => Jfun s ((n : ℝ) + 1) (μ : Measure (OneParticle d)) with hJdef
  have hJm : ∀ n, Measurable (J n) := fun n => measurable_Jfun s _
  have hJmono : Monotone J := by
    intro n n' hnn' μ
    refine lintegral_mono fun ℓ => ENNReal.ofReal_le_ofReal ?_
    have hle : ((n : ℝ) + 1) ^ 2 ≤ ((n' : ℝ) + 1) ^ 2 := by
      have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
      gcongr
    have := Real.rpow_nonneg (norm_nonneg ℓ) (s - d)
    gcongr
  have hJint : ∫⁻ μ, ⨆ n, J n μ ∂Θ ≤ K * ENNReal.ofReal B0 := by
    rw [lintegral_iSup hJm hJmono]
    exact iSup_le fun n => hE' _ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hJfin : ∀ᵐ μ ∂Θ, (⨆ n, J n μ) < ⊤ :=
    ae_lt_top (Measurable.iSup hJm) (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hJint)
  -- (G) conclusion for such `μ`
  filter_upwards [hJfin] with μ hμ
  have hcm : Measurable fun ℓ : OneParticle d => ‖charFun (μ : Measure (OneParticle d)) ℓ‖ ^ 2 :=
    (measurable_charFun.norm).pow_const 2
  set g : ℕ → OneParticle d → ℝ≥0∞ := fun n ℓ => ENNReal.ofReal (min (‖ℓ‖ ^ 2) (((n : ℝ) + 1) ^ 2) *
    ‖ℓ‖ ^ (s - d) * ‖charFun (μ : Measure (OneParticle d)) ℓ‖ ^ 2) with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun ℓ : OneParticle d =>
      min (‖ℓ‖ ^ 2) (((n : ℝ) + 1) ^ 2) * ‖ℓ‖ ^ (s - d)).mul hcm)
  have hgmono : Monotone g := by
    intro n n' hnn' ℓ
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : ((n : ℝ) + 1) ^ 2 ≤ ((n' : ℝ) + 1) ^ 2 := by
      have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
      gcongr
    have := Real.rpow_nonneg (norm_nonneg ℓ) (s - d)
    gcongr
  have hsup : ∫⁻ ℓ, ⨆ n, g n ℓ = ⨆ n, J n μ := by
    rw [lintegral_iSup hgm hgmono]; rfl
  have hpt : ∀ ℓ : OneParticle d, 1 ≤ ‖ℓ‖ →
      ENNReal.ofReal (‖ℓ‖ ^ (2 - ((d : ℝ) - s)) * ‖charFun (μ : Measure (OneParticle d)) ℓ‖ ^ 2) ≤
        ⨆ n, g n ℓ := by
    intro ℓ hℓ
    obtain ⟨n, hn⟩ := exists_nat_ge ‖ℓ‖
    refine le_iSup_of_le n (le_of_eq ?_)
    simp only [hg]
    congr 1
    have hl0 : 0 < ‖ℓ‖ := by linarith
    have hmin : min (‖ℓ‖ ^ 2) (((n : ℝ) + 1) ^ 2) = ‖ℓ‖ ^ 2 :=
      min_eq_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
    rw [hmin, show ‖ℓ‖ ^ (2 - ((d : ℝ) - s)) = ‖ℓ‖ ^ 2 * ‖ℓ‖ ^ (s - d) by
      rw [← Real.rpow_natCast, ← Real.rpow_add hl0]; congr 1; push_cast; ring]
  refine ⟨?_, ?_⟩
  · -- absolute continuity
    refine absolutelyContinuous_of_charFun (μ : Measure (OneParticle d)) ?_
    have hle : ∀ ℓ, ENNReal.ofReal (‖charFun (μ : Measure (OneParticle d)) ℓ‖ ^ 2) ≤
        (Metric.ball (0 : OneParticle d) 1).indicator 1 ℓ + ⨆ n, g n ℓ := by
      intro ℓ
      by_cases hℓ : ‖ℓ‖ < 1
      · have hb : ℓ ∈ Metric.ball (0 : OneParticle d) 1 := by simpa using hℓ
        rw [Set.indicator_of_mem hb, Pi.one_apply]
        refine le_add_right ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have := norm_charFun_le_one (μ := (μ : Measure (OneParticle d))) ℓ
        nlinarith [norm_nonneg (charFun (μ : Measure (OneParticle d)) ℓ)]
      · push Not at hℓ
        refine le_add_left ((ENNReal.ofReal_le_ofReal ?_).trans (hpt ℓ hℓ))
        have h1 : 1 ≤ ‖ℓ‖ ^ (2 - ((d : ℝ) - s)) := Real.one_le_rpow hℓ (by linarith)
        nlinarith [sq_nonneg ‖charFun (μ : Measure (OneParticle d)) ℓ‖]
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_add_left (measurable_one.indicator measurableSet_ball), lintegral_indicator_one
      measurableSet_ball, hsup]
    exact ENNReal.add_lt_top.2 ⟨measure_ball_lt_top, hμ⟩
  · -- high-frequency energy
    unfold highFreqEnergy
    calc ∫⁻ ℓ in {ℓ : OneParticle d | 1 ≤ ‖ℓ‖},
          ENNReal.ofReal (‖ℓ‖ ^ (2 - ((d : ℝ) - s)) * ‖charFun (μ : Measure (OneParticle d)) ℓ‖ ^ 2)
        ≤ ∫⁻ ℓ in {ℓ : OneParticle d | 1 ≤ ‖ℓ‖}, ⨆ n, g n ℓ :=
          setLIntegral_mono' (measurableSet_le measurable_const measurable_norm) fun ℓ hℓ =>
            hpt ℓ hℓ
      _ ≤ ∫⁻ ℓ, ⨆ n, g n ℓ := setLIntegral_le_lintegral _ _
      _ < ⊤ := by rw [hsup]; exact hμ

end RieszPoincare.EuclidFourier
