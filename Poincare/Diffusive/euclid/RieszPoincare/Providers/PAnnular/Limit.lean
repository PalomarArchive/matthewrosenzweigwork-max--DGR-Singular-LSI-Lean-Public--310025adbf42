import RieszPoincare.Providers.PAnnular.Steps

set_option autoImplicit false

/-!
# `PAnnularLimitStep`: the diagonal cutoff and Fourier argument with two explicit bounds

Source L3528–L3530 ("the diagonal cutoff and Fourier argument in Section macroeu consequently
apply with these two explicit bounds"), running `pr:macroeu#fourier-regularity` (L2658–L2707).

**Copy-adaptation.** `pairEnergy_lintegral_of_bound` and `limitRegularity_of_bounds` are
copy-adapted from `limit_pairEnergy_lintegral` and `limitHighFreq_of_shearFinite` of the
same-root audited `RieszPoincare/Providers/EuclidFourier/HighFreq.lean` (sha256
71ef19ef7aa89f482ded2971f07b028c645fd80eeadff91cbd0ca2e3ea179ba5); the conclusion adds the
pair-energy conjunct of `EuclidLimReg.limitRegularity_of_highFreq` (Residual.lean).
Substitutions:
* `MacroSetting …` ↦ the explicit generic data (`KernelRange`, `StrictMono N`, `β_k → β > 0`,
  continuous wells `Vs k`, continuous `f k`, `E f_k² = 1`); no `WellSeq`, no `ℰ → 0`;
* every `euMoment` call (HighFreq L57, L259) ↦ the hypothesis
  `∫⁻ f_k² ∑_{i≠j}|z|^{-t₀} ≤ N_k² B1` (`hA'`/`dps_aux` blocks deleted; in the pair-energy
  lemma `expect_pairF_le` is applied with `A = β_k B1`, so `Cb = B1`);
* the `hF … ShearFiniteStmt`/`negb_aux` block ↦ the hypothesis
  `E[f_k² ∑ negT_R] ≤ N_k² B0` (all `R ≥ 1`), so `B0`, `B1` are given, not defined;
* `t₀ = (s+d)/2` ↦ the given `s < t₀ < d`;
* the final `refine` additionally records `pairEnergy t₀ μ ≤ S μ < ⊤` (as in Residual.lean).
The parts `(C)`–`(G)` of the main proof are verbatim apart from these renamings.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal BoundedContinuousFunction ContDiff

namespace RieszPoincare.Providers.PAnnular

open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier
open RieszPoincare.EuclidLimReg RieszPoincare.Providers.PFixedScale

/-- Mean pair energy of the limit law from the explicit moment bound. -/
lemma pairEnergy_lintegral_of_bound {d : ℕ} {s b : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ} {β : ℝ}
    {Vs : ℕ → OneParticle d → ℝ} {f : ∀ k, ParticleConfig d (N k) → ℝ}
    (hs : 0 < s) (hb : 0 < b) (hN : StrictMono N) (hβlim : Tendsto βs atTop (𝓝 β)) (hβ : 0 < β)
    (hVs : ∀ k, Continuous (Vs k)) (hfs : ∀ k, Continuous (f k))
    (hf1 : ∀ k, ∫ X, f k X ^ 2 ∂(macroLaw d (N k) s b (βs k) (Vs k)) = 1)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {Θ : Measure (ProbabilityMeasure (OneParticle d))}
    [IsProbabilityMeasure Θ]
    (hlaw : LawLimit (fun k => testLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k)) (f (σ k))) Θ)
    {t₀ B1 : ℝ} (ht0 : 0 ≤ t₀) (hB1 : 0 ≤ B1)
    (hdps : ∀ᶠ k in atTop, ∫⁻ X, ENNReal.ofReal (f k X ^ 2 * distinctPairSum t₀ X)
        ∂(macroLaw d (N k) s b (βs k) (Vs k)) ≤ ENNReal.ofReal ((N k : ℝ) ^ 2 * B1)) :
    ∫⁻ μ, (⨆ m : ℕ, ENNReal.ofReal (pairF t₀ (1 / ((m : ℝ) + 1)) μ)) ∂Θ ≤
      ENNReal.ofReal B1 := by
  set Cb := B1 with hCbdef
  have hNσ : StrictMono (N ∘ σ) := hN.comp hσ
  have hev : ∀ᶠ k in atTop, 2 ≤ N (σ k) ∧ β / 2 < βs (σ k) ∧
      ∫⁻ X, ENNReal.ofReal (f (σ k) X ^ 2 * distinctPairSum t₀ X)
        ∂(macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) ≤
          ENNReal.ofReal ((N (σ k) : ℝ) ^ 2 * Cb) := by
    have e1 : ∀ᶠ k in atTop, 2 ≤ N (σ k) :=
      eventually_atTop.2 ⟨2, fun k hk => le_trans hk (hNσ.id_le k)⟩
    have e2 : ∀ᶠ k in atTop, β / 2 < βs (σ k) :=
      (hβlim.comp hσ.tendsto_atTop).eventually (lt_mem_nhds (by linarith))
    have e3 := hσ.tendsto_atTop.eventually hdps
    filter_upwards [e1, e2, e3] with k h1 h2 h3 using ⟨h1, h2, h3⟩
  have hbound : ∀ ε (hε : 0 < ε), ∀ᶠ k in atTop,
      ∫ X, pairFb t₀ ε ht0 hε (empiricalProb X) ∂(testLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))
        (f (σ k))) ≤ Cb + ε ^ (-t₀) / (N (σ k) : ℝ) := by
    intro ε hε
    filter_upwards [hev] with k ⟨hk2, hkβ, hkd⟩
    have hβk : 0 < βs (σ k) := by linarith
    have hn0 : (N (σ k) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < N (σ k) := by exact_mod_cast (show 0 < N (σ k) by omega)
      exact this.ne'
    have hA : ENNReal.ofReal (βs (σ k) / (N (σ k) : ℝ) ^ 2) *
        ∫⁻ X, ENNReal.ofReal (f (σ k) X ^ 2 * distinctPairSum t₀ X)
          ∂(macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) ≤
        ENNReal.ofReal (βs (σ k) * Cb) := by
      calc _ ≤ ENNReal.ofReal (βs (σ k) / (N (σ k) : ℝ) ^ 2) *
            ENNReal.ofReal ((N (σ k) : ℝ) ^ 2 * Cb) := by gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_mul (div_nonneg hβk.le (sq_nonneg _))]
          congr 1; field_simp
    have hmain := expect_pairF_le (by omega) hs hb hβk ht0 hε (mul_nonneg hβk.le hB1) (hVs (σ k))
      (hfs (σ k)) (hf1 (σ k)) hA
    rw [mul_div_cancel_left₀ _ hβk.ne'] at hmain
    exact hmain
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
  rw [lintegral_iSup hGmeas hGmono]; exact iSup_le hGint

/-- **Generic limit regularity from the two explicit bounds** (L2658–L2707 with
L3528–L3530). -/
theorem limitRegularity_of_bounds {d : ℕ} {s b : ℝ} (hK : KernelRange d s b) {N : ℕ → ℕ}
    {βs : ℕ → ℝ} {β : ℝ} {Vs : ℕ → OneParticle d → ℝ} {f : ∀ k, ParticleConfig d (N k) → ℝ}
    (hN : StrictMono N) (hβlim : Tendsto βs atTop (𝓝 β)) (hβ : 0 < β)
    (hVs : ∀ k, Continuous (Vs k)) (hfs : ∀ k, Continuous (f k))
    (hf1 : ∀ k, ∫ X, f k X ^ 2 ∂(macroLaw d (N k) s b (βs k) (Vs k)) = 1)
    {t₀ B0 B1 : ℝ} (hst : s < t₀) (htd : t₀ < d) (hB00 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hneg : ∀ᶠ k in atTop, ∀ R : ℝ, 1 ≤ R →
      Integrable (fun X => f k X ^ 2 * pairNegT s R X) (macroLaw d (N k) s b (βs k) (Vs k)) ∧
      ∫ X, f k X ^ 2 * pairNegT s R X ∂(macroLaw d (N k) s b (βs k) (Vs k)) ≤
        (N k : ℝ) ^ 2 * B0)
    (hdps : ∀ᶠ k in atTop, ∫⁻ X, ENNReal.ofReal (f k X ^ 2 * distinctPairSum t₀ X)
        ∂(macroLaw d (N k) s b (βs k) (Vs k)) ≤ ENNReal.ofReal ((N k : ℝ) ^ 2 * B1))
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {Θ : Measure (ProbabilityMeasure (OneParticle d))}
    [IsProbabilityMeasure Θ]
    (hlaw : LawLimit (fun k => testLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k)) (f (σ k))) Θ) :
    ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, (μ : Measure (OneParticle d)) ≪ volume ∧
      (∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ (μ : Measure (OneParticle d)) < ⊤) ∧
      highFreqEnergy d s (μ : Measure (OneParticle d)) < ⊤ := by
  obtain ⟨hd, hs1, hsd, hb⟩ := hK
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have ht0 : 0 < t₀ := by linarith
  obtain ⟨ce, hce, hmult⟩ := euMult d s hd hs1 hsd
  have hCb := pairEnergy_lintegral_of_bound hs hb hN hβlim hβ hVs hfs hf1 hσ hlaw ht0.le hB1 hdps
  set Cb : ℝ := B1 with hCbdef
  have hCb0 : 0 ≤ Cb := hB1
  set S : ProbabilityMeasure (OneParticle d) → ℝ≥0∞ :=
    fun μ => ⨆ m : ℕ, ENNReal.ofReal (pairF t₀ (1 / ((m : ℝ) + 1)) μ) with hS
  have hSm : Measurable S := Measurable.iSup fun m =>
    ENNReal.measurable_ofReal.comp (continuous_pairF ht0.le (one_div_succ_pos m)).measurable
  have hSfin : ∀ᵐ μ ∂Θ, S μ < ⊤ := ae_lt_top hSm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hCb)
  set K : ℝ≥0∞ := ENNReal.ofReal (Real.Gamma (s / 2) / (cRiesz d s * ce)) with hKdef
  have hNσ : StrictMono (N ∘ σ) := hN.comp hσ
  have hev : ∀ᶠ k in atTop, 2 ≤ N (σ k) ∧ (∀ R : ℝ, 1 ≤ R →
      Integrable (fun X => f (σ k) X ^ 2 * pairNegT s R X)
        (macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) ∧
      ∫ X, f (σ k) X ^ 2 * pairNegT s R X ∂(macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) ≤
        (N (σ k) : ℝ) ^ 2 * B0) ∧
      ∫⁻ X, ENNReal.ofReal (f (σ k) X ^ 2 * distinctPairSum t₀ X)
        ∂(macroLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k))) ≤
          ENNReal.ofReal ((N (σ k) : ℝ) ^ 2 * B1) := by
    have e1 : ∀ᶠ k in atTop, 2 ≤ N (σ k) :=
      eventually_atTop.2 ⟨2, fun k hk => le_trans hk (hNσ.id_le k)⟩
    filter_upwards [e1, hσ.tendsto_atTop.eventually hneg, hσ.tendsto_atTop.eventually hdps]
      with k h1 h2 h3 using ⟨h1, h2, h3⟩
  -- (B) the limit of the cut-off functional
  have hcut : ∀ R : ℝ, 1 ≤ R → ∀ δ (hδ : 0 < δ), ∫ μ, cutF s R δ μ ∂Θ ≤
      B0 + cK d s * (2 * R) ^ 2 * (2 * δ) ^ (t₀ - s) * B1 := by
    intro R hR δ hδ
    have hR0 : 0 < R := by linarith
    have h1 := hlaw (cutFB (d := d) hs hd1 hR0 hδ)
    refine le_of_tendsto h1 ?_
    filter_upwards [hev] with k ⟨hk2, hkneg, hkdps⟩
    obtain ⟨hI, hI'⟩ := hkneg R hR
    exact expect_cutF_le (by omega) hs hd1 hR0 hδ hst.le (hfs _) hB1 (hf1 (σ k)) hI hI' hkdps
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
  filter_upwards [hJfin, hSfin] with μ hμ hSμ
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
  refine ⟨?_, ⟨t₀, hst, htd, lt_of_le_of_lt (pairEnergy_le_iSup ht0 μ) hSμ⟩, ?_⟩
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

/-- **`PAnnularLimitStep`**, by `limitRegularity_of_bounds` at the perturbed wells. -/
theorem pAnnularLimit : PAnnularLimitStep := by
  intro d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f hset hβ t₀ hst htd B₀ B₁ hneg hdps
    σ hσ Θ hΘ hlaw
  obtain ⟨hP, hN, -, hβlim, hW, hfs, -, hf1, -⟩ := hset
  obtain ⟨⟨hd, hs1, hsd, hb, -⟩, -⟩ := hP
  have hVs : ∀ k, Continuous (pertWell (V₀s k) (ws k)) := fun k =>
    ((hW.1 k).1.1.continuous).sub ((hW.2.1 k).1.1.continuous)
  have hneg' : ∀ᶠ k in atTop, ∀ R : ℝ, 1 ≤ R →
      Integrable (fun X => f k X ^ 2 * pairNegT s R X)
        (macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k))) ∧
      ∫ X, f k X ^ 2 * pairNegT s R X ∂(macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k)))
        ≤ (N k : ℝ) ^ 2 * max B₀ 0 := by
    filter_upwards [hneg] with k hk R hR
    exact ⟨(hk R hR).1, (hk R hR).2.trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))⟩
  have hdps' : ∀ᶠ k in atTop, ∫⁻ X, ENNReal.ofReal (f k X ^ 2 * distinctPairSum t₀ X)
      ∂(macroLaw d (N k) s b (βs k) (pertWell (V₀s k) (ws k))) ≤
      ENNReal.ofReal ((N k : ℝ) ^ 2 * max B₁ 0) := by
    filter_upwards [hdps] with k hk
    exact hk.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)))
  exact limitRegularity_of_bounds ⟨hd, hs1, hsd, hb⟩ hN hβlim hβ hVs
    (fun k => (hfs k).continuous) hf1 hst htd (le_max_right _ _) (le_max_right _ _) hneg' hdps'
    hσ hlaw

end RieszPoincare.Providers.PAnnular
