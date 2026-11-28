import RieszPoincare.Providers.LD2.Steps
import RieszPoincare.Providers.BPFixed.Basic
import RieszPoincare.Providers.EuclidIBP.Density

set_option autoImplicit false

/-!
# LD-2: shared helpers (E-62)

* `capM`: restriction of a profile to the mass unit ball (`0` outside), a measurable map on
  `Measure (OneParticle d)`; `aemeasurable_fourierW`: `μ ↦ ∫ w|μ̂|²` is `Θ`-a.e. measurable for
  sub-probability `Θ`;
* `integrable_ld2Weight`, `fourierW_eq_ofReal`;
* `ae_distinct_bpNu`: under `ν_k` the labels sit at distinct positions a.s.
  (`ν_k ≪` the Haar measure of configuration space, coincidence sets are proper subspaces);
* `pairEnergy_le_fourier`: `Γ(t/2) ∬ |x−y|^{-t} dμdμ ≤ ∫ c_{d,t}|ℓ|^{t−d}|μ̂|²`.

**Copy-adaptation.** `lintegral_phys_sub_ge` and `pairEnergy_le_fourier` are copy-adapted from
`lintegral_phys_sub_le` and `fourier_energy_le` of the same-root audited
`RieszPoincare/Providers/EuclidFourier/Energy.lean`
(sha256 e0c0930a995146796f3b4a4b9b3bf1ee10067b7dfff1b072f2297849cb37878f).  Substitutions:
* the inequality direction is reversed (both steps were equalities off the diagonal);
* diagonal case of `lintegral_phys_sub_le`: `le_top` on the physical side ↦ the `τ`-integral
  `∫₀^∞ τ^{t/2−1} dτ = ∞` (`integrableOn_Ioi_rpow_iff`);
* `step1` (`ℓ = 0` case by `simp`) ↦ an equality for `ℓ ≠ 0` used through `ae_ne_point`
  (new hypothesis `1 ≤ d`); `G`, `hGm`, `step3` verbatim; the final `calc` is run backwards.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal RealInnerProductSpace

namespace RieszPoincare.Providers.LD2

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.BPLimit
open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier

variable {d : ℕ}

/-! ### Restriction to the mass unit ball -/

/-- `μ` if `μ(ℝ^d) ≤ 1`, else `0`. -/
noncomputable def capM (μ : Measure (OneParticle d)) : Measure (OneParticle d) :=
  if μ Set.univ ≤ 1 then μ else 0

lemma capM_of_le {μ : Measure (OneParticle d)} (h : μ Set.univ ≤ 1) : capM μ = μ := if_pos h

lemma capM_univ_le (μ : Measure (OneParticle d)) : capM μ Set.univ ≤ 1 := by
  unfold capM
  split_ifs with h
  · exact h
  · simp

instance isFiniteMeasure_capM (μ : Measure (OneParticle d)) : IsFiniteMeasure (capM μ) :=
  ⟨lt_of_le_of_lt (capM_univ_le μ) ENNReal.one_lt_top⟩

lemma measurable_capM : Measurable (capM (d := d)) := by
  unfold capM
  exact Measurable.ite
    (measurableSet_le (Measure.measurable_coe MeasurableSet.univ) measurable_const)
    measurable_id measurable_const

/-- `μ ↦ ∫ f d(capM μ)` is measurable for bounded measurable `f`. -/
lemma measurable_integral_capM {f : OneParticle d → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) :
    Measurable fun μ : Measure (OneParticle d) => ∫ x, f x ∂(capM μ) := by
  have hint : ∀ μ : Measure (OneParticle d), Integrable f (capM μ) := fun μ =>
    (integrable_const M).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have e : (fun μ : Measure (OneParticle d) => ∫ x, f x ∂(capM μ)) = fun μ =>
      (∫⁻ x, ENNReal.ofReal (f x) ∂(capM μ)).toReal -
        (∫⁻ x, ENNReal.ofReal (-f x) ∂(capM μ)).toReal := by
    funext μ; exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint μ)
  rw [e]
  exact (((Measure.measurable_lintegral hf.ennreal_ofReal).comp measurable_capM).ennreal_toReal).sub
    (((Measure.measurable_lintegral hf.neg.ennreal_ofReal).comp measurable_capM).ennreal_toReal)

/-- `(μ, ℓ) ↦ |(capM μ)^(ℓ)|²` is jointly measurable. -/
lemma measurable_charFunSq_capM :
    Measurable fun q : Measure (OneParticle d) × OneParticle d =>
      ‖charFun (capM q.1) q.2‖ ^ 2 := by
  have hc : Measurable (Function.uncurry fun (ℓ : OneParticle d) (μ : Measure (OneParticle d)) =>
      cosT (capM μ) ℓ) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun μ => continuous_cosT _)
      (fun ℓ => ?_)
    exact measurable_integral_capM (f := fun x => Real.cos ⟪x, ℓ⟫) (by fun_prop)
      (fun x => Real.abs_cos_le_one _)
  have hs : Measurable (Function.uncurry fun (ℓ : OneParticle d) (μ : Measure (OneParticle d)) =>
      sinT (capM μ) ℓ) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun μ => continuous_sinT _)
      (fun ℓ => ?_)
    exact measurable_integral_capM (f := fun x => Real.sin ⟪x, ℓ⟫) (by fun_prop)
      (fun x => Real.abs_sin_le_one _)
  have e : (fun q : Measure (OneParticle d) × OneParticle d => ‖charFun (capM q.1) q.2‖ ^ 2) =
      fun q => (Function.uncurry fun (ℓ : OneParticle d) (μ : Measure (OneParticle d)) =>
        cosT (capM μ) ℓ) q.swap ^ 2 +
      (Function.uncurry fun (ℓ : OneParticle d) (μ : Measure (OneParticle d)) =>
        sinT (capM μ) ℓ) q.swap ^ 2 := by
    funext q; rw [norm_charFun_sq]; rfl
  rw [e]
  exact ((hc.comp measurable_swap).pow_const 2).add ((hs.comp measurable_swap).pow_const 2)

lemma measurable_fourierW_capM {w : OneParticle d → ℝ} (hw : Measurable w) :
    Measurable fun μ : Measure (OneParticle d) => fourierW w (capM μ) := by
  unfold fourierW
  exact Measurable.lintegral_prod_right' (f := fun q : Measure (OneParticle d) × OneParticle d =>
    ENNReal.ofReal (w q.2 * ‖charFun (capM q.1) q.2‖ ^ 2))
    (ENNReal.measurable_ofReal.comp ((hw.comp measurable_snd).mul measurable_charFunSq_capM))

/-- `μ ↦ ∫ w |μ̂|²` is a.e. measurable for a law carried by the mass unit ball. -/
lemma aemeasurable_fourierW {w : OneParticle d → ℝ} (hw : Measurable w)
    {Θ : Measure (Measure (OneParticle d))} (hΘ : ∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) :
    AEMeasurable (fourierW w) Θ :=
  ⟨fun μ => fourierW w (capM μ), measurable_fourierW_capM hw,
    hΘ.mono fun μ hμ => by simp only [capM_of_le hμ]⟩

/-! ### The damped weight -/

lemma measurable_ld2Weight (s R ε : ℝ) : Measurable (ld2Weight (d := d) s R ε) := by
  unfold ld2Weight; fun_prop

lemma ld2Weight_nonneg (s R ε : ℝ) (ζ : OneParticle d) : 0 ≤ ld2Weight s R ε ζ := by
  unfold ld2Weight
  have := Real.rpow_nonneg (norm_nonneg ζ) (s - d)
  have : 0 ≤ min (‖ζ‖ ^ 2) (R ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  positivity

lemma ld2Weight_le {s R ε : ℝ} (hsd : s < d) (hR : 1 ≤ R) (hε : 0 ≤ ε) (ζ : OneParticle d) :
    ld2Weight s R ε ζ ≤ (Metric.ball (0 : OneParticle d) 1).indicator
      (fun ξ => ‖ξ‖ ^ (s - d)) ζ + R ^ 2 * Real.exp (-ε * ‖ζ‖ ^ 2) := by
  unfold ld2Weight
  have hr := Real.rpow_nonneg (norm_nonneg ζ) (s - d)
  have hexp : Real.exp (-ε * ‖ζ‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : 0 ≤ ε * ‖ζ‖ ^ 2 := by positivity
    linarith
  have hexp0 := Real.exp_pos (-ε * ‖ζ‖ ^ 2)
  by_cases hζ : ‖ζ‖ < 1
  · have hb : ζ ∈ Metric.ball (0 : OneParticle d) 1 := by simpa using hζ
    rw [Set.indicator_of_mem hb]
    have h1 : min (‖ζ‖ ^ 2) (R ^ 2) ≤ 1 :=
      (min_le_left _ _).trans (by nlinarith [norm_nonneg ζ])
    have h2 : 0 ≤ min (‖ζ‖ ^ 2) (R ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
    calc min (‖ζ‖ ^ 2) (R ^ 2) * ‖ζ‖ ^ (s - d) * Real.exp (-ε * ‖ζ‖ ^ 2)
        ≤ 1 * ‖ζ‖ ^ (s - d) * 1 := by gcongr
      _ ≤ _ := by have : 0 ≤ R ^ 2 * Real.exp (-ε * ‖ζ‖ ^ 2) := by positivity
                  linarith
  · push Not at hζ
    have hb : ζ ∉ Metric.ball (0 : OneParticle d) 1 := by simpa using hζ
    rw [Set.indicator_of_notMem hb, zero_add]
    have h1 : ‖ζ‖ ^ (s - d) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hζ (by linarith)
    calc min (‖ζ‖ ^ 2) (R ^ 2) * ‖ζ‖ ^ (s - d) * Real.exp (-ε * ‖ζ‖ ^ 2)
        ≤ R ^ 2 * 1 * Real.exp (-ε * ‖ζ‖ ^ 2) := by gcongr; exact min_le_right _ _
      _ = _ := by ring

lemma integrableOn_ball_rpow {s : ℝ} (hs : 0 < s) (hd : 1 ≤ d) :
    Integrable ((Metric.ball (0 : OneParticle d) 1).indicator (fun ξ => ‖ξ‖ ^ (s - d))) := by
  refine (integrable_indicator_iff measurableSet_ball).2 ⟨?_, ?_⟩
  · exact (by fun_prop : Measurable fun ξ : OneParticle d => ‖ξ‖ ^ (s - d)).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ξ =>
      Real.rpow_nonneg (norm_nonneg ξ) _)]
    exact lintegral_ball_rpow_lt_top hs hd 1

lemma integrable_ld2Weight {s R ε : ℝ} (hs : 0 < s) (hsd : s < d) (hd : 1 ≤ d) (hR : 1 ≤ R)
    (hε : 0 < ε) : Integrable (ld2Weight (d := d) s R ε) := by
  refine ((integrableOn_ball_rpow hs hd).add ((integrable_gauss' hε).const_mul (R ^ 2))).mono'
    (measurable_ld2Weight s R ε).aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ld2Weight_nonneg s R ε ζ)]
  exact ld2Weight_le hsd hR hε.le ζ

/-- `∫ w |μ̂|²` as a real integral for a finite measure. -/
lemma integrable_weight_charFunSq {w : OneParticle d → ℝ} (hw : Integrable w)
    (hw0 : ∀ ζ, 0 ≤ w ζ) (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] :
    Integrable fun ζ => w ζ * ‖charFun μ ζ‖ ^ 2 := by
  have hcm : Measurable fun ℓ : OneParticle d => ‖charFun μ ℓ‖ ^ 2 :=
    (measurable_charFun.norm).pow_const 2
  refine (hw.mul_const (μ.real univ ^ 2)).mono' (hw.1.mul hcm.aestronglyMeasurable)
    (Eventually.of_forall fun ζ => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw0 ζ), Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_charFun_sq_le μ ζ) (hw0 ζ)

lemma fourierW_eq_ofReal {w : OneParticle d → ℝ} (hw : Integrable w) (hw0 : ∀ ζ, 0 ≤ w ζ)
    (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] :
    fourierW w μ = ENNReal.ofReal (∫ ζ, w ζ * ‖charFun μ ζ‖ ^ 2) := by
  unfold fourierW
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_weight_charFunSq hw hw0 μ)
    (Eventually.of_forall fun ζ => mul_nonneg (hw0 ζ) (sq_nonneg _))]

/-! ### Distinct positions under `ν_k` -/

lemma configHaar_coincide (hd : 1 ≤ d) {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    EuclidIBP.configHaar d N {X | ParticlePosition X i = ParticlePosition X j} = 0 := by
  set S : Submodule ℝ (ParticleConfig d N) :=
    LinearMap.ker (((EuclidIBP.posCLM d N i - EuclidIBP.posCLM d N j :
      ParticleConfig d N →L[ℝ] OneParticle d)) : ParticleConfig d N →ₗ[ℝ] OneParticle d)
    with hSdef
  have hS : (S : Set (ParticleConfig d N)) =
      {X | ParticlePosition X i = ParticlePosition X j} := by
    ext X; simp [S, sub_eq_zero]
  have hpos : ∀ (Y : Fin N → OneParticle d) (m : Fin N),
      ParticlePosition (EuclidIBP.configEquiv d N Y) m = Y m := by
    intro Y m
    rw [← EuclidIBP.configEquiv_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hne : S ≠ ⊤ := by
    intro htop
    set v : OneParticle d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) with hv
    have hv0 : v ≠ 0 := by
      intro h
      have := congrArg (fun z : OneParticle d => z (⟨0, hd⟩ : Fin d)) h
      simp [v] at this
    have hmem : EuclidIBP.configEquiv d N (Pi.single i v) ∈ S := by rw [htop]; trivial
    rw [← SetLike.mem_coe, hS] at hmem
    simp only [Set.mem_ofPred_eq, hpos, Pi.single_eq_same, Pi.single_eq_of_ne' hij] at hmem
    exact hv0 hmem
  rw [← hS]
  exact Measure.addHaar_submodule _ S hne

lemma bpNu_ac {s bds B L C₁ κ α : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ}
    {bs : ℕ → OneParticle d → ℝ} {g : ∀ k, ParticleConfig d (N k) → ℝ}
    (hseq : BPTestSeq d s bds B L C₁ κ α N βs bs g) (k : ℕ) :
    bpNu d s bds N βs bs g k ≪ EuclidIBP.configHaar d (N k) := by
  obtain ⟨-, -, -, hbc, -⟩ := hseq
  have hbcont : Continuous (bs k) := (hbc k).1.continuous
  set Z := ReferencePartition (fun x : OneParticle d => -bs k x) (fun _ => 1) with hZ
  have hZ0 : 0 ≤ Z⁻¹ := inv_nonneg.2 (integral_nonneg fun x => by positivity)
  set q : OneParticle d → ℝ := fun x => Z⁻¹ * (1 * Real.exp (-(-bs k x))) with hq
  have hqc : Continuous q := by fun_prop
  have hq0 : ∀ x, 0 ≤ q x := fun x => by simp only [q]; positivity
  have h1 : bpNu d s bds N βs bs g k ≪ bpLaw d (N k) s bds (βs k) (bs k) :=
    withDensity_absolutelyContinuous _ _
  have h2 : bpLaw d (N k) s bds (βs k) (bs k) ≪
      ConfigurationReference d (N k) (bpRef (bs k)) :=
    withDensity_absolutelyContinuous _ _
  have h3 : ConfigurationReference d (N k) (bpRef (bs k)) ≪ EuclidIBP.configHaar d (N k) := by
    show ConfigurationReference d (N k)
      (volume.withDensity fun x => ENNReal.ofReal (q x)) ≪ _
    rw [EuclidIBP.configurationReference_withDensity q hqc hq0]
    exact withDensity_absolutelyContinuous _ _
  exact h1.trans (h2.trans h3)

/-- Under `ν_k` the labels sit at pairwise distinct positions almost surely. -/
lemma ae_distinct_bpNu {s bds B L C₁ κ α : ℝ} (hd : 1 ≤ d) {N : ℕ → ℕ} {βs : ℕ → ℝ}
    {bs : ℕ → OneParticle d → ℝ} {g : ∀ k, ParticleConfig d (N k) → ℝ}
    (hseq : BPTestSeq d s bds B L C₁ κ α N βs bs g) (k : ℕ) :
    ∀ᵐ X ∂(bpNu d s bds N βs bs g k),
      ∀ i j, i ≠ j → ParticlePosition X i ≠ ParticlePosition X j := by
  have hac := bpNu_ac hseq k
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro j
  refine hac.ae_le (show ∀ᵐ X ∂(EuclidIBP.configHaar d (N k)),
    i ≠ j → ParticlePosition X i ≠ ParticlePosition X j from ?_)
  rw [ae_iff]
  by_cases hij : i = j
  · have : {X : ParticleConfig d (N k) |
        ¬(i ≠ j → ParticlePosition X i ≠ ParticlePosition X j)} = ∅ := by
      ext X; simp [hij]
    rw [this, measure_empty]
  · refine measure_mono_null (fun X hX => ?_) (configHaar_coincide hd hij)
    show ParticlePosition X i = ParticlePosition X j
    by_contra hne
    exact hX (fun _ => hne)

/-! ### The Riesz `t`-energy is bounded by its Fourier form -/

/-- `Γ(t/2)|x−y|^{-t} ≤ ∫₀^∞ τ^{t/2−1} e^{−τ|x−y|²} dτ` in `ℝ≥0∞` (equality; `∞ = ∞` on the
diagonal). -/
lemma lintegral_phys_sub_ge {t : ℝ} (ht : 0 < t) (x y : OneParticle d) :
    ENNReal.ofReal (Real.Gamma (t / 2)) * edist x y ^ (-t) ≤
      ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (t / 2 - 1) * Real.exp (-τ * ‖x - y‖ ^ 2)) := by
  by_cases hxy : x = y
  · subst hxy
    have hnot : ¬ IntegrableOn (fun τ : ℝ => τ ^ (t / 2 - 1)) (Ioi 1) := by
      rw [integrableOn_Ioi_rpow_iff (by norm_num)]; linarith
    have htop : ∫⁻ τ in Ioi (1 : ℝ), ENNReal.ofReal (τ ^ (t / 2 - 1)) = ⊤ := by
      by_contra h
      apply hnot
      refine ⟨(by fun_prop : Measurable fun τ : ℝ => τ ^ (t / 2 - 1)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi
        fun τ hτ => Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one hτ)) _)]
      exact lt_top_iff_ne_top.2 h
    have hR : ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (t / 2 - 1) *
        Real.exp (-τ * ‖x - x‖ ^ 2)) = ⊤ := by
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Real.exp_zero, mul_one]
      refine eq_top_iff.2 (htop ▸ lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
    rw [hR]; exact le_top
  · have hz : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hcongr : ∀ τ ∈ Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (t / 2 - 1) *
        Real.exp (-τ * ‖x - y‖ ^ 2)) =
        ENNReal.ofReal (τ ^ (t / 2 - 1) * Real.exp (-(‖x - y‖ ^ 2 * τ))) := by
      intro τ _; congr 2; ring_nf
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_gammaIoi (by linarith) (by positivity)]
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_pos hz, ← ENNReal.ofReal_mul
      (Real.Gamma_pos_of_pos (by linarith)).le]
    apply le_of_eq; congr 1
    rw [← Real.rpow_two, ← Real.rpow_mul hz.le]; congr 2; ring

/-- **Riesz energy, Fourier upper bound**: `Γ(t/2) ∬ |x−y|^{-t} dμdμ ≤ ∫ c_{d,t}|ℓ|^{t−d}|μ̂|²`. -/
theorem pairEnergy_le_fourier (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] {t : ℝ}
    (ht : 0 < t) (htd : t < d) (hd : 1 ≤ d) :
    ENNReal.ofReal (Real.Gamma (t / 2)) * ∫⁻ p, edist p.1 p.2 ^ (-t) ∂(μ.prod μ) ≤
      ∫⁻ ℓ, ENNReal.ofReal (cRiesz d t * ‖ℓ‖ ^ (t - d) * ‖charFun μ ℓ‖ ^ 2) := by
  have hcf : Measurable fun ℓ : OneParticle d => ‖charFun μ ℓ‖ ^ 2 :=
    (measurable_charFun.norm).pow_const 2
  set G : OneParticle d → ℝ → ℝ≥0∞ := fun ℓ τ => ENNReal.ofReal (τ ^ (t / 2 - 1)) *
    ENNReal.ofReal ((4 * π * τ) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2) *
      ‖charFun μ ℓ‖ ^ 2) with hG
  have hGm : Measurable (Function.uncurry G) := by
    have h1 : Measurable fun q : OneParticle d × ℝ => ENNReal.ofReal (q.2 ^ (t / 2 - 1)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have h2 : Measurable fun q : OneParticle d × ℝ => (4 * π * q.2) ^ (-((d : ℝ) / 2)) *
        Real.exp (-(1 / (4 * q.2)) * ‖q.1‖ ^ 2) := by fun_prop
    exact h1.mul (ENNReal.measurable_ofReal.comp (h2.mul (hcf.comp measurable_fst)))
  -- step 1 (equality off `ℓ = 0`)
  have step1 : ∀ ℓ : OneParticle d, ℓ ≠ 0 →
      ∫⁻ τ in Ioi (0 : ℝ), G ℓ τ =
        ENNReal.ofReal (cRiesz d t * ‖ℓ‖ ^ (t - d) * ‖charFun μ ℓ‖ ^ 2) := by
    intro ℓ hℓ
    have hcongr : ∀ τ ∈ Ioi (0 : ℝ), G ℓ τ = ENNReal.ofReal (τ ^ (t / 2 - 1) *
        ((4 * π * τ) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2))) *
        ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2) := by
      intro τ hτ
      have hτ0 : (0 : ℝ) < τ := hτ
      simp only [hG]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_mul_const _ (by fun_prop),
      lintegral_fourier_sub htd hℓ, ← ENNReal.ofReal_mul
        (mul_nonneg (cRiesz_pos htd).le (Real.rpow_nonneg (norm_nonneg _) _))]
  -- step 3
  have step3 : ∀ τ ∈ Ioi (0 : ℝ), ∫⁻ ℓ, G ℓ τ =
      ∫⁻ p, ENNReal.ofReal (τ ^ (t / 2 - 1) * Real.exp (-τ * ‖p.1 - p.2‖ ^ 2)) ∂(μ.prod μ) := by
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := hτ
    simp only [hG]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint : Integrable (fun ℓ : OneParticle d => (4 * π * τ) ^ (-((d : ℝ) / 2)) *
        Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2) * ‖charFun μ ℓ‖ ^ 2) := by
      refine (((integrable_gauss' (d := d) (by positivity : (0 : ℝ) < 1 / (4 * τ))).const_mul
        ((4 * π * τ) ^ (-((d : ℝ) / 2)))).mul_const (μ.real univ ^ 2)).mono'
        ((by fun_prop : Measurable fun ℓ : OneParticle d => (4 * π * τ) ^ (-((d : ℝ) / 2)) *
          Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2)).mul hcf).aestronglyMeasurable
        (Eventually.of_forall fun ℓ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_charFun_sq_le μ ℓ) (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ℓ => by
      simp only [Pi.zero_apply]; positivity), ← gauss_energy μ hτ0]
    have hint2 : Integrable (fun p : OneParticle d × OneParticle d =>
        Real.exp (-τ * ‖p.1 - p.2‖ ^ 2)) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have : 0 ≤ τ * ‖p.1 - p.2‖ ^ 2 := by positivity
        linarith)
    rw [ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun p => by
      simp only [Pi.zero_apply]; positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hτ0.le _)]
  calc ENNReal.ofReal (Real.Gamma (t / 2)) * ∫⁻ p, edist p.1 p.2 ^ (-t) ∂(μ.prod μ)
      = ∫⁻ p, (ENNReal.ofReal (Real.Gamma (t / 2)) * edist p.1 p.2 ^ (-t)) ∂(μ.prod μ) :=
        (lintegral_const_mul _ (by fun_prop)).symm
    _ ≤ ∫⁻ p, (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (t / 2 - 1) *
          Real.exp (-τ * ‖p.1 - p.2‖ ^ 2))) ∂(μ.prod μ) :=
        lintegral_mono fun p => lintegral_phys_sub_ge ht p.1 p.2
    _ = ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ p, ENNReal.ofReal (τ ^ (t / 2 - 1) *
          Real.exp (-τ * ‖p.1 - p.2‖ ^ 2)) ∂(μ.prod μ) := by
        refine (lintegral_lintegral_swap ?_).symm
        exact (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable
          fun q : ℝ × (OneParticle d × OneParticle d) =>
            q.1 ^ (t / 2 - 1) * Real.exp (-q.1 * ‖q.2.1 - q.2.2‖ ^ 2))).aemeasurable
    _ = ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ ℓ, G ℓ τ :=
        (setLIntegral_congr_fun measurableSet_Ioi step3).symm
    _ = ∫⁻ ℓ, ∫⁻ τ in Ioi (0 : ℝ), G ℓ τ :=
        (lintegral_lintegral_swap hGm.aemeasurable).symm
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_ne_point hd 0] with ℓ hℓ
        exact step1 ℓ hℓ

end RieszPoincare.Providers.LD2
