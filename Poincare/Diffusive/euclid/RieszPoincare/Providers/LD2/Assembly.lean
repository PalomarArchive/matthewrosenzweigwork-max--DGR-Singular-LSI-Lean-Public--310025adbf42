import RieszPoincare.Providers.LD2.Basic
import RieszPoincare.Providers.EuclidFourier.HighFreq

set_option autoImplicit false

/-!
# LD-2 assembly (E-62)

* `thetaJ_bound` : LD-2a + LD-2b + the shear bounds give
  `∫ (sup_n ∫ min(|ζ|²,(n+1)²)|ζ|^{s−d}|μ̂|²) dΘ ≤ K` (L3815–L3866, then `R ↑ ∞`, L3867–L3869);
* `bpThetaEnergy_of_steps : LD2EmpiricalStep → LD2CylLscStep → BPThetaEnergyStep` (shared);
* `bpProfileEnergy_of_steps : LD2EmpiricalStep → LD2CylLscStep → BPProfileEnergyStep`.

**Copy-adaptation.** `ac_highFreq_of_J` is copy-adapted from part `(G)` of
`limitHighFreq_of_shearFinite` in the same-root audited
`RieszPoincare/Providers/EuclidFourier/HighFreq.lean`
(sha256 71ef19ef7aa89f482ded2971f07b028c645fd80eeadff91cbd0ca2e3ea179ba5).  Substitutions:
`(μ : ProbabilityMeasure _)` coerced ↦ a finite measure `μ` with `μ(ℝ^d) ≤ 1`;
`J n μ` ↦ `Jfun s ((n : ℝ) + 1) μ`; `norm_charFun_le_one` ↦ `norm_charFun_le` with the mass
bound (`norm_charFun_le_mass`); the conclusion is returned as a pair.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal RealInnerProductSpace

namespace RieszPoincare.Providers.LD2

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.BPLimit
open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier

variable {d : ℕ}

/-! ### Deterministic pieces -/

lemma ld2Weight_anti {s R ε ε' : ℝ} (h : ε ≤ ε') (ζ : OneParticle d) :
    ld2Weight s R ε' ζ ≤ ld2Weight s R ε ζ := by
  unfold ld2Weight
  have := Real.rpow_nonneg (norm_nonneg ζ) (s - d)
  have : 0 ≤ min (‖ζ‖ ^ 2) (R ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  gcongr

/-- `J_R(μ) = sup_m ∫ w_{R, ε₀/(m+1)} |μ̂|²`. -/
lemma Jfun_eq_iSup (s R : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (μ : Measure (OneParticle d))
    [IsFiniteMeasure μ] :
    Jfun s R μ = ⨆ m : ℕ, fourierW (ld2Weight s R (ε₀ / ((m : ℝ) + 1))) μ := by
  have hcm : Measurable fun ℓ : OneParticle d => ‖charFun μ ℓ‖ ^ 2 :=
    (measurable_charFun.norm).pow_const 2
  have hanti : ∀ m m' : ℕ, m ≤ m' → ε₀ / ((m' : ℝ) + 1) ≤ ε₀ / ((m : ℝ) + 1) := by
    intro m m' h
    have : (m : ℝ) ≤ m' := by exact_mod_cast h
    exact div_le_div_of_nonneg_left hε₀.le (by positivity) (by linarith)
  unfold fourierW
  rw [← lintegral_iSup (f := fun (m : ℕ) (ζ : OneParticle d) =>
    ENNReal.ofReal (ld2Weight s R (ε₀ / ((m : ℝ) + 1)) ζ * ‖charFun μ ζ‖ ^ 2))
    (fun m => ENNReal.measurable_ofReal.comp
    ((measurable_ld2Weight s R _).mul hcm)) (fun m m' h ζ => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (ld2Weight_anti (hanti m m' h) ζ) (sq_nonneg _)))]
  unfold Jfun
  refine lintegral_congr fun ζ => ?_
  refine (iSup_eq_of_tendsto (fun m m' h => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (ld2Weight_anti (hanti m m' h) ζ) (sq_nonneg _))) ?_).symm
  refine ENNReal.tendsto_ofReal ?_
  have h0 : Tendsto (fun m : ℕ => ε₀ / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have h00 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := h00.const_mul ε₀
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    ring
  have h1 : Tendsto (fun m : ℕ => Real.exp (-(ε₀ / ((m : ℝ) + 1)) * ‖ζ‖ ^ 2)) atTop (𝓝 1) := by
    have h' := (h0.neg).mul_const (‖ζ‖ ^ 2)
    rw [neg_zero, zero_mul] at h'
    have := (Real.continuous_exp.tendsto 0).comp h'
    rwa [Real.exp_zero] at this
  have := (h1.const_mul (min (‖ζ‖ ^ 2) (R ^ 2) * ‖ζ‖ ^ (s - d))).mul_const
    (‖charFun μ ζ‖ ^ 2)
  rw [mul_one] at this
  exact this.congr fun m => by simp only [ld2Weight, Function.comp_apply]

lemma norm_charFun_le_mass (μ : Measure (OneParticle d)) [IsFiniteMeasure μ]
    (hμ1 : μ Set.univ ≤ 1) (ℓ : OneParticle d) : ‖charFun μ ℓ‖ ≤ 1 := by
  refine (norm_charFun_le ℓ).trans ?_
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hμ1)

/-- The Fourier form of the `t`-energy is dominated by the low-frequency integral and `J_∞`. -/
lemma pairEnergy_le_J (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hμ1 : μ Set.univ ≤ 1)
    {s t : ℝ} (ht : 0 < t) (htd : t < d) (hts : t ≤ s + 2) (hd : 1 ≤ d) :
    ENNReal.ofReal (Real.Gamma (t / 2)) * pairEnergy t μ ≤
      ENNReal.ofReal (cRiesz d t) * ((∫⁻ ℓ in Metric.ball (0 : OneParticle d) 1,
        ENNReal.ofReal (‖ℓ‖ ^ (t - d))) + ⨆ n : ℕ, Jfun s ((n : ℝ) + 1) μ) := by
  rw [pairEnergy_eq_prod]
  refine (pairEnergy_le_fourier μ ht htd hd).trans ?_
  have hcm : Measurable fun ℓ : OneParticle d => ‖charFun μ ℓ‖ ^ 2 :=
    (measurable_charFun.norm).pow_const 2
  set g : ℕ → OneParticle d → ℝ≥0∞ := fun n ℓ => ENNReal.ofReal (min (‖ℓ‖ ^ 2)
    (((n : ℝ) + 1) ^ 2) * ‖ℓ‖ ^ (s - d) * ‖charFun μ ℓ‖ ^ 2) with hg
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
  have hsup : ∫⁻ ℓ, ⨆ n, g n ℓ = ⨆ n : ℕ, Jfun s ((n : ℝ) + 1) μ := by
    rw [lintegral_iSup hgm hgmono]; rfl
  have hb1 : ∀ ℓ, ‖charFun μ ℓ‖ ^ 2 ≤ 1 := fun ℓ => by
    have := norm_charFun_le_mass μ hμ1 ℓ
    nlinarith [norm_nonneg (charFun μ ℓ)]
  have hcR := (cRiesz_pos (d := d) htd).le
  have hpt : ∀ ℓ, ENNReal.ofReal (cRiesz d t * ‖ℓ‖ ^ (t - d) * ‖charFun μ ℓ‖ ^ 2) ≤
      ENNReal.ofReal (cRiesz d t) * ((Metric.ball (0 : OneParticle d) 1).indicator
        (fun ℓ => ENNReal.ofReal (‖ℓ‖ ^ (t - d))) ℓ + ⨆ n, g n ℓ) := by
    intro ℓ
    rw [mul_assoc, ENNReal.ofReal_mul hcR]
    gcongr
    by_cases hℓ : ‖ℓ‖ < 1
    · have hb : ℓ ∈ Metric.ball (0 : OneParticle d) 1 := by simpa using hℓ
      rw [Set.indicator_of_mem hb]
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      have := Real.rpow_nonneg (norm_nonneg ℓ) (t - d)
      calc ‖ℓ‖ ^ (t - d) * ‖charFun μ ℓ‖ ^ 2 ≤ ‖ℓ‖ ^ (t - d) * 1 := by gcongr; exact hb1 ℓ
        _ = _ := mul_one _
    · push Not at hℓ
      refine le_add_left ?_
      obtain ⟨n, hn⟩ := exists_nat_ge ‖ℓ‖
      refine le_iSup_of_le n (ENNReal.ofReal_le_ofReal ?_)
      have hl0 : 0 < ‖ℓ‖ := by linarith
      have hmin : min (‖ℓ‖ ^ 2) (((n : ℝ) + 1) ^ 2) = ‖ℓ‖ ^ 2 :=
        min_eq_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
      rw [hmin]
      have h1 : ‖ℓ‖ ^ (t - d) ≤ ‖ℓ‖ ^ 2 * ‖ℓ‖ ^ (s - d) := by
        rw [show ‖ℓ‖ ^ 2 * ‖ℓ‖ ^ (s - d) = ‖ℓ‖ ^ ((2 : ℝ) + (s - d)) by
          rw [Real.rpow_add hl0]; norm_cast]
        exact Real.rpow_le_rpow_of_exponent_le hℓ (by linarith)
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  calc ∫⁻ ℓ, ENNReal.ofReal (cRiesz d t * ‖ℓ‖ ^ (t - d) * ‖charFun μ ℓ‖ ^ 2)
      ≤ ∫⁻ ℓ, ENNReal.ofReal (cRiesz d t) * ((Metric.ball (0 : OneParticle d) 1).indicator
        (fun ℓ => ENNReal.ofReal (‖ℓ‖ ^ (t - d))) ℓ + ⨆ n, g n ℓ) := lintegral_mono hpt
    _ = _ := by
      rw [lintegral_const_mul (f := fun ℓ => (Metric.ball (0 : OneParticle d) 1).indicator
          (fun ℓ => ENNReal.ofReal (‖ℓ‖ ^ (t - d))) ℓ + ⨆ n, g n ℓ) _ (((by fun_prop : Measurable fun ℓ : OneParticle d =>
          ENNReal.ofReal (‖ℓ‖ ^ (t - d))).indicator measurableSet_ball).add
          (Measurable.iSup hgm)),
        lintegral_add_left (f := (Metric.ball (0 : OneParticle d) 1).indicator
          (fun ℓ => ENNReal.ofReal (‖ℓ‖ ^ (t - d)))) ((by fun_prop : Measurable fun ℓ : OneParticle d =>
          ENNReal.ofReal (‖ℓ‖ ^ (t - d))).indicator measurableSet_ball),
        lintegral_indicator measurableSet_ball, hsup]

/-- Absolute continuity and finite high-frequency energy from `J_∞(μ) < ∞`
(copy-adapted from `HighFreq.lean` part `(G)`, see the module docstring). -/
lemma ac_highFreq_of_J (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hμ1 : μ Set.univ ≤ 1)
    {s : ℝ} (hs2 : (d : ℝ) - 2 < s) (hμ : (⨆ n : ℕ, Jfun s ((n : ℝ) + 1) μ) < ⊤) :
    μ ≪ volume ∧ highFreqEnergy d s μ < ⊤ := by
  have hcm : Measurable fun ℓ : OneParticle d => ‖charFun μ ℓ‖ ^ 2 :=
    (measurable_charFun.norm).pow_const 2
  set g : ℕ → OneParticle d → ℝ≥0∞ := fun n ℓ => ENNReal.ofReal (min (‖ℓ‖ ^ 2)
    (((n : ℝ) + 1) ^ 2) * ‖ℓ‖ ^ (s - d) * ‖charFun μ ℓ‖ ^ 2) with hg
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
  have hsup : ∫⁻ ℓ, ⨆ n, g n ℓ = ⨆ n : ℕ, Jfun s ((n : ℝ) + 1) μ := by
    rw [lintegral_iSup hgm hgmono]; rfl
  have hpt : ∀ ℓ : OneParticle d, 1 ≤ ‖ℓ‖ →
      ENNReal.ofReal (‖ℓ‖ ^ (2 - ((d : ℝ) - s)) * ‖charFun μ ℓ‖ ^ 2) ≤ ⨆ n, g n ℓ := by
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
  · refine absolutelyContinuous_of_charFun μ ?_
    have hle : ∀ ℓ, ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2) ≤
        (Metric.ball (0 : OneParticle d) 1).indicator 1 ℓ + ⨆ n, g n ℓ := by
      intro ℓ
      by_cases hℓ : ‖ℓ‖ < 1
      · have hb : ℓ ∈ Metric.ball (0 : OneParticle d) 1 := by simpa using hℓ
        rw [Set.indicator_of_mem hb, Pi.one_apply]
        refine le_add_right ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have := norm_charFun_le_mass μ hμ1 ℓ
        nlinarith [norm_nonneg (charFun μ ℓ)]
      · push Not at hℓ
        refine le_add_left ((ENNReal.ofReal_le_ofReal ?_).trans (hpt ℓ hℓ))
        have h1 : 1 ≤ ‖ℓ‖ ^ (2 - ((d : ℝ) - s)) := Real.one_le_rpow hℓ (by linarith)
        nlinarith [sq_nonneg ‖charFun μ ℓ‖]
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_add_left (measurable_one.indicator measurableSet_ball), lintegral_indicator_one
      measurableSet_ball, hsup]
    exact ENNReal.add_lt_top.2 ⟨measure_ball_lt_top, hμ⟩
  · unfold highFreqEnergy
    calc ∫⁻ ℓ in {ℓ : OneParticle d | 1 ≤ ‖ℓ‖},
          ENNReal.ofReal (‖ℓ‖ ^ (2 - ((d : ℝ) - s)) * ‖charFun μ ℓ‖ ^ 2)
        ≤ ∫⁻ ℓ in {ℓ : OneParticle d | 1 ≤ ‖ℓ‖}, ⨆ n, g n ℓ :=
          setLIntegral_mono' (measurableSet_le measurable_const measurable_norm) fun ℓ hℓ =>
            hpt ℓ hℓ
      _ ≤ ∫⁻ ℓ, ⨆ n, g n ℓ := setLIntegral_le_lintegral _ _
      _ < ⊤ := by rw [hsup]; exact hμ

/-! ### The pre-limit expectation -/

/-- Pre-limit bound: `E_ν[∫ w_{R,ε}|μ̃̂|²] ≤ A C/(β_k b) + η C⁺/β_k + η + D/N`. -/
lemma prelimit_bound {s bds B L C₁ κ α : ℝ} (hd : 1 ≤ d) (hs : 0 < s) (hsd : s < d)
    (hb : 0 < bds) {N : ℕ → ℕ} {βs : ℕ → ℝ}
    {bs : ℕ → OneParticle d → ℝ} {g : ∀ k, ParticleConfig d (N k) → ℝ}
    (hseq : BPTestSeq d s bds B L C₁ κ α N βs bs g) {t C : ℝ}
    (hsh : BPSeqShearBound d s bds N βs bs g t C) {A R ε η D : ℝ} (hA0 : 0 ≤ A) (hR : 1 ≤ R)
    (hε : 0 < ε) (hη : 0 < η)
    (hD : ∀ n : ℕ, 0 < n → ∀ X : ParticleConfig d n,
      (∀ i j, i ≠ j → ParticlePosition X i ≠ ParticlePosition X j) →
      ∫ ζ, ld2Weight s R ε ζ * ‖charFun (tagMeasure X) ζ‖ ^ 2 ≤
        A * (pairNegT s R X / (n : ℝ) ^ 2) + η * (distinctPairSum t X / (n : ℝ) ^ 2) + η +
          D / (n : ℝ))
    (hP : BPParams d s bds) (k : ℕ) (hβk : 0 < βs k) :
    ∫⁻ X, fourierW (ld2Weight s R ε) (tagMeasure X) ∂(bpNu d s bds N βs bs g k) ≤
      ENNReal.ofReal (A * C / (βs k * bds) + η * (max C 0 / βs k) + η + D / (N k : ℝ)) := by
  have := bpNu_isProbability hP hseq k
  obtain ⟨hdps, hnegR⟩ := hsh k
  obtain ⟨hint, hneg⟩ := hnegR R hR
  set ν := bpNu d s bds N βs bs g k with hν
  have hn0 : 0 < N k := by have := hseq.2.1 k; omega
  have hnr : (0 : ℝ) < N k := by exact_mod_cast hn0
  have hwI := integrable_ld2Weight (d := d) hs hsd hd hR hε
  have hw0 := ld2Weight_nonneg (d := d) s R ε
  set f : ParticleConfig d (N k) → ℝ := fun X => A / (N k : ℝ) ^ 2 * pairNegT s R X +
    η / (N k : ℝ) ^ 2 * distinctPairSum t X + (η + D / (N k : ℝ)) with hf
  -- the distinct-pair moment
  set Lp := ∫⁻ X, ENNReal.ofReal (distinctPairSum t X) ∂ν with hLp
  have hab : (0 : ℝ) < βs k / (N k : ℝ) ^ 2 := by positivity
  have hLtop : Lp ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (by simpa using hab)] at hdps
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hdps)
  have hLr : βs k / (N k : ℝ) ^ 2 * Lp.toReal ≤ max C 0 := by
    have h1 : ENNReal.ofReal (βs k / (N k : ℝ) ^ 2) * Lp ≤ ENNReal.ofReal (max C 0) :=
      hdps.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have h2 := ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hab.le] at h2
  have hdm : Measurable (distinctPairSum (d := d) (N := N k) t) := measurable_distinctPairSum t
  have hdnn : ∀ X : ParticleConfig d (N k), 0 ≤ distinctPairSum t X := fun X =>
    RieszPoincare.EuclidLimReg.distinctPairSum_nonneg t X
  have hdI : Integrable (distinctPairSum (d := d) (N := N k) t) ν := by
    refine ⟨hdm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hdnn)]
    exact lt_top_iff_ne_top.2 hLtop
  have hdint : ∫ X, distinctPairSum t X ∂ν = Lp.toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hdnn) hdm.aestronglyMeasurable
  have hfI : Integrable f ν :=
    ((hint.const_mul (A / (N k : ℝ) ^ 2)).add (hdI.const_mul (η / (N k : ℝ) ^ 2))).add
      (integrable_const (η + D / (N k : ℝ)))
  have hae : ∀ᵐ X ∂ν, fourierW (ld2Weight s R ε) (tagMeasure X) ≤ ENNReal.ofReal (f X) ∧
      0 ≤ f X := by
    filter_upwards [ae_distinct_bpNu hd hseq k] with X hX
    have := isFiniteMeasure_tagMeasure X
    have h := hD (N k) hn0 X hX
    have hf' : f X = A * (pairNegT s R X / (N k : ℝ) ^ 2) +
        η * (distinctPairSum t X / (N k : ℝ) ^ 2) + η + D / (N k : ℝ) := by simp only [f]; ring
    have h0 : 0 ≤ ∫ ζ, ld2Weight s R ε ζ * ‖charFun (tagMeasure X) ζ‖ ^ 2 :=
      integral_nonneg fun ζ => mul_nonneg (hw0 ζ) (sq_nonneg _)
    rw [fourierW_eq_ofReal hwI hw0]
    exact ⟨ENNReal.ofReal_le_ofReal (hf' ▸ h), hf' ▸ h0.trans h⟩
  have hfint : ∫ X, f X ∂ν = A / (N k : ℝ) ^ 2 * ∫ X, pairNegT s R X ∂ν +
      η / (N k : ℝ) ^ 2 * Lp.toReal + (η + D / (N k : ℝ)) := by
    have I1 := hint.const_mul (A / (N k : ℝ) ^ 2)
    have I2 := hdI.const_mul (η / (N k : ℝ) ^ 2)
    simp only [f]
    rw [integral_add (f := fun X => A / (N k : ℝ) ^ 2 * pairNegT s R X +
        η / (N k : ℝ) ^ 2 * distinctPairSum t X) (g := fun _ => η + D / (N k : ℝ))
        (I1.add I2) (integrable_const _),
      integral_add (f := fun X => A / (N k : ℝ) ^ 2 * pairNegT s R X)
        (g := fun X => η / (N k : ℝ) ^ 2 * distinctPairSum t X) I1 I2,
      integral_const_mul, integral_const_mul, integral_const, hdint]
    simp
  have hP1 : A / (N k : ℝ) ^ 2 * ∫ X, pairNegT s R X ∂ν ≤ A * C / (βs k * bds) := by
    have e : A / (N k : ℝ) ^ 2 * ∫ X, pairNegT s R X ∂ν =
        A / (βs k * bds) * (βs k * bds / (N k : ℝ) ^ 2 * ∫ X, pairNegT s R X ∂ν) := by
      field_simp
    rw [e]
    calc A / (βs k * bds) * (βs k * bds / (N k : ℝ) ^ 2 * ∫ X, pairNegT s R X ∂ν)
        ≤ A / (βs k * bds) * C := mul_le_mul_of_nonneg_left hneg (by positivity)
      _ = A * C / (βs k * bds) := by ring
  have hP2 : η / (N k : ℝ) ^ 2 * Lp.toReal ≤ η * (max C 0 / βs k) := by
    have e : η / (N k : ℝ) ^ 2 * Lp.toReal = η / βs k * (βs k / (N k : ℝ) ^ 2 * Lp.toReal) := by
      field_simp
    rw [e]
    calc η / βs k * (βs k / (N k : ℝ) ^ 2 * Lp.toReal) ≤ η / βs k * max C 0 :=
          mul_le_mul_of_nonneg_left hLr (by positivity)
      _ = η * (max C 0 / βs k) := by ring
  calc ∫⁻ X, fourierW (ld2Weight s R ε) (tagMeasure X) ∂ν
      ≤ ∫⁻ X, ENNReal.ofReal (f X) ∂ν := lintegral_mono_ae (hae.mono fun X h => h.1)
    _ = ENNReal.ofReal (∫ X, f X ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hfI (hae.mono fun X h => h.2)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hfint]; linarith

/-! ### The `Θ`-integrated Fourier energy -/

/-- **Core bound**: `∫ J_∞ dΘ ≤ A C/(β b)`, `J_∞ = sup_n ∫ min(|ζ|²,(n+1)²)|ζ|^{s−d}|μ̂|²`. -/
theorem thetaJ_bound (hA : LD2EmpiricalStep) (hB : LD2CylLscStep) {s bds B L C₁ κ α : ℝ}
    (hP : BPParams d s bds) {N : ℕ → ℕ} {βs : ℕ → ℝ}
    {bs : ℕ → OneParticle d → ℝ} {g : ∀ k, ParticleConfig d (N k) → ℝ}
    (hseq : BPTestSeq d s bds B L C₁ κ α N βs bs g) {t C : ℝ} (hst : s < t) (htd : t < d)
    (hsh : BPSeqShearBound d s bds N βs bs g t C) {τ : ℕ → ℕ} (hτ : StrictMono τ) {β : ℝ}
    (hβlim : Tendsto (fun k => βs (τ k)) atTop (𝓝 β)) (hβ : 0 < β)
    {Θ : Measure (Measure (OneParticle d))} [IsProbabilityMeasure Θ]
    (hmass : ∀ᵐ μ ∂Θ, μ Set.univ ≤ 1)
    (hcyl : CylLawLimit (fun k => bpNu d s bds N βs bs g (τ k)) Θ) :
    ∃ K : ℝ, ∫⁻ μ, (⨆ n : ℕ, Jfun s ((n : ℝ) + 1) μ) ∂Θ ≤ ENNReal.ofReal K := by
  have hP' := hP
  obtain ⟨hd, hs1, hsd, hb⟩ := hP
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  obtain ⟨A, hA0, hAR⟩ := hA d s hd hs1 hsd t hst htd
  have hνp : ∀ k, IsProbabilityMeasure (bpNu d s bds N βs bs g (τ k)) := fun k =>
    bpNu_isProbability hP' hseq (τ k)
  have hNpos : ∀ k, 0 < N (τ k) := fun k => by have := hseq.2.1 (τ k); omega
  set C' := max C 0 with hC'
  set K0 := A * C / (β * bds) with hK0
  have hNt : Tendsto (fun k => (N (τ k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hseq.1.comp hτ).tendsto_atTop
  have hevβ : ∀ᶠ k in atTop, 0 < βs (τ k) := hβlim.eventually (lt_mem_nhds hβ)
  -- fixed `R`, `η`, small `ε`
  have hstep : ∀ R : ℝ, 1 ≤ R → ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∫⁻ μ, fourierW (ld2Weight s R ε) μ ∂Θ ≤ ENNReal.ofReal (K0 + η * (C' / β) + η) := by
    intro R hR η hη
    obtain ⟨ε₀, hε₀, hε⟩ := hAR R hR η hη
    refine ⟨ε₀, hε₀, fun ε hε0 hεle => ?_⟩
    obtain ⟨D, hD⟩ := hε ε hε0 hεle
    have hlim : Tendsto (fun k => ENNReal.ofReal (A * C / (βs (τ k) * bds) +
        η * (C' / βs (τ k)) + η + D / (N (τ k) : ℝ))) atTop
        (𝓝 (ENNReal.ofReal (K0 + η * (C' / β) + η + 0))) := by
      refine ENNReal.tendsto_ofReal ?_
      have h1 : Tendsto (fun k => A * C / (βs (τ k) * bds)) atTop (𝓝 K0) :=
        tendsto_const_nhds.div (hβlim.mul_const bds) (by positivity)
      have h2 : Tendsto (fun k => η * (C' / βs (τ k))) atTop (𝓝 (η * (C' / β))) :=
        (tendsto_const_nhds.div hβlim hβ.ne').const_mul η
      have h3 : Tendsto (fun k => D / (N (τ k) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hNt
      exact ((h1.add h2).add tendsto_const_nhds).add h3
    rw [add_zero] at hlim
    calc ∫⁻ μ, fourierW (ld2Weight s R ε) μ ∂Θ
        ≤ liminf (fun k => ∫⁻ X, fourierW (ld2Weight s R ε) (tagMeasure X)
            ∂(bpNu d s bds N βs bs g (τ k))) atTop :=
          hB d (fun k => N (τ k)) (fun k => bpNu d s bds N βs bs g (τ k)) hνp hNpos Θ
            inferInstance hmass hcyl _ (integrable_ld2Weight hs hsd hd1 hR hε0)
            (ld2Weight_nonneg s R ε)
      _ ≤ liminf (fun k => ENNReal.ofReal (A * C / (βs (τ k) * bds) +
            η * (C' / βs (τ k)) + η + D / (N (τ k) : ℝ))) atTop :=
          liminf_le_liminf (hevβ.mono fun k hk => prelimit_bound hd1 hs hsd hb hseq hsh hA0 hR
            hε0 hη hD hP' (τ k) hk)
      _ = _ := hlim.liminf_eq
  -- `ε ↓ 0`, then `η ↓ 0`
  have hJR : ∀ R : ℝ, 1 ≤ R → ∫⁻ μ, Jfun s R μ ∂Θ ≤ ENNReal.ofReal K0 := by
    intro R hR
    have hη : ∀ η : ℝ, 0 < η → ∫⁻ μ, Jfun s R μ ∂Θ ≤ ENNReal.ofReal (K0 + η * (C' / β) + η) := by
      intro η hη
      obtain ⟨ε₀, hε₀, hε⟩ := hstep R hR η hη
      have hle : ∀ m : ℕ, ε₀ / ((m : ℝ) + 1) ≤ ε₀ := fun m =>
        div_le_self hε₀.le (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
      have hanti : ∀ m m' : ℕ, m ≤ m' → ε₀ / ((m' : ℝ) + 1) ≤ ε₀ / ((m : ℝ) + 1) := by
        intro m m' h
        have : (m : ℝ) ≤ m' := by exact_mod_cast h
        exact div_le_div_of_nonneg_left hε₀.le (by positivity) (by linarith)
      have heq : ∀ᵐ μ ∂Θ, Jfun s R μ =
          ⨆ m : ℕ, fourierW (ld2Weight s R (ε₀ / ((m : ℝ) + 1))) μ := by
        filter_upwards [hmass] with μ hμ1
        have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ1 ENNReal.one_lt_top⟩
        exact Jfun_eq_iSup s R hε₀ μ
      rw [lintegral_congr_ae heq, lintegral_iSup' (fun m => aemeasurable_fourierW (measurable_ld2Weight s R _) hmass)
        (Eventually.of_forall fun μ m m' h => lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (ld2Weight_anti (hanti m m' h) ζ) (sq_nonneg _)))]
      exact iSup_le fun m => hε _ (by positivity) (hle m)
    have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (K0 + 1 / ((m : ℝ) + 1) * (C' / β) +
        1 / ((m : ℝ) + 1))) atTop (𝓝 (ENNReal.ofReal K0)) := by
      refine ENNReal.tendsto_ofReal ?_
      have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have := ((h0.mul_const (C' / β)).const_add K0).add h0
      simpa using this
    exact ge_of_tendsto' hlim fun m => hη _ Nat.one_div_pos_of_nat
  -- `R ↑ ∞`
  refine ⟨K0, ?_⟩
  have hJm : ∀ n : ℕ, AEMeasurable (fun μ => Jfun s ((n : ℝ) + 1) μ) Θ := fun n =>
    aemeasurable_fourierW (w := fun ζ => min (‖ζ‖ ^ 2) (((n : ℝ) + 1) ^ 2) * ‖ζ‖ ^ (s - d))
      (by fun_prop) hmass
  have hmono : ∀ μ : Measure (OneParticle d), Monotone fun n : ℕ => Jfun s ((n : ℝ) + 1) μ := by
    intro μ n n' hnn'
    refine lintegral_mono fun ℓ => ENNReal.ofReal_le_ofReal ?_
    have hle : ((n : ℝ) + 1) ^ 2 ≤ ((n' : ℝ) + 1) ^ 2 := by
      have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
      gcongr
    have := Real.rpow_nonneg (norm_nonneg ℓ) (s - d)
    gcongr
  rw [lintegral_iSup' hJm (Eventually.of_forall hmono)]
  exact iSup_le fun n => hJR _ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)

/-! ### Main results -/

lemma aemeasurable_Jinf {s : ℝ} {Θ : Measure (Measure (OneParticle d))}
    (hmass : ∀ᵐ μ ∂Θ, μ Set.univ ≤ 1) :
    AEMeasurable (fun μ => ⨆ n : ℕ, Jfun s ((n : ℝ) + 1) μ) Θ :=
  AEMeasurable.iSup fun n =>
    aemeasurable_fourierW (w := fun ζ => min (‖ζ‖ ^ 2) (((n : ℝ) + 1) ^ 2) * ‖ζ‖ ^ (s - d))
      (by fun_prop) hmass

/-- **Shared lemma** (LD-2 → LD-4): the `Θ`-integrated `t`-energy is finite. -/
theorem bpThetaEnergy_of_steps (hA : LD2EmpiricalStep) (hB : LD2CylLscStep) :
    BPThetaEnergyStep := by
  intro d s bds hP B L C₁ κ α N βs bs g hseq t C hst htd hsh τ hτ β hβlim hβ Θ hΘ hmass hcyl
  obtain ⟨K, hK⟩ := thetaJ_bound hA hB hP hseq hst htd hsh hτ hβlim hβ hmass hcyl
  obtain ⟨hd, hs1, hsd, hb⟩ := hP
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have ht : 0 < t := by linarith
  have hts : t ≤ s + 2 := by linarith
  set lowC := ∫⁻ ℓ in Metric.ball (0 : OneParticle d) 1, ENNReal.ofReal (‖ℓ‖ ^ (t - d))
  have hlow : lowC < ⊤ := lintegral_ball_rpow_lt_top ht hd1 1
  have hG : ENNReal.ofReal (Real.Gamma (t / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.Gamma_pos_of_pos (by linarith))).ne'
  have hJm := aemeasurable_Jinf (s := s) hmass
  have h1 : ∫⁻ μ, ENNReal.ofReal (Real.Gamma (t / 2)) * pairEnergy t μ ∂Θ ≤
      ∫⁻ μ, ENNReal.ofReal (cRiesz d t) * (lowC + ⨆ n : ℕ, Jfun s ((n : ℝ) + 1) μ) ∂Θ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hmass] with μ hμ1
    have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ1 ENNReal.one_lt_top⟩
    exact pairEnergy_le_J μ hμ1 ht htd hts hd1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul'' (f := fun μ => lowC + ⨆ n : ℕ, Jfun s ((n : ℝ) + 1) μ) _
      (aemeasurable_const.add hJm),
    lintegral_add_left' (f := fun _ => lowC) aemeasurable_const] at h1
  simp only [lintegral_const, measure_univ, mul_one] at h1
  have hfin : ENNReal.ofReal (Real.Gamma (t / 2)) * ∫⁻ μ, pairEnergy t μ ∂Θ < ⊤ :=
    lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨hlow, lt_of_le_of_lt hK ENNReal.ofReal_lt_top⟩))
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon, ENNReal.mul_top hG] at hfin
  exact lt_irrefl _ hfin

/-- **LD-2** `BPProfileEnergyStep` from the two sub-steps. -/
theorem bpProfileEnergy_of_steps (hA : LD2EmpiricalStep) (hB : LD2CylLscStep) :
    BPProfileEnergyStep := by
  intro d s bds hP B L C₁ κ α N βs bs g hseq t C hst htd hsh τ hτ β hβlim hβ Θ hΘ hmass hcyl
  obtain ⟨K, hK⟩ := thetaJ_bound hA hB hP hseq hst htd hsh hτ hβlim hβ hmass hcyl
  obtain ⟨hd, hs1, hsd, hb⟩ := hP
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have ht : 0 < t := by linarith
  have hts : t ≤ s + 2 := by linarith
  have hJm := aemeasurable_Jinf (s := s) hmass
  have hfin : ∀ᵐ μ ∂Θ, (⨆ n : ℕ, Jfun s ((n : ℝ) + 1) μ) < ⊤ :=
    ae_lt_top' hJm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK)
  filter_upwards [hfin, hmass] with μ hμ hμ1
  have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ1 ENNReal.one_lt_top⟩
  obtain ⟨hac, hhf⟩ := ac_highFreq_of_J μ hμ1 hs1 hμ
  refine ⟨hac, ⟨t, hst, htd, ?_⟩, hhf⟩
  have hE := pairEnergy_le_J μ hμ1 ht htd hts hd1 (s := s)
  have hG : ENNReal.ofReal (Real.Gamma (t / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.Gamma_pos_of_pos (by linarith))).ne'
  have hR : ENNReal.ofReal (cRiesz d t) * ((∫⁻ ℓ in Metric.ball (0 : OneParticle d) 1,
      ENNReal.ofReal (‖ℓ‖ ^ (t - d))) + ⨆ n : ℕ, Jfun s ((n : ℝ) + 1) μ) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨lintegral_ball_rpow_lt_top ht hd1 1, hμ⟩)
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon, ENNReal.mul_top hG] at hE
  exact absurd (lt_of_le_of_lt hE hR) (lt_irrefl _)

end RieszPoincare.Providers.LD2
