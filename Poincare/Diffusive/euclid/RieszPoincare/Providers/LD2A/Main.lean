import RieszPoincare.Providers.LD2A.Kernel

set_option autoImplicit false

/-!
# LD-2a, E1–E4: the smoothed empirical measure `μ̃ * γ_ε`

`smoothedEnergy : SmoothedEnergyStep`.  For `μ̃ = N^{-1}∑ⱼ δ_{yⱼ}` put
`ν = N^{-1}∑ⱼ (γ_ε)(· − yⱼ) = μ̃ * γ_ε` (`smoothMeas`).  Then `ν̂ = μ̃̂ γ̂_ε`, so
`|ν̂|² = e^{-ε|ζ|²}|μ̃̂|²`; `ν` has finite `s`-energy (`gaussPairUnif`); `Jfun_le` with `euMult`
gives `∫ w_{R,ε}|μ̃̂|² ≤ A ∬ negT d ν⊗ν`, and `∬ negT d ν⊗ν = N^{-2}∑_{i,j} smoothK(yᵢ − yⱼ)`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RieszPoincare.Providers.LD2A

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.LD2
open RieszPoincare.EuclidFourier RieszPoincare.EuclidMacroCore RieszPoincare.EuclidLimReg

variable {d : ℕ}

/-- `ν = c ∑ⱼ (γ_ε)(· − yⱼ)`. -/
noncomputable def smoothMeas {N : ℕ} (c : ℝ≥0∞) (ε : ℝ) (y : Fin N → OneParticle d) :
    Measure (OneParticle d) :=
  c • ∑ j, (gaussMeas (d := d) ε).map (· + y j)

/-- `charFun (c • ∑ μⱼ) = c ∑ charFun μⱼ` for finite `μⱼ`. -/
lemma charFun_smul_sum {N : ℕ} (c : ℝ≥0∞) (μ : Fin N → Measure (OneParticle d))
    (hμ : ∀ j, IsFiniteMeasure (μ j)) (ζ : OneParticle d) :
    charFun (c • ∑ j, μ j) ζ = c.toReal • ∑ j, charFun (μ j) ζ := by
  rw [charFun_apply, integral_smul_measure, integral_finsetSum_measure]
  · simp_rw [charFun_apply]
  · intro j _
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]

lemma isFiniteMeasure_map_add {ε : ℝ} (hε : 0 < ε) (y : OneParticle d) :
    IsFiniteMeasure ((gaussMeas (d := d) ε).map (· + y)) := by
  have := isProbabilityMeasure_gaussMeas (d := d) hε
  infer_instance

lemma smoothMeas_univ {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (y : Fin N → OneParticle d) :
    smoothMeas (N := N) ((N : ℝ≥0∞)⁻¹) ε y Set.univ = 1 := by
  have := isProbabilityMeasure_gaussMeas (d := d) hε
  rw [smoothMeas, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  have h1 : ∀ j, (gaussMeas (d := d) ε).map (· + y j) Set.univ = 1 := fun j => by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)

lemma charFun_smoothMeas {N : ℕ} (c : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) (y : Fin N → OneParticle d)
    (ζ : OneParticle d) :
    charFun (smoothMeas c ε y) ζ =
      charFun (c • ∑ j, Measure.dirac (y j)) ζ * charFun (gaussMeas (d := d) ε) ζ := by
  rw [smoothMeas, charFun_smul_sum c _ (fun j => isFiniteMeasure_map_add hε (y j)),
    charFun_smul_sum c _ (fun j => inferInstance)]
  simp_rw [charFun_map_add_const, charFun_dirac]
  rw [Complex.real_smul, Complex.real_smul, mul_assoc, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_; ring

lemma smoothMeas_prod {N : ℕ} (c : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) (y : Fin N → OneParticle d) :
    (smoothMeas c ε y).prod (smoothMeas c ε y) = Measure.sum fun q : Fin N × Fin N =>
      (c * c) • ((gaussMeas (d := d) ε).prod (gaussMeas ε)).map
        (Prod.map (· + y q.1) (· + y q.2)) := by
  have := isProbabilityMeasure_gaussMeas (d := d) hε
  have e : smoothMeas c ε y = Measure.sum fun j => c • (gaussMeas (d := d) ε).map (· + y j) := by
    rw [smoothMeas, Measure.sum_fintype, Finset.smul_sum]
  rw [e, Measure.prod_sum]
  congr 1; funext q
  rw [Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), smul_smul]

lemma lintegral_smoothMeas_prod {N : ℕ} (c : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε)
    (y : Fin N → OneParticle d) {f : OneParticle d × OneParticle d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂((smoothMeas c ε y).prod (smoothMeas c ε y)) =
      ∑ q : Fin N × Fin N, (c * c) * ∫⁻ p, f (p.1 + y q.1, p.2 + y q.2)
        ∂((gaussMeas (d := d) ε).prod (gaussMeas ε)) := by
  rw [smoothMeas_prod c hε, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [lintegral_smul_measure, lintegral_map hf (by fun_prop), smul_eq_mul]
  rfl

/-- **E2 for `ν`**: finite `s`-energy. -/
lemma energy_smoothMeas_lt_top {N : ℕ} {c : ℝ≥0∞} (hc : c ≠ ⊤) {ε s : ℝ} (hε : 0 < ε)
    (hd : 1 ≤ d) (hs : 0 < s) (hsd : s < d) (y : Fin N → OneParticle d) :
    ∫⁻ p, edist p.1 p.2 ^ (-s) ∂((smoothMeas c ε y).prod (smoothMeas c ε y)) < ⊤ := by
  obtain ⟨M, hM⟩ := gaussPairUnif d s hd hs hsd ε hε
  rw [lintegral_smoothMeas_prod c hε y (by fun_prop)]
  refine ENNReal.sum_lt_top.2 fun q _ => ENNReal.mul_lt_top (ENNReal.mul_lt_top hc.lt_top
    hc.lt_top) (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := M)))
  refine le_trans (le_of_eq ?_) (hM (y q.1 - y q.2))
  congr 1; funext p
  rw [edist_eq_enorm_sub]
  simp only
  rw [show p.1 + y q.1 - (p.2 + y q.2) = y q.1 - y q.2 + p.1 - p.2 by abel]

/-- **E4.** -/
lemma integral_negT_smoothMeas {N : ℕ} {c : ℝ≥0∞} (hc : c ≠ ⊤) {ε s R : ℝ} (hε : 0 < ε)
    (hd : 1 ≤ d) (hs : 0 < s) (hsd : s < d) (hR : 0 < R) (y : Fin N → OneParticle d) :
    ∫ p, negT s R (p.1 - p.2) ∂((smoothMeas c ε y).prod (smoothMeas c ε y)) =
      ∑ q : Fin N × Fin N, (c * c).toReal * smoothK s R ε (y q.1 - y q.2) := by
  have hcc : c * c ≠ ⊤ := ENNReal.mul_ne_top hc hc
  have hm : Measurable fun p : OneParticle d × OneParticle d => negT s R (p.1 - p.2) :=
    (measurable_negT' s R).comp (by fun_prop)
  have hcomp : ∀ q : Fin N × Fin N, (fun p : OneParticle d × OneParticle d =>
      negT s R (p.1 - p.2)) ∘ Prod.map (· + y q.1) (· + y q.2) =
      fun p => negT s R (y q.1 - y q.2 + p.1 - p.2) := by
    intro q; funext p; simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
    congr 1; abel
  rw [smoothMeas_prod c hε, Measure.sum_fintype, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_smul_measure, integral_map (by fun_prop) hm.aestronglyMeasurable, smul_eq_mul]
    unfold smoothK
    congr 1
    exact congrArg (fun F => ∫ p, F p ∂((gaussMeas (d := d) ε).prod (gaussMeas ε))) (hcomp q)
  · intro q _
    refine Integrable.smul_measure ?_ hcc
    rw [integrable_map_measure hm.aestronglyMeasurable (by fun_prop), hcomp q]
    exact integrable_negT_pair hd hs hsd hR hε _

/-- **E1–E4.** -/
theorem smoothedEnergy : SmoothedEnergyStep := by
  intro d s hd hds hsd
  have hd1 : 1 ≤ d := by omega
  have hs : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨c, hc, hmult⟩ := euMult d s hd hds hsd
  have hcR := cRiesz_pos (d := d) hsd
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < s / 2)
  have hA0 : 0 ≤ Real.Gamma (s / 2) / (cRiesz d s * c) := by positivity
  refine ⟨Real.Gamma (s / 2) / (cRiesz d s * c), hA0, fun R hR ε hε N hN X => ?_⟩
  have hR0 : 0 < R := by linarith
  set y : Fin N → OneParticle d :=
    fun j => ParticlePosition X j - ParticlePosition X ⟨0, hN⟩ with hy
  set cN : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹ with hcNdef
  have hcN : cN ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hN.ne')
  set ν := smoothMeas cN ε y with hνdef
  have hνP : IsProbabilityMeasure ν := ⟨smoothMeas_univ hN hε y⟩
  have htag : tagMeasure X = cN • ∑ j, Measure.dirac (y j) := by
    rw [tagMeasure, dif_pos hN]
  have hcf : ∀ ζ, ‖charFun ν ζ‖ ^ 2 =
      Real.exp (-ε * ‖ζ‖ ^ 2) * ‖charFun (tagMeasure X) ζ‖ ^ 2 := by
    intro ζ
    rw [hνdef, charFun_smoothMeas cN hε y ζ, ← htag, norm_mul, mul_pow,
      norm_charFun_gaussMeas_sq hε, mul_comm]
  have hE := energy_smoothMeas_lt_top hcN hε hd1 hs hsd y
  have hJ := Jfun_le ν hs hsd hd1 hR0 hc (hmult R hR0) hE
  set I := ∫ p, negT s R (p.1 - p.2) ∂(ν.prod ν) with hI
  have hI0 : 0 ≤ I := by
    obtain ⟨-, -, hid⟩ := annular_identity ν hs hsd hd1 hR0 hE
    have hnn : 0 ≤ ∫ ℓ, -annularMultiplier d s R ℓ * ‖charFun ν ℓ‖ ^ 2 := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_ne_point hd1 0] with ℓ hℓ
      refine mul_nonneg (le_trans ?_ (hmult R hR0 ℓ hℓ)) (sq_nonneg _)
      have := Real.rpow_nonneg (norm_nonneg ℓ) (-((d : ℝ) - s))
      have : 0 ≤ min (‖ℓ‖ ^ 2) (R ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
      positivity
    have h := mul_nonneg hcR.le hnn
    rw [← hid] at h
    exact nonneg_of_mul_nonneg_right (by linarith) hG
  have hLHS : ∫ ζ, ld2Weight s R ε ζ * ‖charFun (tagMeasure X) ζ‖ ^ 2 =
      (Jfun s R ν).toReal := by
    have hpt : ∀ ζ : OneParticle d, ld2Weight s R ε ζ * ‖charFun (tagMeasure X) ζ‖ ^ 2 =
        min (‖ζ‖ ^ 2) (R ^ 2) * ‖ζ‖ ^ (s - d) * ‖charFun ν ζ‖ ^ 2 := by
      intro ζ; rw [hcf, ld2Weight]; ring
    simp_rw [hpt]
    rw [Jfun, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ζ =>
      mul_nonneg (mul_nonneg (le_min (sq_nonneg _) (sq_nonneg _))
        (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _))
      (((by fun_prop : Measurable fun ζ : OneParticle d =>
        min (‖ζ‖ ^ 2) (R ^ 2) * ‖ζ‖ ^ (s - d)).mul
        ((measurable_charFun (μ := ν)).norm.pow_const 2)).aestronglyMeasurable)]
  have hle : (Jfun s R ν).toReal ≤ Real.Gamma (s / 2) / (cRiesz d s * c) * I := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) hJ
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA0, ENNReal.toReal_ofReal hI0] at this
  have hIeq : I = ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      smoothK s R ε (ParticlePosition X i - ParticlePosition X j) := by
    rw [hI, hνdef, integral_negT_smoothMeas hcN hε hd1 hs hsd hR0 y, Fintype.sum_prod_type,
      Finset.mul_sum]
    have hcc : (cN * cN).toReal = ((N : ℝ) ^ 2)⁻¹ := by
      rw [ENNReal.toReal_mul, hcNdef, ENNReal.toReal_inv, ENNReal.toReal_natCast]; ring
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcc, hy, sub_sub_sub_cancel_right]
  rw [hLHS, ← hIeq]
  exact hle

/-- **LD-2a** (`RieszPoincare.Providers.LD2.LD2EmpiricalStep`, L3815–L3831). -/
theorem ld2Empirical : LD2EmpiricalStep :=
  ld2Empirical_of_steps smoothedEnergy kernelCompare

end RieszPoincare.Providers.LD2A
