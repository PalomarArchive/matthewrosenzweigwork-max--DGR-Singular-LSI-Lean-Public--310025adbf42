import RieszPoincare.Providers.EuclidFourier.NegT
import RieszPoincare.Providers.EuclidFourier.AbsCont
import RieszPoincare.Providers.EuclidLimReg.Residual

/-!
# Preparations for the limit passage of `pr:macroeu#fourier-regularity`

* `measurable_charFunSq`: `(μ, ℓ) ↦ |μ̂(ℓ)|²` is jointly measurable on `P(ℝ^d) × ℝ^d`;
* `cutF`: `μ ↦ ∬ cutK(x−y) dμ dμ` as a bounded continuous function on `P(ℝ^d)`, and its value
  on empirical measures;
* `Jfun`, `Jfun_le`: `∫ min(|ℓ|², R²)|ℓ|^{-p}|μ̂|² ≤ Γ(s/2)/(c_{d,s} c) ∬ negT dμ dμ` for `μ` of
  finite `s`-energy (`annular_identity` + `euMult`);
* `sEnergy_lt_top`: finite `t₀`-energy (`s < t₀`) gives finite `s`-energy for probabilities.
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal BoundedContinuousFunction

namespace RieszPoincare.EuclidFourier

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidLimReg RieszPoincare.EuclidMacro

variable {d : ℕ}

/-! ### Joint measurability of `|μ̂|²` -/

/-- `x ↦ cos⟨x, ℓ⟩` as a bounded continuous function. -/
noncomputable def cosB (ℓ : OneParticle d) : OneParticle d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.cos ⟪x, ℓ⟫) (by fun_prop) 1
    (fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

/-- `x ↦ sin⟨x, ℓ⟩` as a bounded continuous function. -/
noncomputable def sinB (ℓ : OneParticle d) : OneParticle d →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.sin ⟪x, ℓ⟫) (by fun_prop) 1
    (fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

lemma continuous_cosT (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] :
    Continuous (cosT μ) := by
  unfold cosT
  refine continuous_of_dominated (bound := fun _ => 1) (fun ℓ => by fun_prop)
    (fun ℓ => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    (integrable_const _) (Eventually.of_forall fun x => by fun_prop)

lemma continuous_sinT (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] :
    Continuous (sinT μ) := by
  unfold sinT
  refine continuous_of_dominated (bound := fun _ => 1) (fun ℓ => by fun_prop)
    (fun ℓ => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    (integrable_const _) (Eventually.of_forall fun x => by fun_prop)

lemma measurable_charFunSq :
    Measurable fun q : ProbabilityMeasure (OneParticle d) × OneParticle d =>
      ‖charFun (q.1 : Measure (OneParticle d)) q.2‖ ^ 2 := by
  have hc : Measurable (Function.uncurry fun (ℓ : OneParticle d)
      (μ : ProbabilityMeasure (OneParticle d)) => cosT (μ : Measure (OneParticle d)) ℓ) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun μ => continuous_cosT _)
      (fun ℓ => ?_)
    exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (cosB ℓ)).measurable
  have hs : Measurable (Function.uncurry fun (ℓ : OneParticle d)
      (μ : ProbabilityMeasure (OneParticle d)) => sinT (μ : Measure (OneParticle d)) ℓ) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun μ => continuous_sinT _)
      (fun ℓ => ?_)
    exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (sinB ℓ)).measurable
  have e : (fun q : ProbabilityMeasure (OneParticle d) × OneParticle d =>
      ‖charFun (q.1 : Measure (OneParticle d)) q.2‖ ^ 2) = fun q =>
      (Function.uncurry fun (ℓ : OneParticle d) (μ : ProbabilityMeasure (OneParticle d)) =>
        cosT (μ : Measure (OneParticle d)) ℓ) q.swap ^ 2 +
      (Function.uncurry fun (ℓ : OneParticle d) (μ : ProbabilityMeasure (OneParticle d)) =>
        sinT (μ : Measure (OneParticle d)) ℓ) q.swap ^ 2 := by
    funext q; rw [norm_charFun_sq]; rfl
  rw [e]
  exact ((hc.comp measurable_swap).pow_const 2).add ((hs.comp measurable_swap).pow_const 2)

/-! ### The cut-off pair functional -/

/-- `(x, y) ↦ cutK(x − y)` as a bounded continuous function. -/
noncomputable def cutKB {s R δ : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hR : 0 < R) (hδ : 0 < δ) :
    (OneParticle d × OneParticle d) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p => cutK s R δ (p.1 - p.2))
    ((continuous_cutK hs hd hR hδ).comp (by fun_prop)) (cK d s * (2 * R) ^ 2 * δ ^ (-s))
    (fun p => by rw [Real.norm_eq_abs]; exact abs_cutK_le hs hd hR hδ _)

/-- `F_δ(μ) = ∬ cutK(x−y) dμ dμ`. -/
noncomputable def cutF (s R δ : ℝ) (μ : ProbabilityMeasure (OneParticle d)) : ℝ :=
  ∫ p, cutK s R δ (p.1 - p.2) ∂((μ : Measure (OneParticle d)).prod μ)

lemma continuous_cutF {s R δ : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hR : 0 < R) (hδ : 0 < δ) :
    Continuous (cutF (d := d) s R δ) := by
  have h1 : Continuous fun μ : ProbabilityMeasure (OneParticle d) => μ.prod μ :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (cutKB (d := d) hs hd hR hδ)).comp h1

lemma abs_cutF_le {s R δ : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hR : 0 < R) (hδ : 0 < δ)
    (μ : ProbabilityMeasure (OneParticle d)) : |cutF s R δ μ| ≤ cK d s * (2 * R) ^ 2 * δ ^ (-s) := by
  unfold cutF
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := cK d s * (2 * R) ^ 2 * δ ^ (-s))
    (Eventually.of_forall fun p => ?_)).trans ?_
  · rw [Real.norm_eq_abs]; exact abs_cutK_le hs hd hR hδ _
  · simp

/-- `F_δ` as a bounded continuous function on `P(ℝ^d)`. -/
noncomputable def cutFB {s R δ : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hR : 0 < R) (hδ : 0 < δ) :
    ProbabilityMeasure (OneParticle d) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (cutF s R δ) (continuous_cutF hs hd hR hδ)
    (cK d s * (2 * R) ^ 2 * δ ^ (-s)) (fun μ => by
      rw [Real.norm_eq_abs]; exact abs_cutF_le hs hd hR hδ μ)

/-- Empirical value of a bounded continuous pair kernel. -/
lemma integral_empirical_prod {N : ℕ} (hN : 0 < N) (κ : (OneParticle d × OneParticle d) →ᵇ ℝ)
    (X : ParticleConfig d N) :
    ∫ p, κ p ∂((empiricalProb X : Measure (OneParticle d)).prod (empiricalProb X)) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, (N : ℝ)⁻¹ *
        ∑ i : Fin N, κ (ParticlePosition X i, ParticlePosition X j) := by
  rw [integral_prod _ (κ.integrable _)]
  have inner : ∀ x, ∫ y, κ (x, y) ∂(empiricalProb X : Measure (OneParticle d)) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, κ (x, ParticlePosition X j) := fun x =>
    integral_empiricalProb hN X (κ.compContinuous ⟨fun y => (x, y), by fun_prop⟩)
  simp_rw [inner]
  rw [integral_const_mul, integral_finsetSum _ (fun j _ =>
    (κ.compContinuous ⟨fun x => (x, ParticlePosition X j), by fun_prop⟩).integrable _)]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact integral_empiricalProb hN X (κ.compContinuous ⟨fun x => (x, ParticlePosition X j),
    by fun_prop⟩)

/-- Pair sum of `negT` over distinct labels. -/
noncomputable def pairNegT {N : ℕ} (s R : ℝ) (X : ParticleConfig d N) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N,
    if i ≠ j then negT s R (ParticlePosition X i - ParticlePosition X j) else 0

/-- `F_δ(μ_N) ≤ N^{-2}(∑_{i≠j} negT + c_δ ∑_{i≠j}|xᵢ−xⱼ|^{-t})`. -/
lemma cutF_empirical_le {N : ℕ} (hN : 0 < N) {s R δ t : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hR : 0 < R)
    (hδ : 0 < δ) (hst : s ≤ t) (X : ParticleConfig d N) :
    cutF s R δ (empiricalProb X) ≤ ((N : ℝ) ^ 2)⁻¹ * (pairNegT s R X +
      cK d s * (2 * R) ^ 2 * (2 * δ) ^ (t - s) * distinctPairSum t X) := by
  have h := integral_empirical_prod hN (cutKB (d := d) hs hd hR hδ) X
  have hcut : cutF s R δ (empiricalProb X) = ∫ p, cutKB (d := d) hs hd hR hδ p
      ∂((empiricalProb X : Measure (OneParticle d)).prod (empiricalProb X)) := rfl
  rw [hcut, h]
  show (N : ℝ)⁻¹ * ∑ j : Fin N, (N : ℝ)⁻¹ * ∑ i : Fin N,
      cutK s R δ (ParticlePosition X i - ParticlePosition X j) ≤ _
  have e : (N : ℝ)⁻¹ * ∑ j : Fin N, (N : ℝ)⁻¹ * ∑ i : Fin N,
      cutK s R δ (ParticlePosition X i - ParticlePosition X j) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        cutK s R δ (ParticlePosition X i - ParticlePosition X j) := by
    rw [← Finset.mul_sum, ← mul_assoc, pow_two, mul_inv, Finset.sum_comm]
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold pairNegT distinctPairSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i ≠ j
  · rw [if_pos hij, if_pos hij]
    have := abs_negT_sub_cutK_le hs hd hR hδ hst (ParticlePosition X i - ParticlePosition X j)
    rw [abs_le] at this
    linarith [this.1]
  · push Not at hij
    subst hij
    simp [cutK_zero]

/-! ### Energies -/

lemma pairEnergy_eq_prod (t : ℝ) (μ : Measure (OneParticle d)) [SFinite μ] :
    pairEnergy t μ = ∫⁻ p, edist p.1 p.2 ^ (-t) ∂(μ.prod μ) := by
  unfold pairEnergy
  rw [lintegral_prod _ ((continuous_edist.measurable).pow_const _).aemeasurable]

lemma edist_rpow_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (x y : OneParticle d) :
    edist x y ^ (-s) ≤ 1 + edist x y ^ (-t) := by
  by_cases h : edist x y ≤ 1
  · exact le_add_left (ENNReal.rpow_le_rpow_of_exponent_ge h (by linarith))
  · push Not at h
    exact le_add_right (ENNReal.rpow_le_one_of_one_le_of_neg h.le (by linarith))

lemma sEnergy_lt_top (μ : ProbabilityMeasure (OneParticle d)) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (h : pairEnergy t (μ : Measure (OneParticle d)) < ⊤) :
    ∫⁻ p, edist p.1 p.2 ^ (-s) ∂((μ : Measure (OneParticle d)).prod μ) < ⊤ := by
  rw [pairEnergy_eq_prod] at h
  calc ∫⁻ p, edist p.1 p.2 ^ (-s) ∂((μ : Measure (OneParticle d)).prod μ)
      ≤ ∫⁻ p, (1 + edist p.1 p.2 ^ (-t)) ∂((μ : Measure (OneParticle d)).prod μ) :=
        lintegral_mono fun p => edist_rpow_le hs hst p.1 p.2
    _ < ⊤ := by
        rw [lintegral_add_left measurable_const]
        simp only [lintegral_const, measure_univ, mul_one]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, h⟩

/-! ### The Fourier side of a limit measure -/

/-- `J_R(μ) = ∫ min(|ℓ|², R²)|ℓ|^{s−d}|μ̂(ℓ)|² dℓ`. -/
noncomputable def Jfun (s R : ℝ) (μ : Measure (OneParticle d)) : ℝ≥0∞ :=
  ∫⁻ ℓ, ENNReal.ofReal (min (‖ℓ‖ ^ 2) (R ^ 2) * ‖ℓ‖ ^ (s - d) * ‖charFun μ ℓ‖ ^ 2)

lemma measurable_Jfun (s R : ℝ) :
    Measurable fun μ : ProbabilityMeasure (OneParticle d) => Jfun s R (μ : Measure (OneParticle d)) := by
  unfold Jfun
  refine Measurable.lintegral_prod_right' (f := fun q : ProbabilityMeasure (OneParticle d) ×
    OneParticle d => ENNReal.ofReal (min (‖q.2‖ ^ 2) (R ^ 2) * ‖q.2‖ ^ (s - d) *
      ‖charFun (q.1 : Measure (OneParticle d)) q.2‖ ^ 2)) ?_
  exact ENNReal.measurable_ofReal.comp
    (((by fun_prop : Measurable fun q : ProbabilityMeasure (OneParticle d) × OneParticle d =>
      min (‖q.2‖ ^ 2) (R ^ 2) * ‖q.2‖ ^ (s - d))).mul measurable_charFunSq)

/-- **Fourier bound for a measure of finite `s`-energy.** -/
theorem Jfun_le (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] {s R c : ℝ} (hs : 0 < s)
    (hsd : s < d) (hd : 1 ≤ d) (hR : 0 < R) (hc : 0 < c)
    (hmult : ∀ ℓ : OneParticle d, ℓ ≠ 0 →
      c * min (‖ℓ‖ ^ 2) (R ^ 2) * ‖ℓ‖ ^ (-((d : ℝ) - s)) ≤ -annularMultiplier d s R ℓ)
    (hE : ∫⁻ p, edist p.1 p.2 ^ (-s) ∂(μ.prod μ) < ⊤) :
    Jfun s R μ ≤ ENNReal.ofReal (Real.Gamma (s / 2) / (cRiesz d s * c)) *
      ENNReal.ofReal (∫ p, negT s R (p.1 - p.2) ∂(μ.prod μ)) := by
  obtain ⟨-, hint, hid⟩ := annular_identity μ hs hsd hd hR hE
  have hcR := cRiesz_pos (d := d) hsd
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < s / 2)
  have hnonneg : ∀ᵐ ℓ : OneParticle d, 0 ≤ -annularMultiplier d s R ℓ * ‖charFun μ ℓ‖ ^ 2 := by
    filter_upwards [ae_ne_point hd 0] with ℓ hℓ
    refine mul_nonneg ?_ (sq_nonneg _)
    refine le_trans ?_ (hmult ℓ hℓ)
    have := Real.rpow_nonneg (norm_nonneg ℓ) (-((d : ℝ) - s))
    have : 0 ≤ min (‖ℓ‖ ^ 2) (R ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
    positivity
  have hpt : ∀ᵐ ℓ : OneParticle d,
      ENNReal.ofReal (min (‖ℓ‖ ^ 2) (R ^ 2) * ‖ℓ‖ ^ (s - d) * ‖charFun μ ℓ‖ ^ 2) ≤
      ENNReal.ofReal c⁻¹ * ENNReal.ofReal (-annularMultiplier d s R ℓ * ‖charFun μ ℓ‖ ^ 2) := by
    filter_upwards [ae_ne_point hd 0] with ℓ hℓ
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hmult ℓ hℓ
    rw [show -((d : ℝ) - s) = s - d by ring] at h1
    have h2 : min (‖ℓ‖ ^ 2) (R ^ 2) * ‖ℓ‖ ^ (s - d) ≤ c⁻¹ * -annularMultiplier d s R ℓ := by
      rw [le_inv_mul_iff₀ hc]; linarith
    calc min (‖ℓ‖ ^ 2) (R ^ 2) * ‖ℓ‖ ^ (s - d) * ‖charFun μ ℓ‖ ^ 2
        ≤ c⁻¹ * -annularMultiplier d s R ℓ * ‖charFun μ ℓ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = _ := by ring
  calc Jfun s R μ ≤ ∫⁻ ℓ, ENNReal.ofReal c⁻¹ *
        ENNReal.ofReal (-annularMultiplier d s R ℓ * ‖charFun μ ℓ‖ ^ 2) := lintegral_mono_ae hpt
    _ = ENNReal.ofReal c⁻¹ * ENNReal.ofReal (∫ ℓ, -annularMultiplier d s R ℓ *
          ‖charFun μ ℓ‖ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    _ = _ := by
        have e : ∫ ℓ, -annularMultiplier d s R ℓ * ‖charFun μ ℓ‖ ^ 2 =
            Real.Gamma (s / 2) / cRiesz d s * ∫ p, negT s R (p.1 - p.2) ∂(μ.prod μ) := by
          rw [div_mul_eq_mul_div, hid]; field_simp
        rw [e]
        by_cases hneg : ∫ p, negT s R (p.1 - p.2) ∂(μ.prod μ) ≤ 0
        · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg),
            ENNReal.ofReal_of_nonpos hneg]; simp
        · push Not at hneg
          rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp

end RieszPoincare.EuclidFourier
