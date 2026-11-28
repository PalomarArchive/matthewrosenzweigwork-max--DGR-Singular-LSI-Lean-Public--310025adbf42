import RieszPoincare.Providers.LD2A.Gauss

set_option autoImplicit false

/-!
# LD-2a, E5: comparison of the mollified kernel with `negT`

`kernelCompare : KernelCompareStep`.  Split `negT = cutK_δ + r_δ` (`abs_negT_sub_cutK_le`); the
remainder is controlled by the scale-free bound `gaussPairScaleFree` (at `z + U − V` and at `z`),
the cut kernel by its uniform continuity (`C₀`) plus the Gaussian tail `gaussTail`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace RieszPoincare.Providers.LD2A

open RieszPoincare.EuclidFourier RieszPoincare.EuclidMacroCore

variable {d : ℕ}

/-- Measurability of `negT` in every dimension.

Copy-adaptation of `RieszPoincare.EuclidFourier.measurable_negT`,
`RieszPoincare/Providers/EuclidFourier/ShearFinite.lean`
(sha256 `89c4a2364ff0872534dc2db84452dbada27b1d01c333b24957fd951c5bdc2d1f`), L297–L302;
substitutions: `n + 1 ↦ d` (dimension), name `measurable_negT ↦ measurable_negT'`,
`haveI ↦ have`. -/
lemma measurable_negT' (s R : ℝ) : Measurable (negT (d := d) s R) := by
  unfold negT
  refine Measurable.const_mul ?_ _
  have : SFinite (volume.restrict (freqAnnulus (d := d) R)) := inferInstance
  exact ((measurable_shearK_uncurry (d := d) s).stronglyMeasurable.integral_prod_left
    (μ := volume.restrict (freqAnnulus R))).measurable

lemma ofReal_rpow_le_enorm_rpow {a : ℝ} (ha : 0 < a) (w : OneParticle d) :
    ENNReal.ofReal (‖w‖ ^ (-a)) ≤ ‖w‖ₑ ^ (-a) := by
  by_cases hw : w = 0
  · subst hw; rw [enorm_zero, ENNReal.zero_rpow_of_neg (by linarith)]; exact le_top
  · rw [enorm_rpow_eq_ofReal hw]

lemma integrable_rpow_pair {a ε : ℝ} (hd : 1 ≤ d) (ha : 0 < a) (had : a < d) (hε : 0 < ε)
    (z : OneParticle d) :
    Integrable (fun p : OneParticle d × OneParticle d => ‖z + p.1 - p.2‖ ^ (-a))
      ((gaussMeas (d := d) ε).prod (gaussMeas ε)) := by
  obtain ⟨M, hM⟩ := gaussPairUnif d a hd ha had ε hε
  refine ⟨(by fun_prop : Measurable fun p : OneParticle d × OneParticle d =>
    ‖z + p.1 - p.2‖ ^ (-a)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p =>
    Real.rpow_nonneg (norm_nonneg _) _)]
  exact lt_of_le_of_lt (lintegral_mono fun p => ofReal_rpow_le_enorm_rpow ha _)
    ((hM z).trans_lt ENNReal.ofReal_lt_top)

lemma integral_rpow_pair_le {a ε C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) {z : OneParticle d}
    (hz : z ≠ 0)
    (hB : ∫⁻ p, ‖z + p.1 - p.2‖ₑ ^ (-a) ∂((gaussMeas (d := d) ε).prod (gaussMeas ε)) ≤
      ENNReal.ofReal C * ‖z‖ₑ ^ (-a)) :
    ∫ p, ‖z + p.1 - p.2‖ ^ (-a) ∂((gaussMeas (d := d) ε).prod (gaussMeas ε)) ≤
      C * ‖z‖ ^ (-a) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p =>
    Real.rpow_nonneg (norm_nonneg _) _) (by fun_prop : Measurable fun p : OneParticle d ×
      OneParticle d => ‖z + p.1 - p.2‖ ^ (-a)).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ p, ENNReal.ofReal (‖z + p.1 - p.2‖ ^ (-a))
        ∂((gaussMeas (d := d) ε).prod (gaussMeas ε))
      ≤ ∫⁻ p, ‖z + p.1 - p.2‖ₑ ^ (-a) ∂((gaussMeas (d := d) ε).prod (gaussMeas ε)) :=
        lintegral_mono fun p => ofReal_rpow_le_enorm_rpow ha _
    _ ≤ _ := hB
    _ = _ := by rw [enorm_rpow_eq_ofReal hz, ← ENNReal.ofReal_mul hC]

lemma integrable_negT_pair {s R ε : ℝ} (hd : 1 ≤ d) (hs : 0 < s) (hsd : s < d) (hR : 0 < R)
    (hε : 0 < ε) (z : OneParticle d) :
    Integrable (fun p : OneParticle d × OneParticle d => negT s R (z + p.1 - p.2))
      ((gaussMeas (d := d) ε).prod (gaussMeas ε)) := by
  refine ((integrable_rpow_pair hd hs hsd hε z).const_mul (cK d s * (2 * R) ^ 2)).mono'
    ((measurable_negT' s R).comp (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact abs_negT_le hs hd hR _

lemma abs_cutK_le_abs_negT (s R δ : ℝ) (z : OneParticle d) :
    |cutK s R δ z| ≤ |negT s R z| := by
  unfold cutK
  rw [abs_mul, abs_of_nonneg (cutφ_nonneg δ z)]
  exact mul_le_of_le_one_right (abs_nonneg _) (cutφ_le_one δ z)

/-- `cutK_δ` is uniformly continuous (continuous and `C₀`). -/
lemma cutK_unif {s R δ : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hR : 0 < R) (hδ : 0 < δ) {θ : ℝ}
    (hθ : 0 < θ) : ∃ ρ > 0, ∀ a b : OneParticle d, dist a b < ρ →
      |cutK s R δ a - cutK s R δ b| < θ := by
  have hT : Tendsto (cutK (d := d) s R δ) (cocompact _) (𝓝 0) := by
    have h1 : Tendsto (fun z : OneParticle d => cK d s * (2 * R) ^ 2 * ‖z‖ ^ (-s))
        (cocompact _) (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop hs).comp (tendsto_norm_cocompact_atTop (E := OneParticle d))).const_mul
        (cK d s * (2 * R) ^ 2)
      simpa using this
    refine squeeze_zero_norm' (Eventually.of_forall fun z => ?_) h1
    rw [Real.norm_eq_abs]
    exact (abs_cutK_le_abs_negT s R δ z).trans (abs_negT_le hs hd hR z)
  have hU := (continuous_cutK hs hd hR hδ).uniformContinuous_of_tendsto_cocompact hT
  rw [Metric.uniformContinuous_iff] at hU
  obtain ⟨ρ, hρ, h⟩ := hU θ hθ
  exact ⟨ρ, hρ, fun a b hab => by simpa [Real.dist_eq] using h hab⟩

/-- Integrated form of a pointwise domination of `negT(z + U − V)`. -/
lemma smoothK_le_of_pt {s R ε t c cδ M Ct τ : ℝ} (hd : 1 ≤ d) (hs : 0 < s) (hsd : s < d)
    (hR : 0 < R) (hε : 0 < ε) (ht : 0 < t) (htd : t < d) (hcδ : 0 ≤ cδ) (hM : 0 ≤ M)
    {z : OneParticle d} {T : Set (OneParticle d)} (hTm : MeasurableSet T)
    (hpt : ∀ p : OneParticle d × OneParticle d, negT s R (z + p.1 - p.2) ≤
      c + (cδ * ‖z + p.1 - p.2‖ ^ (-t) +
        2 * M * ((T ×ˢ Set.univ).indicator (1 : OneParticle d × OneParticle d → ℝ) p +
          (Set.univ ×ˢ T).indicator 1 p)))
    (hIt : ∫ p, ‖z + p.1 - p.2‖ ^ (-t) ∂((gaussMeas (d := d) ε).prod (gaussMeas ε)) ≤
      Ct * ‖z‖ ^ (-t))
    (hgT : (gaussMeas (d := d) ε).real T ≤ τ) :
    smoothK s R ε z ≤ c + cδ * (Ct * ‖z‖ ^ (-t)) + 2 * M * (τ + τ) := by
  have := isProbabilityMeasure_gaussMeas (d := d) hε
  have hIi := integrable_rpow_pair hd ht htd hε z
  have hI1 : Integrable ((T ×ˢ Set.univ).indicator (1 : OneParticle d × OneParticle d → ℝ))
      ((gaussMeas (d := d) ε).prod (gaussMeas ε)) :=
    (integrable_const (1 : ℝ)).indicator (hTm.prod MeasurableSet.univ)
  have hI2 : Integrable ((Set.univ ×ˢ T).indicator (1 : OneParticle d × OneParticle d → ℝ))
      ((gaussMeas (d := d) ε).prod (gaussMeas ε)) :=
    (integrable_const (1 : ℝ)).indicator (MeasurableSet.univ.prod hTm)
  have hmono := integral_mono (integrable_negT_pair hd hs hsd hR hε z)
    ((integrable_const c).add ((hIi.const_mul cδ).add ((hI1.add hI2).const_mul (2 * M)))) hpt
  have hRHS : ∫ p, (c + (cδ * ‖z + p.1 - p.2‖ ^ (-t) +
        2 * M * ((T ×ˢ Set.univ).indicator (1 : OneParticle d × OneParticle d → ℝ) p +
          (Set.univ ×ˢ T).indicator 1 p))) ∂((gaussMeas (d := d) ε).prod (gaussMeas ε)) =
      c + (cδ * ∫ p, ‖z + p.1 - p.2‖ ^ (-t) ∂((gaussMeas (d := d) ε).prod (gaussMeas ε)) +
        2 * M * ((gaussMeas (d := d) ε).real T + (gaussMeas (d := d) ε).real T)) := by
    rw [integral_add (integrable_const _) ?_, integral_add ?_ ?_, integral_const_mul,
      integral_const_mul, integral_add hI1 hI2,
      integral_indicator_one (hTm.prod MeasurableSet.univ),
      integral_indicator_one (MeasurableSet.univ.prod hTm), integral_const, probReal_univ,
      one_smul]
    · simp [Measure.real, Measure.prod_prod]
    all_goals first
      | exact hIi.const_mul cδ
      | exact (hI1.add hI2).const_mul _
      | exact (hIi.const_mul cδ).add ((hI1.add hI2).const_mul _)
  have h1 : cδ * ∫ p, ‖z + p.1 - p.2‖ ^ (-t) ∂((gaussMeas (d := d) ε).prod (gaussMeas ε)) ≤
      cδ * (Ct * ‖z‖ ^ (-t)) := mul_le_mul_of_nonneg_left hIt hcδ
  have h2 : 2 * M * ((gaussMeas (d := d) ε).real T + (gaussMeas (d := d) ε).real T) ≤
      2 * M * (τ + τ) := by gcongr
  unfold smoothK
  have hmono' : ∫ p, negT s R (z + p.1 - p.2) ∂((gaussMeas (d := d) ε).prod (gaussMeas ε)) ≤
      c + (cδ * ∫ p, ‖z + p.1 - p.2‖ ^ (-t) ∂((gaussMeas (d := d) ε).prod (gaussMeas ε)) +
        2 * M * ((gaussMeas (d := d) ε).real T + (gaussMeas (d := d) ε).real T)) :=
    hmono.trans_eq hRHS
  linarith

/-- **E5.** -/
theorem kernelCompare : KernelCompareStep := by
  intro d s hd hds hsd t hst htd R hR θ hθ
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < s := by linarith
  have ht : 0 < t := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨Ct, hCt, hSF⟩ := gaussPairScaleFree d t hd1 ht htd
  set K' : ℝ := cK d s * (2 * R) ^ 2 with hK'
  have hK'0 : 0 ≤ K' := mul_nonneg (cK_nonneg hs hd1) (sq_nonneg _)
  set κ : ℝ := θ / (2 * (K' + 1) * (1 + Ct)) with hκ
  have hκ0 : 0 < κ := by positivity
  set δ : ℝ := κ ^ (t - s)⁻¹ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδκ : (2 * δ) ^ (t - s) = κ := by
    rw [show 2 * δ = κ ^ (t - s)⁻¹ by rw [hδ]; ring]
    exact Real.rpow_inv_rpow hκ0.le (by linarith)
  set cδ : ℝ := K' * (2 * δ) ^ (t - s) with hcδ
  have hcδ0 : 0 ≤ cδ := by rw [hcδ, hδκ]; positivity
  have hcδθ : cδ * (1 + Ct) ≤ θ / 2 := by
    rw [hcδ, hδκ, hκ]
    have h1 : 0 < 1 + Ct := by linarith
    rw [show K' * (θ / (2 * (K' + 1) * (1 + Ct))) * (1 + Ct) = θ / 2 * (K' / (K' + 1)) by
      field_simp]
    have : K' / (K' + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    nlinarith
  set M : ℝ := K' * δ ^ (-s) with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨ρ, hρ, hU⟩ := cutK_unif hs hd1 hR0 hδ0 (θ := θ / 4) (by positivity)
  set τ : ℝ := θ / (16 * (M + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨ε₀, hε₀, hTail⟩ := gaussTail d (ρ / 2) τ (half_pos hρ) hτ0
  refine ⟨ε₀, hε₀, fun ε hε hεle z hz => ?_⟩
  clear_value K' κ δ cδ M τ
  set T : Set (OneParticle d) := {u | ρ / 2 ≤ ‖u‖} with hT
  have hTm : MeasurableSet T := measurableSet_le measurable_const measurable_norm
  have hgT : (gaussMeas (d := d) ε).real T ≤ τ := ENNReal.toReal_le_of_le_ofReal hτ0.le (hTail ε hε hεle)
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = negT s R z + cδ * ‖z‖ ^ (-t) + θ / 4 := ⟨_, rfl⟩
  -- pointwise domination
  have hpt : ∀ p : OneParticle d × OneParticle d, negT s R (z + p.1 - p.2) ≤
      c0 + (cδ * ‖z + p.1 - p.2‖ ^ (-t) +
        2 * M * ((T ×ˢ Set.univ).indicator 1 p + (Set.univ ×ˢ T).indicator 1 p)) := by
    intro p
    set w := z + p.1 - p.2 with hw
    have h1 := abs_negT_sub_cutK_le hs hd1 hR0 hδ0 hst.le w
    have h2 := abs_negT_sub_cutK_le hs hd1 hR0 hδ0 hst.le z
    rw [← hK', ← hcδ] at h1 h2
    have hi0 : 0 ≤ (T ×ˢ Set.univ).indicator (1 : OneParticle d × OneParticle d → ℝ) p :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) p
    have hi0' : 0 ≤ (Set.univ ×ˢ T).indicator (1 : OneParticle d × OneParticle d → ℝ) p :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) p
    have h3 : |cutK s R δ w - cutK s R δ z| ≤ θ / 4 +
        2 * M * ((T ×ˢ Set.univ).indicator 1 p + (Set.univ ×ˢ T).indicator 1 p) := by
      by_cases hin : p.1 ∈ T ∨ p.2 ∈ T
      · have hsum : 1 ≤ (T ×ˢ Set.univ).indicator (1 : OneParticle d × OneParticle d → ℝ) p +
            (Set.univ ×ˢ T).indicator 1 p := by
          rcases hin with h | h
          · rw [Set.indicator_of_mem (Set.mk_mem_prod h (Set.mem_univ _))]
            simpa using hi0'
          · rw [Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ _) h)]
            simpa using hi0
        have hw' := abs_cutK_le hs hd1 hR0 hδ0 w
        have hz' := abs_cutK_le hs hd1 hR0 hδ0 z
        rw [← hK', ← hM] at hw' hz'
        have : |cutK s R δ w - cutK s R δ z| ≤ 2 * M := by
          have := abs_sub (cutK s R δ w) (cutK s R δ z); linarith
        nlinarith
      · push Not at hin
        have hu : ‖p.1‖ < ρ / 2 := by simpa [hT] using hin.1
        have hv : ‖p.2‖ < ρ / 2 := by simpa [hT] using hin.2
        have hdist : dist w z < ρ := by
          rw [dist_eq_norm, hw, show z + p.1 - p.2 - z = p.1 - p.2 by abel]
          linarith [norm_sub_le p.1 p.2]
        have := (hU w z hdist).le
        have : 0 ≤ 2 * M * ((T ×ˢ Set.univ).indicator (1 : OneParticle d × OneParticle d → ℝ) p +
            (Set.univ ×ˢ T).indicator 1 p) := by positivity
        linarith
    rw [abs_le] at h1 h2 h3
    rw [hc0]
    linarith [h1.2, h2.1, h3.2]
  -- integrate
  have hItle := integral_rpow_pair_le ht hCt.le hz (hSF ε hε z)
  have hmain := smoothK_le_of_pt hd1 hs hsd hR0 hε ht htd hcδ0 hM0 hTm hpt hItle hgT
  have hzt : 0 ≤ ‖z‖ ^ (-t) := Real.rpow_nonneg (norm_nonneg _) _
  have hMτ : 2 * M * (τ + τ) ≤ θ / 4 := by
    rw [hτ]
    have : 2 * M * (θ / (16 * (M + 1)) + θ / (16 * (M + 1))) = θ / 4 * (M / (M + 1)) := by
      field_simp; ring
    rw [this]
    have : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    nlinarith
  have hfin : cδ * ‖z‖ ^ (-t) + cδ * (Ct * ‖z‖ ^ (-t)) ≤ θ * ‖z‖ ^ (-t) := by
    have : cδ * (1 + Ct) * ‖z‖ ^ (-t) ≤ θ / 2 * ‖z‖ ^ (-t) :=
      mul_le_mul_of_nonneg_right hcδθ hzt
    nlinarith
  rw [hc0] at hmain
  linarith

end RieszPoincare.Providers.LD2A
