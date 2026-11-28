import RieszPoincare.Providers.EuclidMacroCore.RandomMeasure
import Mathlib.MeasureTheory.Measure.Regular
import Tablet.OneParticle

/-!
# Inequality localization on `P(ℝ^d)` (`pr:macroeu#cylinder-localization`, route deviation)

The source localizes `eq:eufirst` with smooth cylinder functions and the monotone class
theorem (L2786–L2791).  We localize instead with the class `IsLipTest` of `[0,1]`-valued
functions on `P(ℝ^d)` that are Lipschitz for the Lévy–Prokhorov metric (which metrizes the weak
topology): if `∫ Φ K dΘ ≥ 0` for every such `Φ`, then `K ≥ 0` `Θ`-a.e.
(`ae_nonneg_of_lipTest`).  The proof approximates indicators of closed sets by
`max 0 (1 - n·dist(·, F))` and uses weak regularity of finite measures on the metrizable
space `P(ℝ^d)`.
-/

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore

variable {d : ℕ}

/-- The Lévy–Prokhorov distance on `P(ℝ^d)`. -/
noncomputable def lpDist (μ ν : ProbabilityMeasure (OneParticle d)) : ℝ :=
  dist (LevyProkhorov.ofMeasure μ) (LevyProkhorov.ofMeasure ν)

/-- Test functionals: `[0,1]`-valued and Lévy–Prokhorov Lipschitz. -/
def IsLipTest (Φ : ProbabilityMeasure (OneParticle d) → ℝ) : Prop :=
  (∀ μ, 0 ≤ Φ μ) ∧ (∀ μ, Φ μ ≤ 1) ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ μ ν, |Φ μ - Φ ν| ≤ L * lpDist μ ν

lemma IsLipTest.continuous {Φ : ProbabilityMeasure (OneParticle d) → ℝ} (hΦ : IsLipTest Φ) :
    Continuous Φ := by
  obtain ⟨-, -, L, hL0, hL⟩ := hΦ
  set Ψ : LevyProkhorov (ProbabilityMeasure (OneParticle d)) → ℝ := fun x => Φ x.toMeasure
  have hΨ : LipschitzWith L.toNNReal Ψ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ hL0]
    exact hL x.toMeasure y.toMeasure
  have : Φ = Ψ ∘ LevyProkhorov.ofMeasure := rfl
  rw [this]
  exact hΨ.continuous.comp LevyProkhorov.continuous_ofMeasure_probabilityMeasure

lemma IsLipTest.measurable {Φ : ProbabilityMeasure (OneParticle d) → ℝ} (hΦ : IsLipTest Φ) :
    Measurable Φ :=
  hΦ.continuous.measurable

/-- The closed-set approximants `max 0 (1 - c·dist(·, F))`. -/
noncomputable def closedApprox (F : Set (LevyProkhorov (ProbabilityMeasure (OneParticle d))))
    (c : ℝ) (μ : ProbabilityMeasure (OneParticle d)) : ℝ :=
  max 0 (1 - c * infDist (LevyProkhorov.ofMeasure μ) F)

lemma isLipTest_closedApprox (F : Set (LevyProkhorov (ProbabilityMeasure (OneParticle d))))
    {c : ℝ} (hc : 0 ≤ c) : IsLipTest (closedApprox F c) := by
  refine ⟨fun μ => le_max_left _ _, fun μ => max_le zero_le_one ?_, c, hc, fun μ ν => ?_⟩
  · have := mul_nonneg hc (infDist_nonneg (x := LevyProkhorov.ofMeasure μ) (s := F))
    linarith
  · unfold closedApprox
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
    have h1 := infDist_le_infDist_add_dist (x := LevyProkhorov.ofMeasure μ)
      (y := LevyProkhorov.ofMeasure ν) (s := F)
    have h2 := infDist_le_infDist_add_dist (x := LevyProkhorov.ofMeasure ν)
      (y := LevyProkhorov.ofMeasure μ) (s := F)
    rw [dist_comm] at h2
    have : |infDist (LevyProkhorov.ofMeasure μ) F - infDist (LevyProkhorov.ofMeasure ν) F|
        ≤ lpDist μ ν := abs_sub_le_iff.2 ⟨by unfold lpDist; linarith, by unfold lpDist; linarith⟩
    rw [show (1 - c * infDist (LevyProkhorov.ofMeasure μ) F) -
        (1 - c * infDist (LevyProkhorov.ofMeasure ν) F) =
        -(c * (infDist (LevyProkhorov.ofMeasure μ) F - infDist (LevyProkhorov.ofMeasure ν) F))
        by ring, abs_neg, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left this hc

/-- Step 1: nonnegative integral over every closed set. -/
lemma setIntegral_nonneg_of_lipTest {Θ : Measure (ProbabilityMeasure (OneParticle d))}
    {K : ProbabilityMeasure (OneParticle d) → ℝ} (hK : Integrable K Θ)
    (h : ∀ Φ, IsLipTest Φ → 0 ≤ ∫ μ, Φ μ * K μ ∂Θ) {F : Set (ProbabilityMeasure (OneParticle d))}
    (hF : IsClosed F) : 0 ≤ ∫ μ in F, K μ ∂Θ := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  set F' : Set (LevyProkhorov (ProbabilityMeasure (OneParticle d))) :=
    LevyProkhorov.toMeasure ⁻¹' F
  have hF' : IsClosed F' := hF.preimage LevyProkhorov.continuous_toMeasure_probabilityMeasure
  have hne' : F'.Nonempty := by
    obtain ⟨μ, hμ⟩ := hne; exact ⟨LevyProkhorov.ofMeasure μ, hμ⟩
  have hlim : ∀ μ, Tendsto (fun n : ℕ => closedApprox F' ((n : ℝ) + 1) μ * K μ) atTop
      (𝓝 (F.indicator K μ)) := by
    intro μ
    by_cases hμ : μ ∈ F
    · have h0 : infDist (LevyProkhorov.ofMeasure μ) F' = 0 := infDist_zero_of_mem hμ
      simp [closedApprox, h0, indicator_of_mem hμ]
    · have hpos : 0 < infDist (LevyProkhorov.ofMeasure μ) F' :=
        (hF'.notMem_iff_infDist_pos hne').1 hμ
      rw [indicator_of_notMem hμ]
      have hev : ∀ᶠ n : ℕ in atTop, closedApprox F' ((n : ℝ) + 1) μ * K μ = 0 := by
        obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / infDist (LevyProkhorov.ofMeasure μ) F')
        filter_upwards [eventually_ge_atTop n₀] with n hn
        have : (1 : ℝ) ≤ ((n : ℝ) + 1) * infDist (LevyProkhorov.ofMeasure μ) F' := by
          have h1 : 1 / infDist (LevyProkhorov.ofMeasure μ) F' < (n : ℝ) + 1 := by
            have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          rw [div_lt_iff₀ hpos] at h1; linarith
        simp [closedApprox, max_eq_left (by linarith : 1 - ((n : ℝ) + 1) *
          infDist (LevyProkhorov.ofMeasure μ) F' ≤ 0)]
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  have hdom := tendsto_integral_of_dominated_convergence (μ := Θ)
    (F := fun (n : ℕ) μ => closedApprox F' ((n : ℝ) + 1) μ * K μ) (fun μ => ‖K μ‖)
    (fun n => ((isLipTest_closedApprox F' (by positivity)).continuous.aestronglyMeasurable).mul
      hK.1) hK.norm
    (fun n => Eventually.of_forall fun μ => by
      have h0 := (isLipTest_closedApprox F' (c := (n : ℝ) + 1) (by positivity)).1 μ
      have h1 := (isLipTest_closedApprox F' (c := (n : ℝ) + 1) (by positivity)).2.1 μ
      rw [norm_mul, Real.norm_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg _) h1)
    (Eventually.of_forall hlim)
  rw [integral_indicator hF.measurableSet] at hdom
  exact ge_of_tendsto' hdom fun n => h _ (isLipTest_closedApprox F' (by positivity))

/-- **Inequality localization.**  If `∫ Φ K dΘ ≥ 0` for every Lévy–Prokhorov-Lipschitz
`[0,1]`-valued `Φ`, then `K ≥ 0` almost everywhere. -/
theorem ae_nonneg_of_lipTest {Θ : Measure (ProbabilityMeasure (OneParticle d))}
    [IsFiniteMeasure Θ] {K : ProbabilityMeasure (OneParticle d) → ℝ} (hK : Integrable K Θ)
    (h : ∀ Φ, IsLipTest Φ → 0 ≤ ∫ μ, Φ μ * K μ ∂Θ) : ∀ᵐ μ ∂Θ, 0 ≤ K μ := by
  set K' := hK.1.mk K
  have hKK' : K =ᵐ[Θ] K' := hK.1.ae_eq_mk
  have hK'm : Measurable K' := hK.1.stronglyMeasurable_mk.measurable
  have hK'i : Integrable K' Θ := hK.congr hKK'
  set g : ProbabilityMeasure (OneParticle d) → ℝ≥0∞ := fun μ => ENNReal.ofReal (-K' μ)
  have hgm : Measurable g := hK'm.neg.ennreal_ofReal
  set m := Θ.withDensity g
  set A := {μ | K' μ < 0}
  have hA : MeasurableSet A := measurableSet_lt hK'm measurable_const
  have hfin : ∫⁻ μ, g μ ∂Θ ≠ ∞ := by
    refine ne_top_of_le_ne_top hK'i.2.ne (lintegral_mono fun μ => ?_)
    simp only [g, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (le_of_eq (Real.norm_eq_abs _).symm))
  have hmfin : IsFiniteMeasure m := isFiniteMeasure_withDensity hfin
  -- `m` vanishes on closed subsets of `A`
  have hclosed : ∀ F, F ⊆ A → IsClosed F → m F = 0 := by
    intro F hFA hF
    have hI := setIntegral_nonneg_of_lipTest hK h hF
    rw [setIntegral_congr_ae hF.measurableSet (hKK'.mono fun μ hμ _ => hμ)] at hI
    rw [withDensity_apply _ hF.measurableSet]
    have hnn : 0 ≤ᵐ[Θ.restrict F] fun μ => -K' μ :=
      (ae_restrict_iff' hF.measurableSet).2 (Eventually.of_forall fun μ hμ =>
        (neg_pos.2 (hFA hμ)).le)
    show ∫⁻ μ in F, ENNReal.ofReal (-K' μ) ∂Θ = 0
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun μ => -K' μ) hK'i.integrableOn.neg hnn,
      integral_neg]
    exact ENNReal.ofReal_eq_zero.2 (by linarith)
  have hmA : m A = 0 := by
    by_contra hne
    obtain ⟨F, hFA, hF, hlt⟩ := hA.exists_isClosed_sdiff_lt (measure_ne_top m A) hne
    have : m A ≤ m F + m (A \ F) :=
      (measure_mono (fun x hx => by
        by_cases hxF : x ∈ F
        · exact Or.inl hxF
        · exact Or.inr ⟨hx, hxF⟩)).trans (measure_union_le F (A \ F))
    rw [hclosed F hFA hF, zero_add] at this
    exact absurd (this.trans_lt hlt) (lt_irrefl _)
  have hgA : ∫⁻ μ, g μ ∂Θ = 0 := by
    rw [withDensity_apply _ hA] at hmA
    rw [← hmA, ← lintegral_indicator hA]
    refine lintegral_congr fun μ => ?_
    by_cases hμ : μ ∈ A
    · rw [indicator_of_mem hμ]
    · rw [indicator_of_notMem hμ]
      simp only [A, mem_ofPred_eq, not_lt] at hμ
      simp [g, hμ]
  have hg0 := (lintegral_eq_zero_iff hgm).1 hgA
  filter_upwards [hg0, hKK'] with μ hμ hμ'
  rw [hμ']
  simpa [g] using hμ
