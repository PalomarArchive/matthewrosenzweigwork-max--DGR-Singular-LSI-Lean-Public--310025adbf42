import RieszPoincare.Providers.EuclidMacroCore.RandomMeasure
import RieszPoincare.Providers.EuclidMacroCore.Assembly
import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# `pr:macroeu#tightness`, Prokhorov half (source L2558–L2562)

`empiricalTightness : EmpiricalTightnessStmt`.

Route (as the source): the moment sublevel sets `{μ : ∫⟨x⟩ dμ ≤ M}` are tight in `P(ℝ^d)`
(Markov), so have compact closure (Prokhorov in `P(ℝ^d)`); Markov's inequality for
`E_ν[∫⟨x⟩dμ_N] ≤ C` makes the laws of `μ_N` tight in `P(P(ℝ^d))`; Prokhorov in `P(P(ℝ^d))` (whose
hypotheses use `RandomMeasure.lean`: the Giry σ-algebra of `P(ℝ^d)` is Borel and `P(ℝ^d)` is
separable) and metrizability give a weakly convergent subsequence.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace RieszPoincare.EuclidMacroCore

open RieszPoincare.EuclidMacro RieszPoincare.WholeTail

variable {d : ℕ}

lemma continuous_empiricalProb {N : ℕ} :
    Continuous fun X : ParticleConfig d N => empiricalProb X := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : (fun X : ParticleConfig d 0 => empiricalProb X) =
        fun _ => (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure (OneParticle d)) := by
      funext X; exact dif_neg (lt_irrefl 0)
    rw [this]; exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro X
    unfold ContinuousAt
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    simp_rw [integral_empiricalProb hN]
    exact (continuous_empiricalPairing φ.continuous).continuousAt

lemma lintegral_bracket_empiricalProb {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N) :
    ∫⁻ x, ENNReal.ofReal (bracket x) ∂(empiricalProb X : Measure (OneParticle d)) =
      ENNReal.ofReal (empiricalPairing X bracket) := by
  have hc : (empiricalProb X : Measure (OneParticle d)) = empiricalMeasure X := by
    simp [empiricalProb, hN]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hc, empiricalMeasure, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, empiricalPairing, smul_eq_mul]
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hNr.le), ENNReal.ofReal_inv_of_pos hNr,
    ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ => (bracket_pos _).le]

/-- The moment sublevel set `{μ : ∫⟨x⟩ dμ ≤ M}`. -/
def momentSet (d : ℕ) (M : ℝ≥0∞) : Set (ProbabilityMeasure (OneParticle d)) :=
  {μ | ∫⁻ x, ENNReal.ofReal (bracket x) ∂(μ : Measure (OneParticle d)) ≤ M}

lemma isTight_momentSet {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (OneParticle d)) : Measure (OneParticle d)) |
      μ ∈ momentSet d M} := by
  refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  have hlim : Tendsto (fun r : ℝ => M / ENNReal.ofReal r) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_div (a := M) ENNReal.tendsto_ofReal_atTop (Or.inr hM)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  refine iSup₂_le fun μ' hμ' => ?_
  obtain ⟨μ, hμ, rfl⟩ := hμ'
  have hsub : {x : OneParticle d | r < ‖x‖} ⊆
      {x | ENNReal.ofReal r ≤ ENNReal.ofReal (bracket x)} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    refine ENNReal.ofReal_le_ofReal (hx.le.trans ?_)
    unfold bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg x])
  calc (μ : Measure (OneParticle d)) {x | r < ‖x‖}
      ≤ (μ : Measure (OneParticle d)) {x | ENNReal.ofReal r ≤ ENNReal.ofReal (bracket x)} :=
        measure_mono hsub
    _ ≤ (∫⁻ x, ENNReal.ofReal (bracket x) ∂(μ : Measure (OneParticle d))) / ENNReal.ofReal r :=
        meas_ge_le_lintegral_div contDiff_bracket.continuous.measurable.ennreal_ofReal.aemeasurable
          (by simpa using hr) ENNReal.ofReal_ne_top
    _ ≤ M / ENNReal.ofReal r := by gcongr; exact hμ

lemma measurableSet_momentSet_compl (M : ℝ≥0∞) : MeasurableSet (momentSet d M)ᶜ := by
  refine MeasurableSet.compl ?_
  exact measurableSet_le
    ((Measure.measurable_lintegral contDiff_bracket.continuous.measurable.ennreal_ofReal).comp
      measurable_subtype_coe) measurable_const

/-- **`pr:macroeu#tightness`, Prokhorov half** (L2558–L2562). -/
theorem empiricalTightness : EmpiricalTightnessStmt := by
  intro d N ν hν C hC hmom
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hmom
  have hemp : ∀ k, AEMeasurable (fun X : ParticleConfig d (N k) => empiricalProb X) (ν k) :=
    fun k => continuous_empiricalProb.measurable.aemeasurable
  let law : ℕ → ProbabilityMeasure (ProbabilityMeasure (OneParticle d)) :=
    fun k => ProbabilityMeasure.map ⟨ν k, hν k⟩ (hemp k)
  have hlaw : ∀ k, (law k : Measure (ProbabilityMeasure (OneParticle d))) =
      (ν k).map (fun X => empiricalProb X) := fun k =>
    ProbabilityMeasure.toMeasure_map _ _
  -- tightness of the tail of the laws
  have htight : IsTightMeasureSet
      {((P : ProbabilityMeasure (ProbabilityMeasure (OneParticle d))) :
        Measure (ProbabilityMeasure (OneParticle d))) | P ∈ range fun k => law (k₁ + k)} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε => ?_
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
    set M : ℝ≥0∞ := max 1 (C / ε) with hMdef
    have hMt : M ≠ ⊤ := max_ne_top ENNReal.one_ne_top (ENNReal.div_ne_top hC hε.ne')
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM0 : M ≠ 0 := (lt_of_lt_of_le zero_lt_one hM1).ne'
    have hCM : C / M ≤ ε := by
      rw [ENNReal.div_le_iff hM0 hMt]
      calc C = C / ε * ε := (ENNReal.div_mul_cancel hε.ne' hεt).symm
        _ ≤ M * ε := mul_le_mul_left (le_max_right _ _) ε
        _ = ε * M := mul_comm _ _
    refine ⟨closure (momentSet d M), isCompact_closure_of_isTightMeasureSet (isTight_momentSet hMt),
      ?_⟩
    rintro _ ⟨P, ⟨k, rfl⟩, rfl⟩
    have hk := hk₁ (k₁ + k) (Nat.le_add_right _ _)
    calc (law (k₁ + k) : Measure (ProbabilityMeasure (OneParticle d)))
          (closure (momentSet d M))ᶜ
        ≤ (law (k₁ + k) : Measure (ProbabilityMeasure (OneParticle d))) (momentSet d M)ᶜ :=
          measure_mono (compl_subset_compl.2 subset_closure)
      _ = ν (k₁ + k) ((fun X => empiricalProb X) ⁻¹' (momentSet d M)ᶜ) := by
          rw [hlaw, Measure.map_apply_of_aemeasurable (hemp _) (measurableSet_momentSet_compl M)]
      _ ≤ ν (k₁ + k) {X | M ≤ ENNReal.ofReal (empiricalPairing X bracket)} := by
          refine measure_mono fun X hX => ?_
          simp only [mem_preimage, mem_compl_iff, momentSet, mem_ofPred_eq, not_le] at hX ⊢
          rcases Nat.eq_zero_or_pos (N (k₁ + k)) with hN | hN
          · exfalso
            have h0 : (empiricalProb X : Measure (OneParticle d)) = Measure.dirac 0 := by
              simp [empiricalProb, hN]
            rw [h0, lintegral_dirac] at hX
            have : bracket (0 : OneParticle d) = 1 := by simp [bracket]
            rw [this, ENNReal.ofReal_one] at hX
            exact absurd hM1 (not_le.2 hX)
          · rw [lintegral_bracket_empiricalProb hN] at hX
            exact hX.le
      _ ≤ (∫⁻ X, ENNReal.ofReal (empiricalPairing X bracket) ∂(ν (k₁ + k))) / M :=
          meas_ge_le_lintegral_div
            continuous_empiricalPairing_bracket.measurable.ennreal_ofReal.aemeasurable hM0 hMt
      _ ≤ C / M := by gcongr
      _ ≤ ε := hCM
  -- Prokhorov in `P(P(ℝ^d))` and sequential extraction
  have hK := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨Q, -, φ, hφ, hQ⟩ := hK.tendsto_subseq (x := fun k => law (k₁ + k))
    (fun k => subset_closure ⟨k, rfl⟩)
  refine ⟨fun k => k₁ + φ k, fun a b hab => Nat.add_lt_add_left (hφ hab) k₁,
    (Q : Measure (ProbabilityMeasure (OneParticle d))), inferInstance, fun F => ?_⟩
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ F
  refine h.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [hlaw, integral_map (hemp _) F.continuous.aestronglyMeasurable]

end RieszPoincare.EuclidMacroCore
