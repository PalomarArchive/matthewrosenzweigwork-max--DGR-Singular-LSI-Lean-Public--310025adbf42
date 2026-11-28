import RieszPoincare.Providers.EuclidMacroCore.Main
import RieszPoincare.Providers.EuclidMacroCore.Assembly

set_option autoImplicit false

/-!
# Law-limit Markov bound (the "continuous mapping theorem" step of L3361)

`tendsto_pairing_gt_of_lawLimits` (conditional helper, distinct name): if the expected empirical
first moments are eventually bounded (so every subsequence has a law limit, by the proved
`EuclidMacroCore.empiricalTightness`), and every subsequential law limit `Θ` has
`∫ φ dμ ≤ c'` for `Θ`-a.e. `μ`, then `ν_k(⟨μ_N, φ⟩ > c) → 0` for every `c > c'`.

Provenance: the argument is copy-adapted from the same-root file
`RieszPoincare/Providers/EuclidMacroCore/Assembly.lean` (sha256
04dc962e3f2683b9e8805cf7294611585ff65cca7a7873df066784823b8eb1d2), proof of
`macroEuCore_of_parts`, from `-- convergence in probability` to the end.  Substitutions: the
two-sided bump `G t = min 1 (max 0 (2|t − c|/ε − 1))` around the deterministic value
`c = ∫ φ ρ₀` is replaced by the one-sided ramp `G t = min 1 (max 0 ((t − c')/(c − c')))`;
the a.e. identification `μ = ρ₀ dx` (via `limitSolution_of_parts` and `macroSolution_unique`)
is replaced by the premise `hall`; the event `{ε < |⟨μ_N,φ⟩ − c|}` becomes `{c < ⟨μ_N,φ⟩}`;
`testLaw …` is replaced by the abstract `ν k`, `hN` by `hNpos`, and the moment bound by the
premise `hmom`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace RieszPoincare.Providers.PFixedScale

open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.WholeTail

variable {d : ℕ}

/-- **Law-limit Markov bound** (conditional helper). -/
theorem tendsto_pairing_gt_of_lawLimits {N : ℕ → ℕ} (hNpos : ∀ᶠ k in atTop, 0 < N k)
    (ν : ∀ k, Measure (ParticleConfig d (N k))) (hνP : ∀ k, IsProbabilityMeasure (ν k))
    {Cm : ℝ≥0∞} (hCm : Cm ≠ ⊤)
    (hmom : ∀ᶠ k in atTop, ∫⁻ X, ENNReal.ofReal (empiricalPairing X bracket) ∂(ν k) ≤ Cm)
    (φ : OneParticle d →ᵇ ℝ) {c' c : ℝ} (hcc : c' < c)
    (hall : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)),
      IsProbabilityMeasure Θ → LawLimit (fun k => ν (σ k)) Θ →
      ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ,
        ∫ x, φ x ∂(μ : Measure (OneParticle d)) ≤ c') :
    Tendsto (fun k => ν k {X | c < empiricalPairing X φ}) atTop (𝓝 0) := by
  have hT := empiricalTightness
  have hcc' : 0 < c - c' := sub_pos.2 hcc
  set G : ℝ → ℝ := fun t => min 1 (max 0 ((t - c') / (c - c'))) with hG
  have hGc : Continuous G := by
    simp only [hG]; fun_prop
  have hG0 : ∀ t, 0 ≤ G t := fun t => le_min zero_le_one (le_max_left _ _)
  have hG1 : ∀ t, G t ≤ 1 := fun t => min_le_left _ _
  have hGlow : ∀ t, t ≤ c' → G t = 0 := by
    intro t ht
    simp only [hG]
    have : (t - c') / (c - c') ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hcc'.le
    rw [max_eq_left this, min_eq_right zero_le_one]
  have hGhigh : ∀ t, c < t → G t = 1 := by
    intro t ht
    simp only [hG]
    refine min_eq_left ?_
    refine le_max_of_le_right ?_
    rw [le_div_iff₀ hcc']
    linarith
  let F0 : C(ProbabilityMeasure (OneParticle d), ℝ) :=
    ⟨fun μ => G (∫ x, φ x ∂(μ : Measure (OneParticle d))),
      hGc.comp (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ)⟩
  let F : ProbabilityMeasure (OneParticle d) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound F0 1 fun μ μ' => by
      simp only [F0, ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith [hG0 (∫ x, φ x ∂(μ : Measure (OneParticle d))),
        hG1 (∫ x, φ x ∂(μ : Measure (OneParticle d))),
        hG0 (∫ x, φ x ∂(μ' : Measure (OneParticle d))),
        hG1 (∫ x, φ x ∂(μ' : Measure (OneParticle d)))]
  have hFapp : ∀ μ : ProbabilityMeasure (OneParticle d),
      F μ = G (∫ x, φ x ∂(μ : Measure (OneParticle d))) := fun _ => rfl
  -- along every subsequential limit, `∫ F dΘ = 0`
  have hlimF : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)),
      IsProbabilityMeasure Θ → LawLimit (fun k => ν (σ k)) Θ → ∫ μ, F μ ∂Θ = 0 := by
    intro σ hσ Θ hΘ hl
    have hae := hall σ hσ Θ hΘ hl
    rw [← integral_zero (ProbabilityMeasure (OneParticle d)) ℝ]
    refine integral_congr_ae ?_
    filter_upwards [hae] with μ hμ
    simp only [hFapp]
    exact hGlow _ hμ
  -- the expectations `E_{ν_k}[F(μ_{N_k})]` tend to `0`
  set E : ℕ → ℝ := fun k => ∫ X, F (empiricalProb X) ∂(ν k) with hEdef
  have hEt : Tendsto E atTop (𝓝 0) := by
    by_contra hne
    obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hne
    obtain ⟨ns, hns, hnsU⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨σ', hσ', Θ, hΘ, hl⟩ :=
      hT d (fun k => N (ns k)) (fun k => ν (ns k)) (fun k => hνP (ns k)) Cm hCm
        (hns.tendsto_atTop.eventually hmom)
    have hl' := hl F
    rw [hlimF (fun k => ns (σ' k)) (hns.comp hσ') Θ hΘ hl] at hl'
    obtain ⟨k, hk⟩ := (hl'.eventually hU).exists
    exact hnsU (σ' k) hk
  -- Markov: `ν_k(⟨μ_k,φ⟩ > c) ≤ E_k` once `N_k > 0`
  have hbd : ∀ᶠ k in atTop,
      (ν k) {X | c < empiricalPairing X φ} ≤ ENNReal.ofReal (E k) := by
    filter_upwards [hNpos] with k hNk
    have := hνP k
    have hpc : Continuous fun X : ParticleConfig d (N k) => empiricalPairing X φ :=
      continuous_empiricalPairing φ.continuous
    have hFe : ∀ X : ParticleConfig d (N k), F (empiricalProb X) = G (empiricalPairing X φ) :=
      fun X => by rw [hFapp, integral_empiricalProb hNk]
    have hgm : Measurable fun X : ParticleConfig d (N k) => G (empiricalPairing X φ) :=
      (hGc.comp hpc).measurable
    have hint : Integrable (fun X : ParticleConfig d (N k) => G (empiricalPairing X φ)) (ν k) :=
      Integrable.of_bound hgm.aestronglyMeasurable 1
        (Eventually.of_forall fun X => by
          rw [Real.norm_of_nonneg (hG0 _)]; exact hG1 _)
    have hEk : E k = ∫ X, G (empiricalPairing X φ) ∂(ν k) := by
      simp only [hEdef, hFe]
    rw [hEk, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun X => hG0 _)]
    calc (ν k) {X | c < empiricalPairing X φ}
        ≤ (ν k) {X | 1 ≤ ENNReal.ofReal (G (empiricalPairing X φ))} := by
          refine measure_mono fun X hX => ?_
          simp only [Set.mem_ofPred_eq] at hX ⊢
          rw [hGhigh _ hX, ENNReal.ofReal_one]
      _ = 1 * (ν k) {X | 1 ≤ ENNReal.ofReal (G (empiricalPairing X φ))} := (one_mul _).symm
      _ ≤ ∫⁻ X, ENNReal.ofReal (G (empiricalPairing X φ)) ∂(ν k) :=
          mul_meas_ge_le_lintegral₀ hgm.ennreal_ofReal.aemeasurable 1
  have hlimE : Tendsto (fun k => ENNReal.ofReal (E k)) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal hEt)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimE
    (Eventually.of_forall fun _ => zero_le) hbd

end RieszPoincare.Providers.PFixedScale
