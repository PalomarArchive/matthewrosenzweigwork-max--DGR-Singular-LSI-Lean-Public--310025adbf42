import RieszPoincare.Providers.EuclidLimFirst.Extend

/-!
# Assembly of `LimitFirstOrderStmt` modulo the `β = 0` density (`#beta-zero-density`)

`limitFirstOrder_of_betaZero : BetaZeroACStmt → LimitFirstOrderStmt`.  `BetaZeroACStmt` (the
graph node `pr:macroeu#beta-zero-density`, L2775–L2803) is a helper `Prop` with its own name; it
is proved separately in `BetaZero.lean`.  Everything else is proved here: subsequence reduction,
the localized sandwich on a countable dense family, the Rademacher identification of the well
term, and the extension to all compactly supported smooth fields.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail

/-- `pr:macroeu#beta-zero-density` along the full sequence: at `β = 0`, `Θ`-a.e. limit
measure is absolutely continuous. -/
def BetaZeroACStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ) (β : ℝ)
    (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ)
    (f : ∀ k, ParticleConfig d (N k) → ℝ),
    MacroSetting d s b B lam Lam C₀ N βs β Vs V f → β = 0 →
  ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)), IsProbabilityMeasure Θ →
    LawLimit (fun k => testLaw d (N k) s b (βs k) (Vs k) (f k)) Θ →
  ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, (μ : Measure (OneParticle d)) ≪ volume

variable {d : ℕ}

/-- Subsequences inherit the standing data. -/
lemma macroSetting_comp {s b B lam Lam C₀ : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ} {β : ℝ}
    {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ} {f : ∀ k, ParticleConfig d (N k) → ℝ}
    (hset : MacroSetting d s b B lam Lam C₀ N βs β Vs V f) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    MacroSetting d s b B lam Lam C₀ (N ∘ σ) (βs ∘ σ) β (Vs ∘ σ) V (fun k => f (σ k)) := by
  obtain ⟨hKR, hN, hβs, hβlim, ⟨hlam, hLam, hC₀, hVs, hH, hrad, h0, hVlim⟩, hf, hfc, hf1, hE⟩ :=
    hset
  refine ⟨hKR, hN.comp hσ, fun k => hβs (σ k), hβlim.comp hσ.tendsto_atTop,
    ⟨hlam, hLam, hC₀, fun k => hVs _, fun k => hH _, fun k => hrad _, fun k => h0 _, ?_⟩,
    fun k => hf _, fun k => hfc _, fun k => hf1 _, hE.comp hσ.tendsto_atTop⟩
  intro u hu x
  obtain ⟨t, ht, h⟩ := hVlim u hu x
  exact ⟨t, ht, hσ.tendsto_atTop.eventually h⟩

/-- **`LimitFirstOrderStmt` from the `β = 0` density node.** -/
theorem limitFirstOrder_of_betaZero (hBZ : BetaZeroACStmt) : LimitFirstOrderStmt := by
  intro d s b B lam Lam C₀ N βs β Vs V f hset σ hσ Θ hΘ hlaw
  have hset' := macroSetting_comp hset hσ
  have hs := MacroSetting.s_pos hset'
  have hb := MacroSetting.b_pos hset'
  have hβ0 := MacroSetting.beta_nonneg hset'
  have hW : WellSeq lam Lam C₀ (Vs ∘ σ) V := hset'.2.2.2.2.1
  have hsd : s < d := hset.1.2.2.1
  set t₀ := (s + d) / 2 with ht₀
  have hst : s < t₀ := by rw [ht₀]; linarith
  have htd : t₀ < d := by rw [ht₀]; linarith
  have ht₀p : 0 < t₀ := hs.trans hst
  obtain ⟨𝒱, h𝒱c, h𝒱, h𝒱d⟩ := exists_countable_dense_fields (d := d)
  have hsand : ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, ∀ u ∈ 𝒱, ∀ m : ℕ,
      ∫ x, loF Lam V u (1 / ((m : ℝ) + 1)) x ∂(μ : Measure (OneParticle d)) ≤
          Hval s b β u (μ : Measure (OneParticle d)) ∧
        Hval s b β u (μ : Measure (OneParticle d)) ≤
          ∫ x, hiF Lam V u (1 / ((m : ℝ) + 1)) x ∂(μ : Measure (OneParticle d)) := by
    rw [ae_ball_iff h𝒱c]
    intro u hu
    rw [ae_all_iff]
    intro m
    exact sandwich hset' hlaw hst htd (h𝒱 u hu).1 (h𝒱 u hu).2 (by positivity)
  have hE : ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ,
      β = 0 ∨ pairEnergy t₀ (μ : Measure (OneParticle d)) < ⊤ := by
    rcases hβ0.lt_or_eq with hβ | hβ
    · filter_upwards [ae_lt_top (measurable_pairEnergy ht₀p)
        (expected_pairEnergy_lt_top hset' hβ hst htd Θ hlaw).ne] with μ hμ
      exact Or.inr hμ
    · exact Eventually.of_forall fun μ => Or.inl hβ.symm
  have hac : ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ,
      β = 0 → (μ : Measure (OneParticle d)) ≪ volume := by
    by_cases hβ : β = 0
    · filter_upwards [hBZ d s b B lam Lam C₀ (N ∘ σ) (βs ∘ σ) β (Vs ∘ σ) V (fun k => f (σ k))
        hset' hβ Θ hΘ hlaw] with μ hμ
      exact fun _ => hμ
    · exact Eventually.of_forall fun μ h => absurd h hβ
  filter_upwards [hsand, hE, hac] with μ hμs hμE hμac
  refine ⟨hμac, fun hμv v hv hvc => ?_⟩
  have hu : ∀ u ∈ 𝒱, FirstOrderEq s b β V u (μ : Measure (OneParticle d)) := fun u hu =>
    firstOrderEq_of_hval hW (h𝒱 u hu).1 (h𝒱 u hu).2
      (hval_eq_of_sandwich hW hμv (h𝒱 u hu).1 (h𝒱 u hu).2 (hμs u hu))
  obtain ⟨R0, hR0⟩ := hvc.isCompact.isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := exists_nat_ge R0
  have hvR : tsupport v ⊆ closedBall (0 : OneParticle d) R := fun x hx => by
    simpa using (hR0 x hx).trans hR
  obtain ⟨u, hu𝒱, huR, hconv⟩ := h𝒱d R v hv hvR
  have hE' : β = 0 ∨ ∃ t, s ≤ t ∧ pairEnergy t (μ : Measure (OneParticle d)) < ⊤ := by
    rcases hμE with h | h
    · exact Or.inl h
    · exact Or.inr ⟨t₀, hst.le, h⟩
  exact firstOrderEq_of_approx hW hs hb hE' hv hvc (fun m => h𝒱 _ (hu𝒱 m)) huR hvR hconv
    (fun m => hu _ (hu𝒱 m))

end RieszPoincare.EuclidLimFirst
