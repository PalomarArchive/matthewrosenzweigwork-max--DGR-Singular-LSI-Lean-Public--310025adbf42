import RieszPoincare.Providers.PLimLog.Solution
import RieszPoincare.Providers.PLimLog.BetaZero
import RieszPoincare.Providers.EuclidPosCore.Well
import RieszPoincare.Providers.EuclidLimFirst.Identify

set_option autoImplicit false

/-!
# Assembly of lane (c), `PFixedScale.PLimitLogEquationStmt`, from its step `Prop`s

`pLimitLogEquation_of_steps : PBetaZeroACStmt → PMarkedFirstOrderStmt → MarkRepresentStep →
MarkedLogDensityStep → PLimitLogEquationStmt` (conditional helper, distinct name; the step
`Prop`s are internal, see `Steps.lean`).  The pointwise representative is the proved
`solution_of_density_eq_pert`.  With the proved limit-level steps `pBetaZeroAC` and
`pMarkedFirstOrder`: `pLimitLogEquation_of_detSteps : MarkRepresentStep → MarkedLogDensityStep →
PLimitLogEquationStmt`; only the two deterministic steps remain open.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PLimLog

open RieszPoincare.Providers.PFixedScale RieszPoincare.Providers.Rperturb
open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore

variable {d : ℕ}

/-- Every `WellSeq` limit is a `WeakWell` (audited `EuclidPosCore.wellWeakStep`,
`EuclidLimFirst.limitWell_norm_gradient_le`). -/
lemma weakWell_of_wellSeq {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ}
    (hW : WellSeq lam Lam C₀ Vs V) : WeakWell V := by
  refine ⟨hW.2.2.2.2.2.2.2.continuous
      (Eventually.of_forall fun k => (hW.2.2.2.1 k).continuous).frequently, fun R => ?_,
    RieszPoincare.EuclidPosCore.wellWeakStep d lam Lam C₀ Vs V hW⟩
  refine ⟨wellGradConst lam Lam C₀ * Real.sqrt (1 + (R + 1) ^ 2), fun x hx => ?_⟩
  rw [RieszPoincare.EuclidLimFirst.norm_fderiv_eq_norm_gradient]
  refine (RieszPoincare.EuclidLimFirst.limitWell_norm_gradient_le hW x).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  nlinarith [norm_nonneg x]

/-- **Lane (c) from its steps.** -/
theorem pLimitLogEquation_of_steps (h1 : PBetaZeroACStmt) (h2 : PMarkedFirstOrderStmt)
    (h3 : MarkRepresentStep) (h4 : MarkedLogDensityStep) : PLimitLogEquationStmt := by
  intro d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f hset hmom σ hσ Θ hΘ hlaw
  have hW := wellSeq_of_pMacroSetting hset
  obtain ⟨⟨⟨hd, hs, hsd, hb, -⟩, hL, -⟩, -, hβs, hβlim, -⟩ := id hset
  have hK : KernelRange d s b := ⟨hd, hs, hsd, hb⟩
  have hβ0 : 0 ≤ β := ge_of_tendsto' hβlim fun k => (hβs k).1
  have hac : ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ,
      β = 0 → (μ : Measure (OneParticle d)) ≪ volume := by
    by_cases hβ : β = 0
    · filter_upwards [h1 d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f hset hmom hβ σ hσ Θ hΘ hlaw]
        with μ hμ
      exact fun _ => hμ
    · exact Eventually.of_forall fun μ h => absurd h hβ
  filter_upwards [hac, h2 d s b B lam Lam C₀ L α N βs β V₀s ws V₀ f hset hmom σ hσ Θ hΘ hlaw]
    with μ hμac hμF
  intro hreg
  have hμ : (μ : Measure (OneParticle d)) ≪ volume := by
    rcases hβ0.eq_or_lt with h | h
    · exact hμac h.symm
    · exact (hreg h).1
  have hreg' : 0 < β → (∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧
      pairEnergy t₁ (μ : Measure (OneParticle d)) < ⊤) ∧
      highFreqEnergy d s (μ : Measure (OneParticle d)) < ⊤ := fun h => (hreg h).2
  obtain ⟨F, hFm, hFL, hFeq⟩ :=
    h3 d s b β L V₀ hK hβ0 hL (weakWell_of_wellSeq hW) μ inferInstance
      (fun h => (hreg' h).1) (hμF hμ)
  obtain ⟨c, Ψ, hΨ, hΨ0, hkey⟩ :=
    (h4 d s b β L V₀ hK hβ0 (weakWell_of_wellSeq hW) μ inferInstance (fun _ => hμ) hreg' F hFm
      hFL hFeq).2
  obtain ⟨ρ, hsol, hμρ⟩ :=
    solution_of_density_eq_pert hK hβ0 hL hW hΨ hΨ0 (μ : Measure (OneParticle d)) hμ c hkey
  exact ⟨ρ, Ψ, hΨ, hΨ0, hsol, hμρ⟩

/-- **Lane (c) from its two open deterministic steps** (the limit-level steps are proved). -/
theorem pLimitLogEquation_of_detSteps (h3 : MarkRepresentStep) (h4 : MarkedLogDensityStep) :
    PLimitLogEquationStmt :=
  pLimitLogEquation_of_steps pBetaZeroAC pMarkedFirstOrder h3 h4

end RieszPoincare.Providers.PLimLog
