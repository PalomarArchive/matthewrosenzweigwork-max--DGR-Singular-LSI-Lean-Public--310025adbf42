import RieszPoincare.Providers.BoundedProfile.Main
import RieszPoincare.Providers.BPBulkWire.Main
import RieszPoincare.Providers.BPExclusion.MicroMain
import RieszPoincare.Providers.BPInter.Main
import RieszPoincare.Providers.BPTest.Main
import RieszPoincare.Providers.BPDrift.Main
import RieszPoincare.Providers.BPIC.Main
import RieszPoincare.Providers.BPFixed.Main
import RieszPoincare.Providers.BPCompact.Main
import RieszPoincare.Providers.BPLimit.Main
import RieszPoincare.Providers.LD1M.Main
import RieszPoincare.Providers.LD2.Main
import RieszPoincare.Providers.LD4.Main
import RieszPoincare.Providers.LD4F.Main
import RieszPoincare.Providers.LD4L.Main
import RieszPoincare.Providers.LD4Loc.Main
import RieszPoincare.Providers.LD5b.Jensen
import RieszPoincare.Providers.LD5b.Bridge
import RieszPoincare.Providers.MarkRep.Represent
import RieszPoincare.Providers.MarkLog.Assembly
import RieszPoincare.Providers.LD2A.Main

set_option autoImplicit false

/-!
bridge `bpLimitEquation_of_ld2`, which is the frozen `LD4.bpLimitEquation_of_steps` body with
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace RieszPoincare.Providers.SealBProf

open RieszPoincare.Providers RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.BPFixed
open RieszPoincare.Providers.BPLimit RieszPoincare.Providers.LD4
open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidFourier

/-- Formal statement. -/
theorem bpLimitEquation_of_ld2 (hE : LD2.BPThetaEnergyStep) (hF : LD4FiniteNStep)
    (hLP : LD4LimitPassStep) (hLoc : LD4LocalizeStep) (hD : LD4DenseStep) :
    BPLimitEquationStep := by
  intro d s bds hP B L C₁ κ α N βs bs g hseq t C hst htd hSB τ hτ β hβ Θ hΘ hmass hcyl hreg
  have hβ0 : 0 ≤ β := ge_of_tendsto' hβ fun k => (hseq.2.2.1 (τ k)).1
  have hEn : 0 < β → ∫⁻ μ, pairEnergy t μ ∂Θ < ⊤ := fun hb =>
    hE d s bds hP B L C₁ κ α N βs bs g hseq t C hst htd hSB τ hτ β hβ hb Θ hΘ hmass hcyl
  obtain ⟨𝒱, h𝒱c, h𝒱s, hext⟩ := hD d s bds β L hP hβ0
  have hfam : ∀ᵐ μ ∂Θ, ∀ v ∈ 𝒱, BPMarkedIneq s bds β L v μ := by
    rw [ae_ball_iff h𝒱c]
    intro v hv
    have h1 := ae_ldIntegrand_nonpos hF hLP hLoc hP hseq hst htd hSB hτ hβ hΘ hmass hcyl hEn
      (h𝒱s v hv).1 (h𝒱s v hv).2 (σ := 1) (by norm_num)
    have h2 := ae_ldIntegrand_nonpos hF hLP hLoc hP hseq hst htd hSB hτ hβ hΘ hmass hcyl hEn
      (h𝒱s v hv).1 (h𝒱s v hv).2 (σ := -1) (by norm_num)
    filter_upwards [h1, h2] with μ hμ1 hμ2 using bpMarkedIneq_of_halves hμ1 hμ2
  have hreg' : ∀ᵐ μ ∂Θ, 0 < β → ∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ μ < ⊤ := by
    by_cases hb : 0 < β
    · filter_upwards [hreg hb] with μ h _ using h.2.1
    · exact Eventually.of_forall fun μ h => absurd h hb
  filter_upwards [hmass, hfam, hreg'] with μ hμ hI hR
  have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ ENNReal.one_lt_top⟩
  exact hext μ inferInstance hR hI

/-- Formal statement. -/
theorem intermediate : BPIntermediateExclusionStmt :=
  BPInter.bpIntermediate_of_BC ⟨BPTest.bpTestCostStep, BPDrift.bpDriftHessStep⟩
    BPIC.bpBackgroundModulusStep

/-- `BPFixedLevelExclusionStmt`, conditional on LD-2a (DRAFT wiring). -/
theorem fixedLevel_of (hA : LD2.LD2EmpiricalStep) : BPFixedLevelExclusionStmt :=
  bpFixedLevel_of_limitSteps BPCompact.bpTaggedCompactness
    (bpLimitDensity_of_openLanes LD1M.bpShearMomentMod (LD2.bpProfileEnergy_of_empirical hA)
      (bpLimitEquation_of_ld2 (LD2.bpThetaEnergy_of_empirical hA) LD4F.ld4FiniteNStep
        LD4L.ld4LimitPass LD4Loc.ld4Localize LD4Loc.ld4Dense)
      (LD5b.ld3_of_e51 MarkRep.markRepresentStep) (LD5b.ld5a_of_e51 MarkLog.markedLogDensityStep)
      LD5b.bpJensenBound)

/-- `BPFixedLevelExclusionStmt`, unconditionally. -/
theorem fixedLevel : BPFixedLevelExclusionStmt := fixedLevel_of LD2A.ld2Empirical

end RieszPoincare.Providers.SealBProf
