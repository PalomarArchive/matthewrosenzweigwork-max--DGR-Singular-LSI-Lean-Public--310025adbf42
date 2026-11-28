import RieszPoincare.Providers.EuclidPosCore.ForceWeak

/-!
# Proof of `ForceStep`

The force field is the principal value `force s b ρ` (`ForceL2.lean`): it is in `L²_loc`
(`ForceConv.lean`), it is the weak gradient of `g*ρ` (`ForceWeak.lean`), and it desymmetrizes
the pair term of the first-order equation (`ForceDesym.lean`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore

theorem forceStep : ForceStep := by
  intro d s b hK μ hμ hac hpe hL2 hTr
  obtain ⟨t₀, hst, -, hE⟩ := hpe
  obtain ⟨C, hTr⟩ := hTr
  obtain ⟨hd2, hds, hsd, hb⟩ := hK
  have hd : 1 ≤ d := by omega
  have hs : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hρm : Measurable (dens μ) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hρ0 : ∀ x, 0 ≤ dens μ x := fun x => ENNReal.toReal_nonneg
  have hρi : Integrable (dens μ) := Measure.integrable_toReal_rnDeriv
  refine ⟨force s b (dens μ),
    aestronglyMeasurable_force hd hs hb hsd hds hρm hρ0 hρi hTr,
    lintegral_force_sq_lt_top hd hs hb hsd hds hρm hρ0 hρi hTr,
    locallyIntegrable_rieszConv hd hs hb hsd hρm hρ0 hρi,
    fun ψ hψ hψs w => weak_rieszConv hd hs hb hsd hds hρm hρ0 hρi hTr ψ hψ hψs w,
    fun v hv hvs => desym hd hs hb hsd hds μ hac hst hE hL2 hTr hv hvs⟩

end RieszPoincare.EuclidPosCore
