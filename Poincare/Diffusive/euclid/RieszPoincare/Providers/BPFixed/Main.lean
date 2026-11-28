import RieszPoincare.Providers.BPFixed.Assembly
import RieszPoincare.Providers.BPFixed.TagReduction
import RieszPoincare.Providers.BPFixed.FirstOrder

set_option autoImplicit false

/-!
# `thm:boundedprofile#fixed-level-exclusion`: conditional closures (E-46)

The tag reduction is proved (`bpTagReduction`), so the fixed-level statement is reduced to the
tagged density bound in probability, and further to vague compactness plus the limit density
bound.  Both results below are CONDITIONAL (distinct names; their premises are open step `Prop`s).
-/

namespace RieszPoincare.Providers.BPFixed

open RieszPoincare.Providers.BoundedProfile

/-- `BPFixedLevelExclusionStmt` from the tagged density bound in probability. -/
theorem bpFixedLevel_of_taggedDensity (hTD : BPTaggedDensityStep) :
    BPFixedLevelExclusionStmt :=
  bpFixedLevel_of_steps bpTagReduction hTD

/-- `BPFixedLevelExclusionStmt` from vague compactness and the limit density bound. -/
theorem bpFixedLevel_of_limitSteps (hComp : BPTaggedCompactnessStep)
    (hLD : BPLimitDensityBoundStep) : BPFixedLevelExclusionStmt :=
  bpFixedLevel_of_taggedDensity (taggedDensity_of_limitSteps hComp hLD)

end RieszPoincare.Providers.BPFixed
