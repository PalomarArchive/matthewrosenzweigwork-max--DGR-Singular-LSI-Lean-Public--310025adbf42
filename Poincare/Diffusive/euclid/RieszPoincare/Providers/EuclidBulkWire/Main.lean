import RieszPoincare.Providers.EuclidBulkCore.Reduced
import RieszPoincare.Providers.EuclidKernelPSD.Oscillation
import RieszPoincare.Providers.EuclidReplGap.Gap
import RieszPoincare.Providers.EuclidMobile.Main

set_option autoImplicit false

/-!
# pr:euclidean-bulk wiring (orchestrator)



E-22's `condVarSum`.
-/

namespace RieszPoincare.Providers.EuclidBulkWire

open MeasureTheory
open RieszPoincare.Providers.EuclidBulkCore RieszPoincare.Providers.EuclidBulk

/-- The oscillation premise `LocLipOscillationStmt` from `abs_sub_le_of_ae_norm_fderiv_le`. -/
theorem locLipOscillation : LocLipOscillationStmt := by
  intro d V hV S hSo hSc L hL x hx y hy
  have hint : (interior S).Nonempty := by rw [hSo.interior_eq]; exact ⟨x, hx⟩
  refine RieszPoincare.EuclidKernelPSD.abs_sub_le_of_ae_norm_fderiv_le hSc hint hV ?_ hx hy
  filter_upwards [hL] with z hz hzS
  have := hz hzS
  simpa [gradient] using this

/-- Formal statement. -/
theorem euclideanBulk : EuclideanBulkStmt :=
  euclideanBulk_of_open locLipOscillation RieszPoincare.Providers.EuclidReplGap.replacementGap
    RieszPoincare.Providers.EuclidMobile.condVarSum

end RieszPoincare.Providers.EuclidBulkWire
