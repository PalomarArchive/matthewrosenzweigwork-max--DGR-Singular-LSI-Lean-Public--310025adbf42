import RieszPoincare.Providers.BPLimit.Interfaces
import RieszPoincare.Providers.PLimLog.Steps

set_option autoImplicit false

/-!
# Bridge maps E-51 → BP (LD-3, LD-5a) (E-61)


`MarkedFirstOrderEq` at `V = fun _ => 0` (definitionally), and the zero well is a `WeakWell`.
Hence the integrated generic E-51 steps deliver the BP steps:
* `weakWell_zero : PLimLog.WeakWell (fun _ => 0)`;
* `ld3_of_e51 : PLimLog.MarkRepresentStep → BPLimit.BPMarkRepresentStep`;
* `ld5a_of_e51 : PLimLog.MarkedLogDensityStep → BPLimit.BPMarkedLogDensityStep`.
These are conditional maps (distinct names); they prove neither step.
-/

open MeasureTheory

namespace RieszPoincare.Providers.LD5b

open RieszPoincare.Providers.BPLimit RieszPoincare.Providers.PLimLog

variable {d : ℕ}

/-- The zero well is a `WeakWell`: continuous, zero derivative, and the weak-gradient identity
reads `0 = 0`. -/
theorem weakWell_zero : WeakWell (fun _ : OneParticle d => (0 : ℝ)) := by
  refine ⟨continuous_const, fun _ => ⟨0, fun x _ => ?_⟩, fun ψ _ _ w => ?_⟩
  · rw [fderiv_const_apply, norm_zero]
  · simp only [mul_zero, integral_zero, fderiv_const_apply, zero_apply,
      neg_zero]

/-- LD-3 from E-51's generic `MarkRepresentStep` at `V = 0`. -/
theorem ld3_of_e51 (h : MarkRepresentStep) : BPMarkRepresentStep := by
  intro d s bds β L hK hβ hL μ hμ hE hI
  exact h d s bds β L (fun _ => 0) hK hβ hL weakWell_zero μ hμ hE hI

/-- LD-5a from E-51's generic `MarkedLogDensityStep` at `V = 0`. -/
theorem ld5a_of_e51 (h : MarkedLogDensityStep) : BPMarkedLogDensityStep := by
  intro d s bds β L hK hβ μ hμ hac hreg F hF hFL hEq
  exact h d s bds β L (fun _ => 0) hK hβ weakWell_zero μ hμ hac hreg F hF hFL hEq

end RieszPoincare.Providers.LD5b
