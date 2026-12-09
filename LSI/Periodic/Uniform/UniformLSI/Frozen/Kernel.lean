
module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.HeatKernel

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- `g_ε = e^{εΔ} g_{d,s}` (`d ≥ 2`, `0 ≤ s < d`, `a > 0`, `ε ≥ 0`) for the periodic kernel with
`ĝ(0) = 0`, `ĝ(k) = a(2π|k|)^{s-d}`, through the heat representation (2.1):
`g_ε(x) = a/Γ(α/2) ∫₀^∞ t^{α/2-1} (p_{t+ε}(x) - 1) dt`, `α = d - s`; the time integral runs over
the subtype `(0, ∞)` so that the heat time `t + ε` carries its positivity proof.
At the single point `ε = 0, x = 0` the source value is `+∞`; the real value `0` there is the
convention, and `gibbsLaw_collision_value` proves the law does not depend on it.
Characterized by `kernel_characterization`. -/
noncomputable def kernel (d : ℕ) (s a : ℝ) (_hd : 2 ≤ d) (_hs : 0 ≤ s) (_hsd : s < d)
    (_ha : 0 < a) (ε : ℝ≥0) (x : Torus d) : ℝ :=
  if ε = 0 ∧ x = 0 then 0 else
    a / Real.Gamma (((d : ℝ) - s) / 2) *
      ∫ t : Set.Ioi (0 : ℝ), (t : ℝ) ^ (((d : ℝ) - s) / 2 - 1) *
        (heatKernel d ⟨(t : ℝ) + ε, add_pos_of_pos_of_nonneg t.2 ε.2⟩ x - 1)
        ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ))

end UniformLSI

end
