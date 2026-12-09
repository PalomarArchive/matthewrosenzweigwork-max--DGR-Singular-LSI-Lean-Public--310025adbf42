
module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Frozen.Kernel
public import UniformLSI.Frozen.GibbsWeight

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- The law (1.2) on its source domain (kernel `g_ε`, `β ≥ 0`, measurable probability densities
`q_i`): `P(dX) = Z⁻¹ gibbsWeight(X) m^{⊗N}(dX)`, `Z = ∫ gibbsWeight dm^{⊗N}`.
`gibbsLaw_wellDefined` proves `0 < Z < ∞` and that `P` is a probability measure on this whole
domain. -/
noncomputable def gibbsLaw {d N : ℕ} (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) (β : ℝ) (_hβ : 0 ≤ β) (q : Fin N → Torus d → ℝ)
    (_hqm : ∀ i, Measurable (q i)) (_hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x)
    (_hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) : Measure (Config d N) :=
  (configHaar d N).withDensity fun X =>
    ENNReal.ofReal (gibbsWeight (kernel d s a hd hs hsd ha ε) β q X /
      ∫ Y, gibbsWeight (kernel d s a hd hs hsd ha ε) β q Y ∂configHaar d N)

end UniformLSI

end
