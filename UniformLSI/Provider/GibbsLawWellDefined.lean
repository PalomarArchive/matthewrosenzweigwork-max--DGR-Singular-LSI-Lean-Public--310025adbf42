module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Frozen.Kernel
public import UniformLSI.Frozen.GibbsWeight
public import UniformLSI.Frozen.GibbsLaw
public import UniformLSI.Lib.Gibbs.WellDefined

/-!
# Proof of `UniformLSI.gibbsLaw_wellDefined`

This module supplies the proof of `UniformLSI.gibbsLaw_wellDefined`.


-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Provider

/-- Well-definedness of (1.2) on its whole domain: the weight is integrable, `0 < Z`, and `P` is
a probability measure. -/
theorem gibbsLaw_wellDefined {d N : ℕ} (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) (β : ℝ) (hβ : 0 ≤ β) (q : Fin N → Torus d → ℝ)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    Integrable (gibbsWeight (kernel d s a hd hs hsd ha ε) β q) (configHaar d N) ∧
    0 < ∫ X, gibbsWeight (kernel d s a hd hs hsd ha ε) β q X ∂configHaar d N ∧
    IsProbabilityMeasure (gibbsLaw s a hd hs hsd ha ε β hβ q hqm hq0 hq1) :=
  UniformLSI.Lib.Gibbs.gibbsLaw_wellDefined' s a hd hs hsd ha ε β hβ q hqm hq0 hq1

end UniformLSI.Provider

end
