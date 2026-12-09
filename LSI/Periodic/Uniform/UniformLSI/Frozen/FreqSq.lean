
module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI

/-- `|k|²` for a frequency `k ∈ ℤ^d`. -/
def freqSq {d : ℕ} (k : Fin d → ℤ) : ℝ := ∑ j, ((k j : ℤ) : ℝ) ^ 2

end UniformLSI

end
