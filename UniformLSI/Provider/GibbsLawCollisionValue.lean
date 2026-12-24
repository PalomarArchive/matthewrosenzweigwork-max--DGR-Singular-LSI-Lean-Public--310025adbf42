module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Frozen.Kernel
public import UniformLSI.Frozen.GibbsWeight
public import UniformLSI.Frozen.GibbsLaw
public import UniformLSI.Lib.Port.Collision

/-!
# Proof of `UniformLSI.gibbsLaw_collision_value`

This module supplies the proof of `UniformLSI.gibbsLaw_collision_value`.


-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open UniformLSI

/-- The law does not depend on the kernel's value at the collision point `0`: it is
the normalized Gibbs measure of any `g'` agreeing with `g_ε` off `0`. -/
theorem UniformLSI.Provider.gibbsLaw_collision_value {d N : ℕ} (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s)
    (hsd : s < d) (ha : 0 < a) (ε : ℝ≥0) (β : ℝ) (hβ : 0 ≤ β) (q : Fin N → Torus d → ℝ)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) (g' : Torus d → ℝ)
    (hg' : ∀ x, x ≠ 0 → g' x = kernel d s a hd hs hsd ha ε x) :
    gibbsLaw s a hd hs hsd ha ε β hβ q hqm hq0 hq1 =
      (configHaar d N).withDensity fun X =>
        ENNReal.ofReal (gibbsWeight g' β q X / ∫ Y, gibbsWeight g' β q Y ∂configHaar d N) :=
  UniformLSI.Lib.Port.withDensity_gibbsWeight_congr (by omega) _ _
    (fun x hx => (hg' x hx).symm) β q

end
