module

public import Tablet.CanonicalLaw
public import Tablet.SmoothCore
public import Tablet.CoordinateGradient
public import Tablet.BackgroundPairMean
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import RieszPoincare.Defs.TorusModulatedEnergy

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal (3.6)–(3.7), main L1708–1715): `𝕂_{N,β}(μ) = 𝔼_{μ^{⊗N}} e^{-βN F_N}` and
`dℚ_{N,β}(μ) = e^{-βN F_N} 𝕂⁻¹ dμ^{⊗N}`; the energy formula is used on distinct configurations,
with the infinite-energy convention at collisions (weight `e^{-∞} = 0` for `β ≠ 0`; at `β = 0`
the law is `μ^{⊗N}`). -/
noncomputable def TorusLiteralModulatedLaw {d N : ℕ} (μ : UnitAddTorus (Fin d) → ℝ) (s a β : ℝ) :
    Measure (Configuration d N) :=
  let ν := (volume : Measure (UnitAddTorus (Fin d))).withDensity (fun x => ENNReal.ofReal (μ x))
  let R : Measure (Configuration d N) := Measure.pi (fun _ => ν)
  let w : Configuration d N → ℝ := fun X =>
    if β = 0 then 1 else
      if ∃ i j : Fin N, i ≠ j ∧ X i = X j then 0 else
        Real.exp (-β * (N : ℝ) * TorusModulatedEnergy μ s a X)
  R.withDensity (fun X => ENNReal.ofReal (w X / ∫ Y, w Y ∂R))

end RieszPoincareDraft
