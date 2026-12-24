module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Frozen.HeatKernel

/-!
# Definitions for the uniform one-site conditional Poincaré inequality

The heat-smoothed kernel `G_ε = e^{εΔ} G` (`G_0 = G`), the charge potential `U = G_ε * η`, and
the one-site law `ν = Z⁻¹ q e^{-U} m` on the one-particle carrier `Config d 1`.

-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.CondPI

open UniformLSI

/-- `G_ε = e^{εΔ} G = p_ε * G` for `ε > 0`, and `G_0 = G`. -/
noncomputable def heatSmooth {d : ℕ} (G : Torus d → ℝ) (ε : ℝ≥0) (z : Torus d) : ℝ :=
  if h : 0 < (ε : ℝ) then ∫ w, heatKernel d ⟨ε, h⟩ (z - w) * G w ∂torusHaar d else G z

/-- The charge potential `U = G_ε * η`, `U(x) = ∫ G_ε(x - y) dη(y)`. -/
noncomputable def chargePotential {d : ℕ} (G : Torus d → ℝ) (ε : ℝ≥0) (η : Measure (Torus d))
    (x : Torus d) : ℝ :=
  ∫ y, heatSmooth G ε (x - y) ∂η

/-- Normalizer `Z = ∫ q e^{-U} dm` of the one-site law (one-particle carrier `Config d 1`). -/
noncomputable def condZ {d : ℕ} (q U : Torus d → ℝ) : ℝ :=
  ∫ X, q (X 0) * Real.exp (-U (X 0)) ∂configHaar d 1

/-- One-site law `ν = Z⁻¹ q e^{-U} m` on `Config d 1`. -/
noncomputable def condRef {d : ℕ} (q U : Torus d → ℝ) : Measure (Config d 1) :=
  (configHaar d 1).withDensity fun X =>
    ENNReal.ofReal (q (X 0) * Real.exp (-U (X 0)) / condZ q U)

end UniformLSI.Lib.CondPI
