module

public import Mathlib
public import UniformLSI.Frozen.Kernel
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Lib.SmallStrength.Defs

/-!
# Definitions for the positive split `lem:common-positive-split`

`κ`, `w_R`, the short kernel `S_{R,ε} = e^{εΔ} S_R`, its mass `M_R`, the constant `M_p`,
the smooth remainder `K_R`, the torus distance, smoothness on the torus and the profile `Φ_{R,s}`.
Namespace `UniformLSI.Lib.PosSplit`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.PosSplit

open UniformLSI UniformLSI.Lib.SmallStrength

noncomputable section

/-- `κ = a / Γ(α/2)`, `α = d - s`. -/
def kappa (d : ℕ) (s a : ℝ) : ℝ := a / Real.Gamma (((d : ℝ) - s) / 2)

/-- `w_R(t) = (1 - e^{-R²/t})^p`. -/
def wR (p : ℕ) (R t : ℝ) : ℝ := (1 - Real.exp (-(R ^ 2 / t))) ^ p

/-- `S_{R,ε} = e^{εΔ} S_R`; `S_R = S_{R,0}`. Same conventions as the frozen `kernel`
(time integral over `Ioi 0`, real value `0` at the single point `ε = 0, x = 0` where the source
value is `+∞`). -/
def shortKernel (d : ℕ) (s a : ℝ) (p : ℕ) (R : ℝ) (ε : ℝ≥0) (x : Torus d) : ℝ :=
  if ε = 0 ∧ x = 0 then 0 else
    kappa d s a *
      ∫ t : Set.Ioi (0 : ℝ), (t : ℝ) ^ (((d : ℝ) - s) / 2 - 1) * wR p R t *
        heatKernel d ⟨(t : ℝ) + ε, add_pos_of_pos_of_nonneg t.2 ε.2⟩ x
        ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ))

/-- `M_R = ∫ S_R dm`. -/
def shortMass (d : ℕ) (s a : ℝ) (p : ℕ) (R : ℝ) : ℝ :=
  ∫ x, shortKernel d s a p R 0 x ∂torusHaar d

/-- the integrand of `M_p`. -/
def MpIntegrand (d : ℕ) (s : ℝ) (p : ℕ) (u : ℝ) : ℝ :=
  u ^ (((d : ℝ) - s) / 2 - 1) * (1 - Real.exp (-(1 / u))) ^ p

/-- `M_p = κ ∫₀^∞ u^{α/2-1} (1 - e^{-1/u})^p du`. -/
def Mp (d : ℕ) (s a : ℝ) (p : ℕ) : ℝ :=
  kappa d s a * ∫ u in Set.Ioi (0 : ℝ), MpIntegrand d s p u

/-- `K_R = g - S_R + M_R`, in its (everywhere convergent) heat form
`κ ∫ t^{α/2-1} (1 - w_R(t)) (p_t - 1) dt`. -/
def longKernel (d : ℕ) (s a : ℝ) (p : ℕ) (R : ℝ) (x : Torus d) : ℝ :=
  kappa d s a *
    ∫ t : Set.Ioi (0 : ℝ), (t : ℝ) ^ (((d : ℝ) - s) / 2 - 1) * (1 - wR p R t) *
      (heatKernel d t x - 1) ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ))

/-- Euclidean torus distance `r = dist(x, 0)`. -/
def torusDist {d : ℕ} (x : Torus d) : ℝ := Real.sqrt (∑ j, ‖x j‖ ^ 2)

/-- the covering map `ℝ^d → 𝕋^d`. -/
def liftTorus {d : ℕ} (y : Fin d → ℝ) : Torus d := fun j => ((y j : ℝ) : UnitAddCircle)

/-- `C^∞` on the torus, through the covering map. -/
def IsSmoothTorus {d : ℕ} (f : Torus d → ℝ) : Prop := ContDiff ℝ ∞ (f ∘ liftTorus)

/-- the profile `Φ_{R,s}`. -/
def profile (s : ℝ) (p : ℕ) (R t : ℝ) : ℝ :=
  if 0 < s then t ^ (-s) * min 1 ((R / t) ^ (2 * p)) else Real.log (1 + (R / t) ^ (2 * p))

end

end UniformLSI.Lib.PosSplit
