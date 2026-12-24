module

public import Mathlib
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Frozen.PairEnergy
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Lib.Reveal.Defs
public import UniformLSI.Lib.Port.FourierUniqueness
public import UniformLSI.Lib.Core.PairMeasure

/-!
# Definitions for the small integrated strength theorem

`a₁`, `hFun`, `aH`, `convH`, the pinned law, `PairUpper`, `siteFun`
Namespace `UniformLSI.Lib.SmallStrength`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace UniformLSI.Lib.SmallStrength

open UniformLSI UniformLSI.Lib.Reveal

noncomputable section

variable {d : ℕ}

/-- `a₁ = ∫ v dm`. -/
def a₁ (v : Torus d → ℝ) : ℝ := ∫ x, v x ∂torusHaar d
/-- `h = 1 - e^{-v}`. -/
def hFun (v : Torus d → ℝ) (x : Torus d) : ℝ := 1 - Real.exp (-v x)
/-- `a_h = ∫ h dm`. -/
def aH (v : Torus d → ℝ) : ℝ := ∫ x, hFun v x ∂torusHaar d
/-- `(h*h)(x) = ∫ h(u) h(x-u) dm(u)`. -/
def convH (v : Torus d → ℝ) (x : Torus d) : ℝ := ∫ u, hFun v u * hFun v (x - u) ∂torusHaar d

def pinEnergy {k J : ℕ} (v : Torus d → ℝ) (γ : Fin J → ℝ) (pin : Fin J → Torus d)
    (X : Config d k) : ℝ := ∑ i, ∑ l, γ l * v (X i - pin l)

def pinnedWeight {k J : ℕ} (v : Torus d → ℝ) (γ : Fin J → ℝ) (pin : Fin J → Torus d)
    (q : Fin k → Torus d → ℝ) (X : Config d k) : ℝ :=
  Real.exp (-(pairEnergy v X + pinEnergy v γ pin X)) * ∏ i, q i (X i)

def pinnedMeasure {k J : ℕ} (v : Torus d → ℝ) (γ : Fin J → ℝ) (pin : Fin J → Torus d)
    (q : Fin k → Torus d → ℝ) : Measure (Config d k) :=
  (configHaar d k).withDensity fun X => ENNReal.ofReal (pinnedWeight v γ pin q X)

def pinnedLaw {k J : ℕ} (v : Torus d → ℝ) (γ : Fin J → ℝ) (pin : Fin J → Torus d)
    (q : Fin k → Torus d → ℝ) : Measure (Config d k) :=
  (pinnedMeasure v γ pin q Set.univ)⁻¹ • pinnedMeasure v γ pin q

def PairUpper {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] (δ : ℝ)
    (P : Measure (∀ i, X i)) : Prop :=
  ∀ i j : Fin k, i ≠ j →
    P.map (fun x => (x i, x j)) ≤
      ENNReal.ofReal (1 + δ) • (P.map fun x => x i).prod (P.map fun x => x j)

/-- test function in the covariance step -/
def siteFun {n : ℕ} (v : Torus d → ℝ) (x : Torus d) (Z : Config d n) : ℝ :=
  Real.exp (-∑ i, v (x - Z i))

end

end UniformLSI.Lib.SmallStrength
