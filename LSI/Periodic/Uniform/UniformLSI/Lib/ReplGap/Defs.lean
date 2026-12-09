module

public import Mathlib
public import UniformLSI.Frozen.PairEnergy
public import UniformLSI.Frozen.GibbsWeight
public import UniformLSI.Frozen.GibbsLaw
public import UniformLSI.Lib.CondPI.Main

/-!
# Replacement dynamics: definitions

The gas with pair energy `λ g`, `λ = β/N`, and probability references `q_i`; the replacement
generator `L_J`, its energy `𝓔_J`, the one-site conditionals `ν_i`, the functions `r` and `η`,
the convolution operator `T`, and the sequential resampling operator.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ComplexOrder

namespace UniformLSI.Lib.ReplGap

open UniformLSI UniformLSI.Lib.CondPI

variable {d N : ℕ}

/-- `U_i^X(z) = λ ∑_{j ≠ i} g(z - x_j)`, `λ = β/N`. -/
noncomputable def sitePot (g : Torus d → ℝ) (β : ℝ) (X : Config d N) (i : Fin N) (z : Torus d) :
    ℝ :=
  β / N * ∑ j ∈ Finset.univ.erase i, g (z - X j)

/-- Proposal weight `q_i(z) e^{-U_i^X(z)}`. -/
noncomputable def siteWeight (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (X : Config d N) (i : Fin N) (z : Torus d) : ℝ :=
  q i z * Real.exp (-sitePot g β X i z)

/-- `L_J f(X) = ∑_i ∫ q_i(z) e^{-U_i^X(z)} [f(X^{i→z}) - f(X)] dm(z)`. -/
noncomputable def jumpGen (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (f : Config d N → ℝ) (X : Config d N) : ℝ :=
  ∑ i, ∫ z, siteWeight g β q X i z * (f (Function.update X i z) - f X) ∂torusHaar d

/-- The Gibbs law with pair energy `λ g` (same density as the frozen `gibbsLaw`, general `g`). -/
noncomputable def repLaw (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) :
    Measure (Config d N) :=
  (configHaar d N).withDensity fun X =>
    ENNReal.ofReal (gibbsWeight g β q X / ∫ Y, gibbsWeight g β q Y ∂configHaar d N)

/-- `𝓔_J(f) = -P(f L_J f)`. -/
noncomputable def jumpEnergy (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (f : Config d N → ℝ) : ℝ :=
  -∫ X, f X * jumpGen g β q f X ∂repLaw g β q

/-- `Z_i = ∫ q_i e^{-U_i} dm`. -/
noncomputable def siteZ (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (X : Config d N)
    (i : Fin N) : ℝ :=
  ∫ z, siteWeight g β q X i z ∂torusHaar d

/-- The Gibbs conditional `ν_i ∝ q_i e^{-U_i^X} m` (as `Lib.CondPI.condRef`). -/
noncomputable def siteCond (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (X : Config d N)
    (i : Fin N) : Measure (Config d 1) :=
  condRef (q i) (sitePot g β X i)

/-- `Var_{ν_i}(f)`: variance of `z ↦ f(X^{i→z})` under `ν_i`. -/
noncomputable def siteVar (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (f : Config d N → ℝ) (X : Config d N) (i : Fin N) : ℝ :=
  ∫ Y, (f (Function.update X i (Y 0)) -
      ∫ Y', f (Function.update X i (Y' 0)) ∂siteCond g β q X i) ^ 2 ∂siteCond g β q X i

/-- `Var_P(f)`. -/
noncomputable def varP (P : Measure (Config d N)) (f : Config d N → ℝ) : ℝ :=
  ∫ X, (f X - ∫ Y, f Y ∂P) ^ 2 ∂P

/-- `r(t) = ∫ (t g - 1 + e^{-t g}) dm`. -/
noncomputable def rfun (g : Torus d → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (t * g x - 1 + Real.exp (-(t * g x))) ∂torusHaar d

/-- `η(t) = r(t)/t` for `t > 0`, `η(0) = 0`. -/
noncomputable def etaFun (g : Torus d → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then rfun g t / t else 0

/-- Nonnegative Fourier coefficients. -/
def FourierNonneg (g : Torus d → ℝ) : Prop :=
  ∀ k : Fin d → ℤ, 0 ≤ UnitAddTorus.mFourierCoeff (fun x => (g x : ℂ)) k

/-- `T`: convolution by `1 - e^{-t g}`. -/
noncomputable def convOp (g : Torus d → ℝ) (t : ℝ) (F : Torus d → ℝ) (z : Torus d) : ℝ :=
  ∫ v, (1 - Real.exp (-(t * g (z - v)))) * F v ∂torusHaar d

/-- `F_i(z) = q_i(z) e^{-U_i(z)} [f(X^{i→z}) - f(X)]`. -/
noncomputable def incr (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (f : Config d N → ℝ) (X : Config d N) (i : Fin N) (z : Torus d) : ℝ :=
  siteWeight g β q X i z * (f (Function.update X i z) - f X)

/-- One-site resampling operator `(K_i h)(X) = ν_i[h(X^{i→·})]`. -/
noncomputable def siteOp (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (i : Fin N)
    (h : Config d N → ℝ) (X : Config d N) : ℝ :=
  (∫ z, siteWeight g β q X i z * h (Function.update X i z) ∂torusHaar d) / siteZ g β q X i

/-- Sequential resampling in label order: `K = K_0 K_1 ⋯ K_{N-1}`. -/
noncomputable def seqOp (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ)
    (h : Config d N → ℝ) : Config d N → ℝ :=
  (List.finRange N).foldr (fun i k => siteOp g β q i k) h

/-- `W_x(y) = λ ∑_{i<j} g(y_i - x_j)`. -/
noncomputable def crossW (g : Torus d → ℝ) (β : ℝ) (x y : Config d N) : ℝ :=
  β / N * ∑ i : Fin N, ∑ j : Fin N, if i < j then g (y i - x j) else 0

/-- The frozen law is `repLaw` at the frozen kernel. -/
theorem gibbsLaw_eq_repLaw (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (ε : ℝ≥0) (β : ℝ) (hβ : 0 ≤ β) (q : Fin N → Torus d → ℝ) (hqm : ∀ i, Measurable (q i))
    (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x) (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    gibbsLaw s a hd hs hsd ha ε β hβ q hqm hq0 hq1 =
      repLaw (kernel d s a hd hs hsd ha ε) β q := rfl

end UniformLSI.Lib.ReplGap
