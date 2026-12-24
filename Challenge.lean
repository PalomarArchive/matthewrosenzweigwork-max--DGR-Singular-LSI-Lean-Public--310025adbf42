module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Lean.Elab.Command
public import Lean.Meta.Basic

/-! The standalone statement closure of the sealed Riesz Poincaré release. Definitions are reproduced from the original source; only the named theorem proofs are omitted here. -/
@[expose] public section
set_option autoImplicit false

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- A labeled configuration of N particles on the d-dimensional torus, with each coordinate taken modulo one. -/
-- [TABLET NODE: Configuration]
abbrev Configuration (d N : ℕ) :=
-- BODY
  Fin N → UnitAddTorus (Fin d)
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The mean-field pair energy, counting each unordered pair once and dividing the kernel sum by N. -/
-- [TABLET NODE: PairEnergy]
noncomputable def PairEnergy {d N : ℕ} (g : UnitAddTorus (Fin d) → ℝ)
    (X : Configuration d N) : ℝ :=
-- BODY
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
    if i < j then g (X i - X j) else 0
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The product of the one-particle background density over all N labeled positions. -/
-- [TABLET NODE: ProductDensity]
noncomputable def ProductDensity {d N : ℕ} (q : UnitAddTorus (Fin d) → ℝ)
    (X : Configuration d N) : ℝ :=
-- BODY
  ∏ i : Fin N, q (X i)
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The unit-torus heat kernel represented by the real Fourier series over the integer lattice, with eigenvalues 4π² times the squared lattice norm. -/
-- [TABLET NODE: HeatKernel]
noncomputable def HeatKernel (d : ℕ) (t : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
-- BODY
  ∑' k : Fin d → ℤ,
    Real.exp (-4 * Real.pi ^ 2 * t * ∑ j, (k j : ℝ) ^ 2) *
      Real.cos (2 * Real.pi * ∑ j,
        (k j : ℝ) * (AddCircle.equivIco (1 : ℝ) 0 (x j) : ℝ))
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The Gamma-normalized periodic Riesz interaction obtained from the Mellin integral of the centered heat kernel, with coefficient a and time offset ε; its unregularized zero argument is assigned zero. The integral is the totalized Bochner integral. -/
-- [TABLET NODE: RieszKernel]
noncomputable def RieszKernel (d : ℕ) (s a ε : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
-- BODY
  if ε = 0 ∧ x = 0 then 0 else
    a / Real.Gamma (((d : ℝ) - s) / 2) *
      ∫ t in Set.Ioi (0 : ℝ),
        Real.rpow t (((d : ℝ) - s) / 2 - 1) * (HeatKernel d (t + ε) x - 1)
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The product background density multiplied by the exponential of minus β times the mean-field pair energy. -/
-- [TABLET NODE: GibbsWeight]
noncomputable def GibbsWeight {d N : ℕ} (g q : UnitAddTorus (Fin d) → ℝ)
    (β : ℝ) (X : Configuration d N) : ℝ :=
-- BODY
  Real.exp (-β * PairEnergy g X) * ProductDensity q X
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The measure whose density relative to the reference measure is the real weight divided by its integral, converted to ENNReal. The formula uses Lean’s totalized integral and division. -/
-- [TABLET NODE: NormalizedTilt]
noncomputable def NormalizedTilt {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (w : Ω → ℝ) : MeasureTheory.Measure Ω :=
-- BODY
  μ.withDensity (fun x => ENNReal.ofReal (w x / ∫ y, w y ∂μ))
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The canonical Gibbs law obtained by normalizing the Gibbs weight relative to configuration volume. -/
-- [TABLET NODE: CanonicalLaw]
noncomputable def CanonicalLaw {d N : ℕ} (g q : UnitAddTorus (Fin d) → ℝ)
    (β : ℝ) : MeasureTheory.Measure (Configuration d N) :=
-- BODY
  NormalizedTilt (MeasureTheory.volume : MeasureTheory.Measure (Configuration d N)) (GibbsWeight g q β)
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The canonical projection from Euclidean configuration coordinates to torus configurations by reducing each coordinate modulo one. -/
-- [TABLET NODE: ConfigurationLift]
def ConfigurationLift (d N : ℕ)
    (y : EuclideanSpace ℝ (Fin N × Fin d)) : Configuration d N :=
-- BODY
  fun i j => (y (i, j) : AddCircle (1 : ℝ))
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
open scoped ContDiff
/-- Functions on torus configurations whose Euclidean periodic lifts are infinitely differentiable. -/
-- [TABLET NODE: SmoothCore]
def SmoothCore (d N : ℕ) : Set (Configuration d N → ℝ) :=
-- BODY
  {f | ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N × Fin d) =>
    f (ConfigurationLift d N y))}
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The gradient of the periodic Euclidean lift, evaluated using representatives in [0,1), with its Euclidean coordinate norm. -/
-- [TABLET NODE: CoordinateGradient]
noncomputable def CoordinateGradient {d N : ℕ}
    (f : Configuration d N → ℝ) (X : Configuration d N) :
    EuclideanSpace ℝ (Fin N × Fin d) :=
-- BODY
  let y : EuclideanSpace ℝ (Fin N × Fin d) := WithLp.toLp 2
    (fun ij => (AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2) : ℝ))
  WithLp.toLp 2 (fun ij =>
    fderiv ℝ (fun z => f (ConfigurationLift d N z)) y
      (EuclideanSpace.single ij 1))
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
open MeasureTheory
/-- The convolution on the torus of the interaction and the prescribed background density, using Haar volume. -/
-- [TABLET NODE: BackgroundPotential]
noncomputable def BackgroundPotential {d : ℕ}
    (g r : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
-- BODY
  MeasureTheory.convolution r g (ContinuousLinearMap.mul ℝ ℝ) volume x
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
open MeasureTheory
/-- The integral of the background potential against its generating background density. -/
-- [TABLET NODE: BackgroundPairMean]
noncomputable def BackgroundPairMean {d : ℕ}
    (g r : UnitAddTorus (Fin d) → ℝ) : ℝ :=
-- BODY
  ∫ x, BackgroundPotential g r x * r x ∂volume
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal): the periodic projection `ℝ^d → 𝕋^d = ℝ^d/ℤ^d`, `x ↦ x mod ℤ^d`. -/
def torusProj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun j => ((x j : ℝ) : UnitAddCircle)

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (expanded form (3.6) of (3.5)–(3.7), main L1704–1745; the predecessor's
`ModulatedPotentialLawRewrite` form): the torus modulated law
`ℚ_{N,β}(μ) ∝ e^{-β(H_N - Σ_i (g*μ)(x_i) + N/2 ∫ μ (g*μ))} Π μ(x_i)`, `g = RieszKernel d s a 0`.
Agrees with (3.5)–(3.7) where `g*μ` and `∫ μ (g*μ)` are finite (source L1745). -/
noncomputable def TorusModulatedLaw {d N : ℕ} (μ : UnitAddTorus (Fin d) → ℝ) (s a β : ℝ) :
    Measure (Configuration d N) :=
  let g := RieszKernel d s a 0
  NormalizedTilt (volume : Measure (Configuration d N))
    (fun X => Real.exp (-β * (PairEnergy g X - (∑ i : Fin N, BackgroundPotential g μ (X i))
        + (N : ℝ) * (BackgroundPairMean g μ / 2))) * ProductDensity μ X)

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem cor_prescribed_torus_DRAFT (d : ℕ) (hd : 2 ≤ d) (s a B κ : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ m : UnitAddTorus (Fin d) → ℝ, Continuous m →
        ∫ x, Real.exp (m x) = 1 →
        ConvexOn ℝ Set.univ
          (fun x : EuclideanSpace ℝ (Fin d) => m (torusProj d x) + κ / 2 * ‖x‖ ^ 2) →
        let Q := TorusModulatedLaw (N := N) (fun x => Real.exp (m x)) s a β
        ∀ f ∈ SmoothCore d N,
          variance f Q ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂Q := by sorry

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal): the representative of `x ∈ 𝕋^d` in `[0,1)^d` (same convention as the
predecessor's `CoordinateGradient`). -/
noncomputable def torusRep (d : ℕ) (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => (AddCircle.equivIco (1 : ℝ) 0 (x j) : ℝ))

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem pr_tag_torus_DRAFT (d : ℕ) (hd : 2 ≤ d) (s a B c K : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → (∀ x, 0 ≤ q x) → ∫ x, q x = 1 →
      (∀ x, 0 ≤ RieszKernel d s a 0 x + c) →
      (∀ᵐ x, ∫ y, (RieszKernel d s a 0 (x - y) + c) * q y ≤ K) →
      let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
      let ν := (volume : Measure (UnitAddTorus (Fin d))).withDensity (fun x => ENNReal.ofReal (q x))
      (∀ i : Fin N,
        ENNReal.ofReal (Real.exp (-B * K * Real.exp (B * K))) • ν ≤ P.map (fun X => X i) ∧
        P.map (fun X => X i) ≤ ENNReal.ofReal (Real.exp (B * K)) • ν) ∧
      (∀ C : ℝ, 0 ≤ C →
        (∀ f ∈ SmoothCore d N, variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) →
        ∀ h : UnitAddTorus (Fin d) → ℝ, ContDiff ℝ ∞ (h ∘ torusProj d) →
          variance h ν ≤ Real.exp (B * K * (1 + Real.exp (B * K))) * C *
            ∫ x, ‖gradient (h ∘ torusProj d) (torusRep d x)‖ ^ 2 ∂ν) := by sorry

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem th_pi_DRAFT (d : ℕ) (hd : 2 ≤ d) (s a B κ : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ b : UnitAddTorus (Fin d) → ℝ, Continuous b →
        ∫ x, Real.exp (b x) = 1 →
        ConvexOn ℝ Set.univ
          (fun x : EuclideanSpace ℝ (Fin d) => b (torusProj d x) + κ / 2 * ‖x‖ ^ 2) →
        let P := CanonicalLaw (N := N) (RieszKernel d s a 0) (fun x => Real.exp (b x)) β
        ∀ f ∈ SmoothCore d N,
          variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P := by sorry

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem th_planar_DRAFT (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ)
    (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hqlo : 0 < qlo) :
    -- (1) one oriented coordinate and a finite positive measure `σ` on `𝕋`, `σ(𝕋) ≤ S`
    (∀ S : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → ∫ x, q x = 1 →
        (∀ᵐ x, qlo ≤ q x ∧ q x ≤ qhi) →
        ∀ (j : Fin d) (o : ℝ), (o = 1 ∨ o = -1) →
        ∀ σ : Measure UnitAddCircle, IsFiniteMeasure σ → (σ Set.univ).toReal ≤ S →
        (∀ᵐ y, ∀ φ : UnitAddCircle → ℝ, ContDiff ℝ ∞ (fun t : ℝ => φ (t : UnitAddCircle)) →
          (∀ t, 0 ≤ φ t) →
          -(∫ t, φ t ∂σ) ≤
            -o * ∫ t in (0 : ℝ)..1, Real.log (q (Function.update y j (t : UnitAddCircle))) *
              deriv (fun t : ℝ => φ (t : UnitAddCircle)) t) →
        let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
        ∀ f ∈ SmoothCore d N,
          variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) ∧
    -- (2) a modulus of continuity `ω` of `1/q` with `∫₀¹ w(r) r^{-1-s} dr < ∞`
    (∀ w : ℝ → ℝ, (∀ r, 0 ≤ w r) → MonotoneOn w (Set.Ici 0) →
      MeasureTheory.IntegrableOn (fun r => w r * r ^ (-1 - s)) (Set.Ioc 0 1) →
      ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → ∫ x, q x = 1 →
        (∀ᵐ x, qlo ≤ q x ∧ q x ≤ qhi) →
        (∀ x y : EuclideanSpace ℝ (Fin d),
          |1 / q (torusProj d x) - 1 / q (torusProj d y)| ≤ w ‖x - y‖) →
        let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
        ∀ f ∈ SmoothCore d N,
          variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) := by sorry

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

theorem thm_scoreextension_DRAFT (d : ℕ) (hd : 2 ≤ d) (s a B L κ α : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ),
        ∫ x, Real.exp (b x) = 1 →
        (∀ x, b x = b₁ x + b₂ x + b₃ x + c₀) →
        LipschitzWith L.toNNReal (b₁ ∘ torusProj d) →
        LipschitzWith L.toNNReal (b₂ ∘ torusProj d) →
        LipschitzWith L.toNNReal (b₃ ∘ torusProj d) →
        -- `Δ b₁ ≥ -κ` in distributions (tested on the periodic lift)
        (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∀ x, 0 ≤ φ x) →
          -κ * ∫ x, φ x ≤ ∫ x, b₁ (torusProj d x) *
            ∑ k, fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single k 1)) x
              (EuclideanSpace.single k 1)) →
        -- `D² b₂ ≤ κ I` in distributions (tested on the periodic lift, every direction)
        (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∀ x, 0 ≤ φ x) → ∀ ξ : EuclideanSpace ℝ (Fin d),
          ∫ x, b₂ (torusProj d x) * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ
            ≤ κ * ‖ξ‖ ^ 2 * ∫ x, φ x) →
        -- third term: `b₃ = 0`, or the `α` alternative
        (b₃ = 0 ∨
          (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ (b₃ ∘ torusProj d) ∧
              ∀ x y, ‖fderiv ℝ (b₃ ∘ torusProj d) x - fderiv ℝ (b₃ ∘ torusProj d) y‖
                ≤ L * ‖x - y‖ ^ α))) →
        let P := CanonicalLaw (N := N) (RieszKernel d s a 0) (fun x => Real.exp (b x)) β
        ∀ f ∈ SmoothCore d N,
          variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P := by sorry

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal, main L1700–1702): the empirical measure `μ_N = N⁻¹ Σ_i δ_{x_i}` on `𝕋^d`. -/
noncomputable def torusEmpirical {d N : ℕ} (X : Configuration d N) :
    Measure (UnitAddTorus (Fin d)) :=
  ((N : ENNReal)⁻¹) • ∑ i : Fin N, Measure.dirac (X i)

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal): `∬_{x≠y} g(x-y) dρ(x) dσ(y)`. -/
noncomputable def torusOffDiagPairing {d : ℕ} (g : UnitAddTorus (Fin d) → ℝ)
    (ρ σ : Measure (UnitAddTorus (Fin d))) : ℝ :=
  ∫ p in {p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) | p.1 ≠ p.2}, g (p.1 - p.2) ∂(ρ.prod σ)

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- NEW (literal (3.5), main L1704–1707): `F_N(X,μ) = ½ ∬_{x≠y} g(x-y) d(μ_N-μ)^{⊗2}`, the
signed product expanded bilinearly into its four positive-measure pieces; `μ` is the density
of the prescribed measure w.r.t. Haar measure, `g = RieszKernel d s a 0`. -/
noncomputable def TorusModulatedEnergy {d N : ℕ} (μ : UnitAddTorus (Fin d) → ℝ) (s a : ℝ)
    (X : Configuration d N) : ℝ :=
  let g := RieszKernel d s a 0
  let μN := torusEmpirical X
  let ν := (volume : Measure (UnitAddTorus (Fin d))).withDensity (fun x => ENNReal.ofReal (μ x))
  (1 / 2) * (torusOffDiagPairing g μN μN - torusOffDiagPairing g μN ν
    - torusOffDiagPairing g ν μN + torusOffDiagPairing g ν ν)

end RieszPoincareDraft
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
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
end

section
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincareDraft

/-- Agreement of the expanded (3.6) and literal (3.5)–(3.7) modulated laws on `𝕋^d`, under the
hypotheses of Corollary 3.2(1) (main L1770), for every `N ≥ 2` and finite `β ≥ 0`. -/
theorem torusModulatedLaw_agree_DRAFT (d : ℕ) (hd : 2 ≤ d) (s a κ : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
    ∀ m : UnitAddTorus (Fin d) → ℝ, Continuous m →
      ∫ x, Real.exp (m x) = 1 →
      ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin d) => m (torusProj d x) + κ / 2 * ‖x‖ ^ 2) →
      TorusModulatedLaw (N := N) (fun x => Real.exp (m x)) s a β =
        TorusLiteralModulatedLaw (N := N) (fun x => Real.exp (m x)) s a β := by sorry

end RieszPoincareDraft
end

