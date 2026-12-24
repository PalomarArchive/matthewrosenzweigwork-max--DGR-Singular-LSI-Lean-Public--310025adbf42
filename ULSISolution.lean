module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import UniformLSI.Frozen.EntropyExtFormulaNonneg
public import UniformLSI.Frozen.GibbsLawCollisionValue
public import UniformLSI.Frozen.GibbsLawWellDefined
public import UniformLSI.Frozen.GradientFormClosableAndCore
public import UniformLSI.Frozen.HeatKernelFourierCoeff
public import UniformLSI.Frozen.HeatKernelSummable
public import UniformLSI.Frozen.KernelCharacterization
public import UniformLSI.Frozen.KernelIntegrandIntegrable
public import UniformLSI.Frozen.LabeledGradientCoverProj
public import UniformLSI.Frozen.SmoothMemSmoothGraph
public import UniformLSI.Frozen.UniformLabeledInequalities

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace PalomarUniformLSI

/-- The unit flat torus `𝕋^d = ℝ^d / ℤ^d`. -/
abbrev Torus (d : ℕ) : Type := UnitAddTorus (Fin d)

/-- Labeled configurations `X = (x_1, …, x_N) ∈ (𝕋^d)^N`. -/
abbrev Config (d N : ℕ) : Type := Fin N → Torus d

/-- Universal-cover coordinates `(ℝ^d)^N`, indexed by (label, coordinate). -/
abbrev Cover (d N : ℕ) : Type := EuclideanSpace ℝ (Fin N × Fin d)

/-- Covering map `(ℝ^d)^N → (𝕋^d)^N`. -/
noncomputable def coverProj {d N : ℕ} (y : Cover d N) : Config d N :=
  fun i j => ((y (i, j) : ℝ) : UnitAddCircle)

/-- Smooth labeled tests: `f` is `C^∞` through the covering map. -/
def IsSmoothTest {d N : ℕ} (f : Config d N → ℝ) : Prop :=
  ContDiff ℝ ∞ (f ∘ coverProj)

/-- The representative of `X` in `[0,1)^{Nd}`. -/
noncomputable def coverRep {d N : ℕ} (X : Config d N) : Cover d N :=
  WithLp.toLp 2 fun ij : Fin N × Fin d =>
    ((AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2) : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)

/-- Full labeled ordinary gradient `(∇_1 f, …, ∇_N f)(X) ∈ ℝ^{Nd}` of a smooth labeled test. -/
noncomputable def labeledGradient {d N : ℕ} (f : Config d N → ℝ) (_hf : IsSmoothTest f)
    (X : Config d N) : Cover d N :=
  gradient (f ∘ coverProj) (coverRep X)

/-- The collision set `{X : x_i = x_j for some i ≠ j}`. -/
def collisionSet (d N : ℕ) : Set (Config d N) :=
  {X | ∃ i j : Fin N, i ≠ j ∧ X i = X j}

/-- Graph of smooth labeled tests supported away from every collision. -/
def collisionFreeGraph {d N : ℕ} (P : Measure (Config d N)) :
    Set (Lp ℝ 2 P × Lp (Cover d N) 2 P) :=
  {p | ∃ (f : Config d N → ℝ) (hs : IsSmoothTest f) (hf : MemLp f 2 P)
    (hg : MemLp (labeledGradient f hs) 2 P), Disjoint (tsupport f) (collisionSet d N) ∧
      p = (hf.toLp f, hg.toLp (labeledGradient f hs))}

/-- `m`: Haar probability on `𝕋^d` (product of the normalized Haar measures of the circles). -/
noncomputable def torusHaar (d : ℕ) : Measure (Torus d) :=
  Measure.pi fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- `m^{⊗N}` on labeled configurations. -/
noncomputable def configHaar (d N : ℕ) : Measure (Config d N) :=
  Measure.pi fun _ : Fin N => torusHaar d

/-- For a probability measure `μ` and measurable `F ≥ 0`,
`Ent_μ(F) = μ(F log F) - μ(F) log μ(F)`, extended to `[0, ∞]`: the value is
`+∞` exactly when `F log F` is not `μ`-integrable. Source domain only (probability `μ` by
instance, `F ≥ 0` by type, measurability by proof argument); `entropyExt_formula_nonneg` shows
that `F ∈ L¹` in the finite branch and that `ENNReal.ofReal` does not truncate. -/
noncomputable def entropyExt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ≥0) (_hFm : AEMeasurable F μ) : ℝ≥0∞ :=
  open Classical in
  if Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ then
    ENNReal.ofReal (∫ x, (F x : ℝ) * Real.log (F x) ∂μ -
      (∫ x, (F x : ℝ) ∂μ) * Real.log (∫ x, (F x : ℝ) ∂μ))
  else ⊤

/-- `|k|²` for a frequency `k ∈ ℤ^d`. -/
def freqSq {d : ℕ} (k : Fin d → ℤ) : ℝ := ∑ j, ((k j : ℤ) : ℝ) ^ 2

/-- Heat kernel `p_t` of `e^{tΔ}` on `𝕋^d` for `t > 0`:
`p_t(x) = ∑_k e^{-4π²|k|²t} e^{2πi k·x}` (real part; the series is real by symmetry). -/
noncomputable def heatKernel (d : ℕ) (t : Set.Ioi (0 : ℝ)) (x : Torus d) : ℝ :=
  ∑' k : Fin d → ℤ,
    Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (t : ℝ))) * (UnitAddTorus.mFourier k x).re

/-- `g_ε = e^{εΔ} g_{d,s}` (`d ≥ 2`, `0 ≤ s < d`, `a > 0`, `ε ≥ 0`) for the periodic kernel with
`ĝ(0) = 0`, `ĝ(k) = a(2π|k|)^{s-d}`, through the heat representation (2.1):
`g_ε(x) = a/Γ(α/2) ∫₀^∞ t^{α/2-1} (p_{t+ε}(x) - 1) dt`, `α = d - s`; the time integral runs over
the subtype `(0, ∞)` so that the heat time `t + ε` carries its positivity proof.
At the single point `ε = 0, x = 0` the source value is `+∞`; the real value `0` there is the
convention, and `gibbsLaw_collision_value` proves the law does not depend on it.
Characterized by `kernel_characterization`. -/
noncomputable def kernel (d : ℕ) (s a : ℝ) (_hd : 2 ≤ d) (_hs : 0 ≤ s) (_hsd : s < d)
    (_ha : 0 < a) (ε : ℝ≥0) (x : Torus d) : ℝ :=
  if ε = 0 ∧ x = 0 then 0 else
    a / Real.Gamma (((d : ℝ) - s) / 2) *
      ∫ t : Set.Ioi (0 : ℝ), (t : ℝ) ^ (((d : ℝ) - s) / 2 - 1) *
        (heatKernel d ⟨(t : ℝ) + ε, add_pos_of_pos_of_nonneg t.2 ε.2⟩ x - 1)
        ∂(volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ))

/-- `∑_{i<j} g(x_i - x_j)`. -/
noncomputable def pairEnergy {d N : ℕ} (g : Torus d → ℝ) (X : Config d N) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then g (X i - X j) else 0

/-- Unnormalized density of (1.2) with respect to `m^{⊗N}`:
`exp[-(β/N) ∑_{i<j} g(x_i - x_j)] ∏_i q_i(x_i)`. -/
noncomputable def gibbsWeight {d N : ℕ} (g : Torus d → ℝ) (β : ℝ)
    (q : Fin N → Torus d → ℝ) (X : Config d N) : ℝ :=
  Real.exp (-(β / N) * pairEnergy g X) * ∏ i, q i (X i)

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

/-- Graph `{(f, ∇f)}` of smooth labeled tests in `L²(P) × L²(P; ℝ^{Nd})`. -/
def smoothGraph {d N : ℕ} (P : Measure (Config d N)) :
    Set (Lp ℝ 2 P × Lp (Cover d N) 2 P) :=
  {p | ∃ (f : Config d N → ℝ) (hs : IsSmoothTest f) (hf : MemLp f 2 P)
    (hg : MemLp (labeledGradient f hs) 2 P), p = (hf.toLp f, hg.toLp (labeledGradient f hs))}

/-- Closure of the smooth gradient graph in the graph norm `(P(f²) + E_P(f))^{1/2}`. -/
def gradientGraphClosure {d N : ℕ} (P : Measure (Config d N)) :
    Set (Lp ℝ 2 P × Lp (Cover d N) 2 P) :=
  closure (smoothGraph P)

/-- Entropy on its domain: if `F log F ∈ L¹` then `F ∈ L¹` and the formula is nonnegative
(Jensen for `x log x`), so the `ofReal` in `entropyExt` never truncates. -/
theorem entropyExt_formula_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ≥0) (hFm : AEMeasurable F μ)
    (hFlog : Integrable (fun x => (F x : ℝ) * Real.log (F x)) μ) :
    Integrable (fun x => (F x : ℝ)) μ ∧
    0 ≤ ∫ x, (F x : ℝ) * Real.log (F x) ∂μ -
      (∫ x, (F x : ℝ) ∂μ) * Real.log (∫ x, (F x : ℝ) ∂μ) :=
  by exact UniformLSI.entropyExt_formula_nonneg μ F hFm hFlog

/-- The law does not depend on the kernel's value at the collision point `0`: it is
the normalized Gibbs measure of any `g'` agreeing with `g_ε` off `0`. -/
theorem gibbsLaw_collision_value {d N : ℕ} (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) (β : ℝ) (hβ : 0 ≤ β) (q : Fin N → Torus d → ℝ)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) (g' : Torus d → ℝ)
    (hg' : ∀ x, x ≠ 0 → g' x = kernel d s a hd hs hsd ha ε x) :
    gibbsLaw s a hd hs hsd ha ε β hβ q hqm hq0 hq1 =
      (configHaar d N).withDensity fun X =>
        ENNReal.ofReal (gibbsWeight g' β q X / ∫ Y, gibbsWeight g' β q Y ∂configHaar d N) :=
  by exact UniformLSI.gibbsLaw_collision_value s a hd hs hsd ha ε β hβ q hqm hq0 hq1 g' hg'

/-- Well-definedness of (1.2) on its whole domain: the weight is integrable, `0 < Z`, and `P` is
a probability measure. -/
theorem gibbsLaw_wellDefined {d N : ℕ} (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) (β : ℝ) (hβ : 0 ≤ β) (q : Fin N → Torus d → ℝ)
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i, ∀ᵐ x ∂torusHaar d, 0 ≤ q i x)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    Integrable (gibbsWeight (kernel d s a hd hs hsd ha ε) β q) (configHaar d N) ∧
    0 < ∫ X, gibbsWeight (kernel d s a hd hs hsd ha ε) β q X ∂configHaar d N ∧
    IsProbabilityMeasure (gibbsLaw s a hd hs hsd ha ε β hβ q hqm hq0 hq1) :=
  by exact UniformLSI.gibbsLaw_wellDefined s a hd hs hsd ha ε β hβ q hqm hq0 hq1

/-- For fixed parameters, the ordinary gradient form is closable (the closed graph is the
graph of a function), and smooth tests supported away from every collision form a core. -/
theorem gradientForm_closable_and_core (d : ℕ) (hd : 2 ≤ d) (s a qlo qhi : ℝ)
    (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (ha : 0 < a) (hqlo : 0 < qlo) (hqhi : qlo ≤ qhi)
    (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ≥0)
    (q : Fin N → Torus d → ℝ) (hqm : ∀ i, Measurable (q i))
    (hqb : ∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    let P := gibbsLaw s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha ε β hβ q hqm
      (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1
    (∀ (f : Lp ℝ 2 P) (v w : Lp (Cover d N) 2 P),
      (f, v) ∈ gradientGraphClosure P → (f, w) ∈ gradientGraphClosure P → v = w) ∧
    closure (collisionFreeGraph P) = gradientGraphClosure P :=
  by exact UniformLSI.gradientForm_closable_and_core d hd s a qlo qhi hs hsd ha hqlo hqhi N hN β hβ ε q hqm hqb hq1

/-- Heat kernel: Fourier coefficients `e^{-4π²|k|²t}` (the defining property of `e^{tΔ}`). -/
theorem heatKernel_fourierCoeff (d : ℕ) (t : Set.Ioi (0 : ℝ)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => (heatKernel d t x : ℂ)) k =
      (Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (t : ℝ))) : ℂ) :=
  by exact UniformLSI.heatKernel_fourierCoeff d t k

/-- The heat series converges at every point (the `tsum` fallback is inactive). -/
theorem heatKernel_summable (d : ℕ) (t : Set.Ioi (0 : ℝ)) (x : Torus d) :
    Summable fun k : Fin d → ℤ =>
      Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (t : ℝ))) * (UnitAddTorus.mFourier k x).re :=
  by exact UniformLSI.heatKernel_summable d t x

/-- Exact source characterization of `g_ε` (`g_ε = e^{εΔ} g`):
integrable on `(𝕋^d, m)`, Fourier coefficients `0` at `k = 0` and
`a (2π|k|)^{s-d} e^{-4π²|k|²ε}` otherwise, and these determine it up to `m`-null sets. -/
theorem kernel_characterization (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) :
    Integrable (kernel d s a hd hs hsd ha ε) (torusHaar d) ∧
    (∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (fun x => (kernel d s a hd hs hsd ha ε x : ℂ)) k =
        if k = 0 then 0 else
          ((a * (2 * Real.pi * Real.sqrt (freqSq k)) ^ (s - d) *
            Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (ε : ℝ))) : ℝ) : ℂ)) ∧
    (∀ h : Torus d → ℝ, Integrable h (torusHaar d) →
      (∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff (fun x => (h x : ℂ)) k =
        UnitAddTorus.mFourierCoeff (fun x => (kernel d s a hd hs hsd ha ε x : ℂ)) k) →
      h =ᵐ[torusHaar d] kernel d s a hd hs hsd ha ε) :=
  by exact UniformLSI.kernel_characterization d s a hd hs hsd ha ε

/-- Off the exceptional collision point, the time integrand of (2.1) is integrable (the Bochner
fallback is inactive pointwise). -/
theorem kernel_integrand_integrable (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) (x : Torus d) (hx : ε ≠ 0 ∨ x ≠ 0) :
    Integrable (fun t : Set.Ioi (0 : ℝ) => (t : ℝ) ^ (((d : ℝ) - s) / 2 - 1) *
        (heatKernel d ⟨(t : ℝ) + ε, add_pos_of_pos_of_nonneg t.2 ε.2⟩ x - 1))
      (volume.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)) :=
  by exact UniformLSI.kernel_integrand_integrable d s a hd hs hsd ha ε x hx

/-- The labeled gradient does not depend on the chosen lift: at every point of the cover it is
the Euclidean gradient of the lifted test. -/
theorem labeledGradient_coverProj {d N : ℕ} (f : Config d N → ℝ) (hf : IsSmoothTest f)
    (y : Cover d N) :
    labeledGradient f hf (coverProj y) = gradient (f ∘ coverProj) y :=
  by exact UniformLSI.labeledGradient_coverProj f hf y

/-- Non-vacuity: every smooth labeled test lies in the smooth graph for every finite law; the
`MemLp` side conditions in `smoothGraph` do not shrink the test class. -/
theorem smooth_mem_smoothGraph (d N : ℕ) (P : Measure (Config d N)) [IsFiniteMeasure P]
    (f : Config d N → ℝ) (hf : IsSmoothTest f) :
    ∃ (h1 : MemLp f 2 P) (h2 : MemLp (labeledGradient f hf) 2 P),
      (h1.toLp f, h2.toLp (labeledGradient f hf)) ∈ smoothGraph P :=
  by exact UniformLSI.smooth_mem_smoothGraph d N P f hf

/-- **Uniform labeled inequalities.** For `d ≥ 2`, `0 ≤ s ≤ d - 2`, `a > 0`, `B < ∞` and
`0 < q₋ ≤ 1 ≤ q₊ < ∞` there are finite `C, C_P` depending only on these data such that for
every `N ≥ 2`, `β ∈ [0, B]`, `ε ≥ 0` (as `ε : ℝ≥0`) and measurable probability densities
`q₋ ≤ q_i ≤ q₊`, the law (1.2) is a probability measure and satisfies `Ent_P(f²) ≤ C 𝓔_P(f)`
and `Var_P(f) ≤ C_P 𝓔_P(f)` for every labeled test in the closure of smooth functions in the
graph norm. -/
theorem uniform_labeled_inequalities (d : ℕ) (hd : 2 ≤ d) (s a B qlo qhi : ℝ)
    (hs : 0 ≤ s) (hsd : s ≤ (d : ℝ) - 2) (ha : 0 < a)
    (hqlo : 0 < qlo) (hqlo1 : qlo ≤ 1) (hqhi : 1 ≤ qhi) :
    ∃ C CP : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, ∀ hβ : 0 ≤ β, β ≤ B → ∀ ε : ℝ≥0,
      ∀ q : Fin N → Torus d → ℝ, ∀ hqm : (∀ i, Measurable (q i)),
        ∀ hqb : (∀ i, ∀ᵐ x ∂torusHaar d, qlo ≤ q i x ∧ q i x ≤ qhi),
        ∀ hq1 : (∀ i, ∫ x, q i x ∂torusHaar d = 1),
        let P := gibbsLaw s a hd hs (hsd.trans_lt (sub_lt_self (d : ℝ) two_pos)) ha ε β hβ q
          hqm (fun i => (hqb i).mono fun _ hx => hqlo.le.trans hx.1) hq1
        ∃ _ : IsProbabilityMeasure P,
        ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P),
          (f, v) ∈ gradientGraphClosure P →
          entropyExt P (fun X => ‖f X‖₊ ^ 2)
              ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
            ENNReal.ofReal (C * ‖v‖ ^ 2) ∧
          variance (fun X => f X) P ≤ CP * ‖v‖ ^ 2 :=
  by exact UniformLSI.uniform_labeled_inequalities d hd s a B qlo qhi hs hsd ha hqlo hqlo1 hqhi

end PalomarUniformLSI

end
