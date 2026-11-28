import RieszPoincare.Providers.WholeMain.Interfaces

set_option autoImplicit false

/-!
# Interfaces for the `cor:Rperturb` chain (§4.6 `sec:Rperturb`)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`.
Statement of `cor:Rperturb` L191–L197; §4.6 `sec:Rperturb` L3392–L3664.  Graph:
`depgraph/DEPGRAPH.md`, nodes `cor:Rperturb`, `cor:Rperturb#*`.

Every `…Stmt` below is a `Prop` (not a theorem): one per substantive open node of the chain.
`Assembly.lean` proves the frozen `cor:Rperturb` type from these `Prop`s.

Structure (source L3651–L3664): the smooth-background extension
(`cor:Rperturb#smooth-background-extension`) is the abstract contradiction argument of
`sec:closeeu` (L3332–L3368) run for `V = V₀ − b` with the inputs replaced as listed in
L3399–L3655; the corollary then follows by mollifying `V₀` and `b`
(`cor:Rperturb#mollification-closure`, L3655–L3664).

Reduction to `th:whole` was checked and is NOT available: `−w` has no upper Hessian bound when
`α < 1` (so `V₀ − w` is outside the `th:whole` class), and a Holley–Stroock comparison with a
smoothed `w` costs `exp(osc ∑ᵢ (w − w_ε)(xᵢ))`, which grows with `N`.

Carriers are those of `WholeMain.Interfaces` (`wholeLaw`, `NormalizedTestSeq`, `testMeasure`,
`bulkGood`, `logMax`, `inBox`, `fixedScaleEvent`, `mesoEvent`, `microEvent`, `SymmetricTest`).
The source writes the perturbation `w` in the statement and `b` in §4.6 (graph NOTE).
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.Rperturb

open RieszPoincare.Providers.EuclidBulk
open RieszPoincare.Providers.WholeMain
open RieszPoincare.WholeTail

variable {d : ℕ}

/-! ### Carriers -/

/-- The parameter range of `cor:Rperturb` (L191–L195 with `th:whole` L178–L184):
`th:whole`'s range together with `L ≥ 0`, `0 ≤ α ≤ 1`, `s + 1 − α < d`. -/
def RperturbParams (d : ℕ) (s b lam Lam C₀ L α : ℝ) : Prop :=
  WholeParams d s b lam Lam C₀ ∧ 0 ≤ L ∧ 0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < d

/-- A smooth background `b` (L3394–L3397, "work first with smooth `b`" L3401):
`‖∇b‖_∞ ≤ L` (here `‖Db(x)‖ = |∇b(x)|`) and, if `α > 0`, `|∇b(x) − ∇b(y)| ≤ L|x−y|^α` for
`|x − y| < 1`. -/
def SmoothBackground (d : ℕ) (L α : ℝ) (w : OneParticle d → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ (∀ x, ‖fderiv ℝ w x‖ ≤ L) ∧
    (0 < α → ∀ x y : OneParticle d, dist x y < 1 →
      ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ L * ‖x - y‖ ^ α)

/-- The smooth perturbed wells of §4.6 (L3394, L3401): `V = V₀ − b` with `V₀` a smooth centred
well of the `th:whole` class (`SmoothWellClass`, constants `λ, Λ, C₀`) and `b` a smooth
background with constants `L, α`. -/
def PerturbedClass (d : ℕ) (lam Lam C₀ L α : ℝ) (V : OneParticle d → ℝ) : Prop :=
  ∃ V₀ w : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V₀ ∧ SmoothBackground d L α w ∧
    V = fun x => V₀ x - w x

/-- `PerturbedClass` with the normalization `V₀(0) = b(0) = 0` (L3532). -/
def PerturbedNormClass (d : ℕ) (lam Lam C₀ L α : ℝ) (V : OneParticle d → ℝ) : Prop :=
  ∃ V₀ w : OneParticle d → ℝ, SmoothWellClass d lam Lam C₀ V₀ ∧ V₀ 0 = 0 ∧
    SmoothBackground d L α w ∧ w 0 = 0 ∧ V = fun x => V₀ x - w x

/-- The wells of `eq:Rmeso` for `V = V₀ − b` (L3602–L3649, graph node
`cor:Rperturb#local-background-terms`): `V₀` in the standing class `RlocalWell` of
`sec:Rlocal` (L2906–L2909) and `b` a smooth background. -/
def PerturbedLocalWell (d : ℕ) (Lam L α : ℝ) (V : OneParticle d → ℝ) : Prop :=
  ∃ V₀ w : OneParticle d → ℝ, RlocalWell d Lam V₀ ∧ SmoothBackground d L α w ∧
    V = fun x => V₀ x - w x

/-- Smooth wells with the linear gradient bound `|∇V(x)| ≤ Λ⟨x⟩` only (the hypothesis of the
microscopic comparison as used in §4.6, L3651–L3652). -/
def GradGrowthWell (d : ℕ) (Lam : ℝ) (V : OneParticle d → ℝ) : Prop :=
  ContDiff ℝ ∞ V ∧ ∀ x, ‖gradient V x‖ ≤ Lam * bracket x

/-- The smooth-background inequality with constant `C` over the normalized class. -/
def PerturbedIneq (d : ℕ) (s b B lam Lam C₀ L α C : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, PerturbedNormClass d lam Lam C₀ L α V →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    LawVariance (wholeLaw d N s b β V) f ≤ C * PhysicalEnergy (wholeLaw d N s b β V) f

/-! ### The frozen target as a `Prop` -/

/-- The frozen `cor_Rperturb_DRAFT` type (binders script-copied verbatim, universally
quantified). -/
def CorRperturbStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (s bds B lam Lam C0 L α : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC0 : 0 ≤ C0) (hL : 0 ≤ L)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hsα : s + 1 - α < (d : ℝ)),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ V₀ w : OneParticle d → ℝ, LocallyLipschitz V₀ →
      ∀ x₀ : OneParticle d,
        (∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
          ∀ ξ : OneParticle d,
          ∫ x, V₀ x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) →
        (∀ᵐ x, lam * ‖x - x₀‖ ^ 2 - C0 ≤ inner ℝ (x - x₀) (gradient V₀ x)) →
        LipschitzWith L.toNNReal w →
        (0 < α → Differentiable ℝ w ∧
          ∀ x y, dist x y < 1 → ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ L * ‖x - y‖ ^ α) →
        let P := GibbsLaw (N := N) (ReferenceLaw (fun x => V₀ x - w x) (fun _ => 1))
          s (s * bds * β) 0
        ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f

/-! ### Nodes -/

/-- **`cor:Rperturb#smooth-background-extension`** (L3651–L3655): the labeled inequality for
smooth perturbed wells `V = V₀ − b`, with `C` depending only on `d,s,b,B,λ,Λ,C₀,L,α`.
(Derived in `Assembly.lean` from the parts below; recorded here as the node statement.) -/
def SmoothBackgroundExtensionStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ L α : ℝ), RperturbParams d s b lam Lam C₀ L α →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, PerturbedClass d lam Lam C₀ L α V →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    LawVariance (wholeLaw d N s b β V) f ≤ C * PhysicalEnergy (wholeLaw d N s b β V) f

/-- **`cor:Rperturb#mollification-closure`** (L3655–L3664): the smooth-background extension
passes to locally Lipschitz `V₀` (weak Hessian bound, radial bound about `x₀`) and Lipschitz
`w` (Hölder gradient if `α > 0`) by convolution, dominated convergence and closure. -/
def MollificationClosureStmt : Prop :=
  SmoothBackgroundExtensionStmt → CorRperturbStmt

/-- Input (i) of `cor:Rperturb#smooth-background-extension` (L3651–L3655 with
`sec:closeeu#failing-test-reduction` L3332–L3343, `pr:euclidean-bulk#well-reference-hypotheses`
through `cor:Rperturb#perturbed-well-bounds` L3653–L3654): for caps above the bulk thresholds,
if the smooth-background inequality fails for every constant, there are `N k → ∞`,
`β_k ∈ [0,B]`, normalized smooth perturbed wells and symmetric nonnegative smooth compact tests
with `E[f²] = 1`, `ℰ(f) → 0` and `E[f² 1_{G_N}] → 0`. -/
def PFailingTestReductionStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ L α : ℝ), RperturbParams d s b lam Lam C₀ L α →
  ∃ K₀ : ℝ, ∃ M₀ : ℕ, ∀ K : ℝ, K₀ ≤ K → ∀ M : ℕ, M₀ ≤ M →
    (¬ ∃ C : ℝ, 0 ≤ C ∧ PerturbedIneq d s b B lam Lam C₀ L α C) →
    ∃ (N : ℕ → ℕ) (βs : ℕ → ℝ) (Vs : ℕ → OneParticle d → ℝ)
      (g : ∀ k, ParticleConfig d (N k) → ℝ),
      NormalizedTestSeq d s b B N βs Vs g ∧
      (∀ k, PerturbedNormClass d lam Lam C₀ L α (Vs k)) ∧
      (∀ k, SymmetricTest (g k) ∧ ∀ X, 0 ≤ g k X) ∧
      Tendsto (fun k => testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)
        (bulkGood d s K (wholeU d s) M (N k))) atTop (𝓝 0)

/-- Input (ii) of `cor:Rperturb#smooth-background-extension`: **`cor:Rperturb#confining-estimate`**
(L3424–L3490) in the form consumed by `sec:closeeu` (L3351–L3356): with some `a > 0`,
`ν_N(A > T) ≤ C/T` for large `N`, and `ν_N((Ω_N^N)^c) → 0`, for perturbed wells. -/
def PConfinementTailStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ L α : ℝ), RperturbParams d s b lam Lam C₀ L α →
  ∃ a C : ℝ, 0 < a ∧
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (Vs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    NormalizedTestSeq d s b B N βs Vs g →
    (∀ k, PerturbedNormClass d lam Lam C₀ L α (Vs k)) →
    (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop,
      testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k) {X | T < logMax a X} ≤
        ENNReal.ofReal (C / T)) ∧
    Tendsto (fun k => testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)
      (inBox d (N k))ᶜ) atTop (𝓝 0)

/-- Perturbed wells in the standing form of §4.2 (`SmoothWell` of `prop:whole-tail`, L2097–L2102)
for `V₀`: `V = V₀ − b`, `V₀` smooth with `∇V₀·∇⟨x⟩ ≥ λ⟨x⟩ − C₀`, `|∇V₀| ≤ Λ⟨x⟩`, `D²V₀ ≤ ΛI`,
and `b` a smooth background (L3394–L3401). -/
def PerturbedTailWell (d : ℕ) (lam C₀ Λ L α : ℝ) (V : OneParticle d → ℝ) : Prop :=
  ∃ V₀ w : OneParticle d → ℝ, SmoothWell d lam C₀ Λ V₀ ∧ SmoothBackground d L α w ∧
    V = fun x => V₀ x - w x

/-- **`cor:Rperturb#confining-estimate`** (L3424–L3490; through `#confining-pair-bound`,
`#outward-drift-perturbed` and `prop:whole-tail#log-max-consequences`), stated in the form of the
audited `WholeTail.WholeTailCore` (`prop:whole-tail` on `C_c^∞` tests) for perturbed wells:
`X_f = E[f² ∑ pᵢRᵢ] ≤ C(E f² + ℰ f)` and its entropy consequences
`E[f² log(W/N)] ≤ aC(E f² + ℰ f)`, `E[f² maxᵢ⟨xᵢ⟩] ≤ C(E f² + ℰ f) + a⁻¹ log N E f²`. -/
def PConfiningEstimateStmt : Prop :=
  ∀ (d : ℕ) (s b B lam C₀ Λ L α : ℝ), TailParams d s b B lam →
  0 ≤ L → 0 ≤ α → α ≤ 1 → s + 1 - α < d →
  ∃ a C : ℝ, 0 < a ∧
  ∀ (N : ℕ), 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
  ∀ V : OneParticle d → ℝ, PerturbedTailWell d lam C₀ Λ L α V →
  ∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    let P := GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0
    let rhs := ∫ X, f X ^ 2 ∂P + PhysicalEnergy P f
    (∫⁻ X, ENNReal.ofReal (f X ^ 2 * softmaxMean a (radii X)) ∂P
        ≤ ENNReal.ofReal (C * rhs)) ∧
    (∫⁻ X, ENNReal.ofReal (f X ^ 2 * Real.log (softmaxNorm a (radii X) / N)) ∂P
        ≤ ENNReal.ofReal (a * (C * rhs))) ∧
    (∫⁻ X, ENNReal.ofReal (f X ^ 2 * ⨆ i, radii X i) ∂P
        ≤ ENNReal.ofReal (C * rhs + a⁻¹ * Real.log N * ∫ X, f X ^ 2 ∂P))

/-- Input (iii) of `cor:Rperturb#smooth-background-extension`: fixed-scale exclusion
(`sec:closeeu#fixed-scale-exclusion` L3357–L3363) with the common limiting density bound of
**`cor:Rperturb#uniform-density-bound`** (L3558–L3601; through `#global-shear-moment`,
`#annular-macro-regularity`, `#limit-log-equation`, L3492–L3557): for `K` strictly above that
bound, `ν_N(F(r) ∩ {A ≤ T} for some r > r₀) → 0`, for perturbed wells. -/
def PFixedScaleExclusionStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ L α : ℝ), RperturbParams d s b lam Lam C₀ L α →
  ∃ Kρ : ℝ, ∀ K : ℝ, Kρ < K → ∀ M : ℕ, ∀ a : ℝ, 0 < a → ∀ T r₀ : ℝ, 0 < r₀ →
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (Vs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    NormalizedTestSeq d s b B N βs Vs g →
    (∀ k, PerturbedNormClass d lam Lam C₀ L α (Vs k)) →
    Tendsto (fun k => testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)
      (fixedScaleEvent s K (wholeU d s) M (N k) a T r₀)) atTop (𝓝 0)

/-- Input (iv) of `cor:Rperturb#smooth-background-extension`: **`eq:Rmeso`** (L2936–L2945) for
`V = V₀ − b`, with the one-body input (OB) supplied by `eq:Rdrift` for `V₀` and by
**`cor:Rperturb#local-background-terms`** (L3602–L3649) for `b`. -/
def PRmesoStmt : Prop :=
  ∀ (d : ℕ) (s b B Lam L α : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d → 0 < b → 0 < Lam →
  0 ≤ L → 0 ≤ α → α ≤ 1 → s + 1 - α < d →
  ∀ K : ℝ, 1 < K → ∀ M : ℕ, ∀ a : ℝ, 0 < a → ∀ T η : ℝ, 0 < η → η < 1 / wholeU d s →
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (Vs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    NormalizedTestSeq d s b B N βs Vs g → (∀ k, PerturbedLocalWell d Lam L α (Vs k)) →
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ k in atTop,
    testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)
      (mesoEvent s K (wholeU d s) M (N k) a T η r₀) ≤ ENNReal.ofReal ε

/-- Input (v) of `cor:Rperturb#smooth-background-extension`: **`sec:Rlocal#micro-exclusion`**
(L3208–L3329) for wells with only `|∇V| ≤ Λ⟨x⟩` ("the microscopic comparison uses only the
linear growth bound on `∇V`", L3651–L3652). -/
def MicroExclusionGradStmt : Prop :=
  ∀ (d : ℕ) (s b B Lam : ℝ), 2 ≤ d → (d : ℝ) - 2 < s → s < d → 0 < b → 0 < Lam →
  ∀ η : ℝ, (2 * s + 3) / ((2 * s + 4) * wholeU d s - s) < η → η < 1 / wholeU d s →
  ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∀ K : ℝ, 1 < K → ∀ a : ℝ, 0 < a → ∀ T : ℝ,
  ∀ (N : ℕ → ℕ) (βs : ℕ → ℝ) (Vs : ℕ → OneParticle d → ℝ)
    (g : ∀ k, ParticleConfig d (N k) → ℝ),
    NormalizedTestSeq d s b B N βs Vs g → (∀ k, GradGrowthWell d Lam (Vs k)) →
    (∀ k, SymmetricTest (g k)) →
    Tendsto (fun k => testMeasure (wholeLaw d (N k) s b (βs k) (Vs k)) (g k)
      (microEvent s K (wholeU d s) M (N k) a T η)) atTop (𝓝 0)

end RieszPoincare.Providers.Rperturb
