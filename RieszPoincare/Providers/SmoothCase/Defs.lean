module

public import RieszPoincare.Providers.Mollify.Main
public import RieszPoincare.Providers.PeriodicBulk.TorusDiagonal
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

set_option autoImplicit false

/-!
# Smooth case of `thm:scoreextension`: shared definitions

INTERNAL PROVIDER DEFINITIONS (no frozen counterpart), citing the source
`Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`:

* `SmoothRef` — the class of smooth references of `ScoreExtensionSmooth` (L142–L156 with the
  smooth summands of L278): exactly the reference premises of
  `RieszPoincare.Providers.Mollify.ScoreExtensionSmooth`, in the same order.
* `smoothLaw` — the periodic Riesz Gibbs law `eq:law` (L51–L61) with reference `q = e^b`.
* `energy` — `E_P(f) = ∫ ∑_i |∇_i f|² dP` (L80).
* `hLevel s N` — the level `J` with `h_N = 2^{-J}` (`eq:hscale`, L284–L289).
* `levelViol`, `goodSet` (`𝒢_N`), `firstViol` (`F(r)`, `r = 2^{-j}`), `macroViol` (a violation
  by a grid cube of side `r > r₀`, L1553–L1560), `shrinkViol` (`⋃_{r ≤ r₀} F(r)`,
  L1560–L1564): `sec:reduction#occupation-allowance` (L282–L290) and
  `sec:reduction#scale-partition` (L338). The dyadic cells and caps are the audited
  `PeriodicBulk.torusIdx` (half-open dyadic grid) and `PeriodicBulk.torusCap`
  (`k(r) = max{M, ⌈K N r^u⌉}`); `goodSet` is literally `PeriodicBulk.torusAdm` at `J = hLevel s N`.
* `BadSeq` — the hypotheses on a hypothetical sequence of `eq:bad` (L331–L336), except the
  concentration `E[f_N² 1_{𝒢_N^c}] → 1`, which is stated separately.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff
open RieszPoincareDraft

namespace RieszPoincare.Providers.SmoothCase

open RieszPoincare.Providers.PeriodicBulk

/-- The smooth reference class of `ScoreExtensionSmooth` (`thm:scoreextension`, L142–L156, with
smooth summands, L278): `∫ e^b = 1`, `b = b₁ + b₂ + b₃ + c₀`, `C^∞` `L`-Lipschitz periodic lifts,
`Δ b̃₁ ≥ -κ`, `D² b̃₂ ≤ κ I`, and the third-term alternative.  Verbatim the premises of
`Mollify.ScoreExtensionSmooth`. -/
def SmoothRef (d : ℕ) (s L κ α : ℝ) (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ) : Prop :=
  (∫ x, Real.exp (b x) = 1) ∧
  (∀ x, b x = b₁ x + b₂ x + b₃ x + c₀) ∧
  ContDiff ℝ ∞ (b₁ ∘ torusProj d) ∧
  ContDiff ℝ ∞ (b₂ ∘ torusProj d) ∧
  ContDiff ℝ ∞ (b₃ ∘ torusProj d) ∧
  LipschitzWith L.toNNReal (b₁ ∘ torusProj d) ∧
  LipschitzWith L.toNNReal (b₂ ∘ torusProj d) ∧
  LipschitzWith L.toNNReal (b₃ ∘ torusProj d) ∧
  (∀ z, -κ ≤ ∑ k, fderiv ℝ (fderiv ℝ (b₁ ∘ torusProj d)) z
      (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) ∧
  (∀ z ξ, fderiv ℝ (fderiv ℝ (b₂ ∘ torusProj d)) z ξ ξ ≤ κ * ‖ξ‖ ^ 2) ∧
  (b₃ = 0 ∨
    (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
      (0 < α → Differentiable ℝ (b₃ ∘ torusProj d) ∧
        ∀ x y, ‖fderiv ℝ (b₃ ∘ torusProj d) x - fderiv ℝ (b₃ ∘ torusProj d) y‖
          ≤ L * ‖x - y‖ ^ α)))

/-- The periodic Riesz Gibbs law (`eq:law`) with reference `q = e^b`. -/
noncomputable abbrev smoothLaw (d : ℕ) (s a : ℝ) (N : ℕ) (β : ℝ) (b : UnitAddTorus (Fin d) → ℝ) :
    Measure (Configuration d N) :=
  CanonicalLaw (N := N) (RieszKernel d s a 0) (fun x => Real.exp (b x)) β

/-- The labeled gradient form `E_P(f) = ∫ ∑_i |∇_i f|² dP` (L80). -/
noncomputable abbrev energy {d N : ℕ} (f : Configuration d N → ℝ)
    (P : Measure (Configuration d N)) : ℝ :=
  ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P

/-- `eq:hscale` (L284–L289): the level `J = ⌊log₂ N / s⌋` of the microscopic dyadic scale
`h_N = 2^{-J}`, the unique dyadic scale with `N^{-1/s} ≤ h_N < 2 N^{-1/s}` (`hLevel_spec`). -/
noncomputable def hLevel (s : ℝ) (N : ℕ) : ℕ := ⌊Real.logb 2 N / s⌋₊

/-- Some grid cube of side `2^{-j}` contains more than `k(2^{-j})` labels. -/
def levelViol (d : ℕ) (K : ℝ) (M N : ℕ) (u : ℝ) (j : ℕ) (X : Configuration d N) : Prop :=
  ∃ κ : Fin d → ℤ, torusCap K M N u j < cellCount (torusIdx d) j X κ

/-- `𝒢_N` (L290): every retained cube of side `r = 2^{-j}`, `0 ≤ j ≤ hLevel s N`, contains at
most `k(r) = max{M, ⌈K N r^u⌉}` labels. -/
def goodSet (d : ℕ) (s K : ℝ) (M : ℕ) (u : ℝ) (N : ℕ) : Set (Configuration d N) :=
  {X | torusAdm d (hLevel s N) K M N u N X}

/-- `F(r)`, `r = 2^{-j}` (L338): a cube of side `r` violates its allowance and every coarser
level obeys its allowance. -/
def firstViol (d : ℕ) (K : ℝ) (M N : ℕ) (u : ℝ) (j : ℕ) : Set (Configuration d N) :=
  {X | levelViol d K M N u j X ∧ ∀ i < j, ¬ levelViol d K M N u i X}

/-- A violation by a retained grid cube of side `r > r₀` (L1553–L1560). -/
def macroViol (d : ℕ) (s K : ℝ) (M : ℕ) (u : ℝ) (N : ℕ) (r₀ : ℝ) : Set (Configuration d N) :=
  {X | ∃ j ≤ hLevel s N, r₀ < ((2 : ℝ) ^ j)⁻¹ ∧ levelViol d K M N u j X}

/-- `⋃_{r ≤ r₀} F(r)` over the retained levels (L1560–L1564). -/
def shrinkViol (d : ℕ) (s K : ℝ) (M : ℕ) (u : ℝ) (N : ℕ) (r₀ : ℝ) : Set (Configuration d N) :=
  {X | ∃ j ≤ hLevel s N, ((2 : ℝ) ^ j)⁻¹ ≤ r₀ ∧ X ∈ firstViol d K M N u j}

/-- The hypotheses on a hypothetical sequence in `eq:bad` (L331–L336), as used by the scale
estimates (`eq:macrobnd` L654–L664, `eq:middle#dyadic-summation` L1308–L1319, `eq:microsum`
L1541–L1545): `N_k → ∞`, `β_k ∈ [0, B]`, references in the smooth class, smooth symmetric
nonnegative tests `f_k` with `E_P[f_k²] = 1` and `E_P(f_k) → 0`. -/
def BadSeq (d : ℕ) (s a B L κ α : ℝ) (N : ℕ → ℕ) (β : ℕ → ℝ)
    (b b₁ b₂ b₃ : ℕ → UnitAddTorus (Fin d) → ℝ) (c₀ : ℕ → ℝ)
    (f : ∀ k, Configuration d (N k) → ℝ) : Prop :=
  Tendsto N atTop atTop ∧ (∀ k, 2 ≤ N k) ∧ (∀ k, 0 ≤ β k ∧ β k ≤ B) ∧
  (∀ k, SmoothRef d s L κ α (b k) (b₁ k) (b₂ k) (b₃ k) (c₀ k)) ∧
  (∀ k, f k ∈ SmoothCore d (N k)) ∧
  (∀ k (σ : Equiv.Perm (Fin (N k))) (X : Configuration d (N k)), f k (X ∘ σ) = f k X) ∧
  (∀ k X, 0 ≤ f k X) ∧
  (∀ k, ∫ X, f k X ^ 2 ∂(smoothLaw d s a (N k) (β k) (b k)) = 1) ∧
  Tendsto (fun k => energy (f k) (smoothLaw d s a (N k) (β k) (b k))) atTop (𝓝 0)

/-- The uniform smooth-case gap at fixed data: verbatim the body of `ScoreExtensionSmooth` after
its data binders. -/
def SmoothGap (d : ℕ) (s a B L κ α : ℝ) : Prop :=
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ),
        ∫ x, Real.exp (b x) = 1 →
        (∀ x, b x = b₁ x + b₂ x + b₃ x + c₀) →
        ContDiff ℝ ∞ (b₁ ∘ torusProj d) →
        ContDiff ℝ ∞ (b₂ ∘ torusProj d) →
        ContDiff ℝ ∞ (b₃ ∘ torusProj d) →
        LipschitzWith L.toNNReal (b₁ ∘ torusProj d) →
        LipschitzWith L.toNNReal (b₂ ∘ torusProj d) →
        LipschitzWith L.toNNReal (b₃ ∘ torusProj d) →
        (∀ z, -κ ≤ ∑ k, fderiv ℝ (fderiv ℝ (b₁ ∘ torusProj d)) z
            (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) →
        (∀ z ξ, fderiv ℝ (fderiv ℝ (b₂ ∘ torusProj d)) z ξ ξ ≤ κ * ‖ξ‖ ^ 2) →
        (b₃ = 0 ∨
          (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
            (0 < α → Differentiable ℝ (b₃ ∘ torusProj d) ∧
              ∀ x y, ‖fderiv ℝ (b₃ ∘ torusProj d) x - fderiv ℝ (b₃ ∘ torusProj d) y‖
                ≤ L * ‖x - y‖ ^ α))) →
        let P := CanonicalLaw (N := N) (RieszKernel d s a 0) (fun x => Real.exp (b x)) β
        ∀ f ∈ SmoothCore d N,
          variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P

/-- `ScoreExtensionSmooth` is the data-quantified `SmoothGap` (definitional). -/
theorem scoreExtensionSmooth_iff :
    Mollify.ScoreExtensionSmooth ↔
      ∀ (d : ℕ) (_hd : 2 ≤ d) (s a B L κ α : ℝ)
        (_hs : (d : ℝ) - 2 < s) (_hsd : s < (d : ℝ)) (_ha : 0 < a) (_hL : 0 ≤ L),
        SmoothGap d s a B L κ α :=
  Iff.rfl

/-- `SmoothGap` in terms of `SmoothRef`. -/
theorem smoothGap_iff (d : ℕ) (s a B L κ α : ℝ) :
    SmoothGap d s a B L κ α ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
      ∀ (b b₁ b₂ b₃ : UnitAddTorus (Fin d) → ℝ) (c₀ : ℝ), SmoothRef d s L κ α b b₁ b₂ b₃ c₀ →
        ∀ f ∈ SmoothCore d N, variance f (smoothLaw d s a N β b) ≤
          C * energy f (smoothLaw d s a N β b) := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun N hN β hβ hβB b b₁ b₂ b₃ c₀ hr f hf => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hr
    exact h N hN β hβ hβB b b₁ b₂ b₃ c₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 f hf
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun N hN β hβ hβB b b₁ b₂ b₃ c₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 f hf => ?_⟩
    exact h N hN β hβ hβB b b₁ b₂ b₃ c₀ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ f hf

theorem smoothLaw_isProbability {d : ℕ} (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) {N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {b : UnitAddTorus (Fin d) → ℝ} (hb : ∫ x, Real.exp (b x) = 1) :
    IsProbabilityMeasure (smoothLaw d s a N β b) := by
  have hs0 : 0 ≤ s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact Misc.canonicalLaw_isProbability hd hs0 hsd ha hβ _ (fun x => (Real.exp_pos _).le)
    (by rw [hb]; exact one_pos)

theorem integrable_sq_of_smoothCore {d N : ℕ} {f : Configuration d N → ℝ}
    (hf : f ∈ SmoothCore d N) (μ : Measure (Configuration d N)) [IsFiniteMeasure μ] :
    Integrable (fun X => f X ^ 2) μ := by
  obtain ⟨hfm, C, hC⟩ := Mollify.smoothCore_bounded hf
  refine Integrable.of_bound (hfm.pow_const 2).aestronglyMeasurable (C ^ 2)
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC X) 2

end RieszPoincare.Providers.SmoothCase
