module

public import RieszPoincare.Providers.SmoothCase.MacroBnd.Interfaces

@[expose] public section

set_option autoImplicit false

/-!
# `eq:macrobnd` from its node statements (CONDITIONAL ASSEMBLY)

* `empiricalLimitExtraction : EmpiricalLimitExtractionStmt` — PROVED (Bolzano–Weierstrass on
  `[0, B]` for `β_N`, L656–L659).
* `macroBnd_of_parts` — CONDITIONAL HELPER (distinct name, not the source node): the node
  statements of `Interfaces.lean` that the final argument of `sec:macro` combines give
  `MacroBndStmt` with `C_* = exp(L_b diam 𝕋^d + B G₀)`, `L_b = 3L`, `G₀ = ‖g₋‖`-bound
  (L660–L664, L781–L787, L838–L853): the case split `β = 0` / `β > 0`, the `Π`-a.e. chain
  density-regularity → pair-term identification → distributional equation → `H¹` log density
  → Jensen sup bound, and `μ(A) = ∫_A ρ dm ≤ C_* |A|`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace RieszPoincare.Providers.SmoothCase.MacroBnd

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.TorusPair

/-- **`eq:macrobnd#empirical-limit-extraction`** (refinement form; L656–L659). -/
theorem empiricalLimitExtraction : EmpiricalLimitExtractionStmt := by
  intro d s a B L κ α N β b b₁ b₂ b₃ c₀ f hbad φ hφ Q hconv
  have hmem : ∀ k, β (φ k) ∈ Icc 0 B := fun k => (hbad.2.2.1 (φ k))
  obtain ⟨βlim, hβlim, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  refine ⟨ψ, hψ, βlim, hβlim.1, hβlim.2, hbad, hφ.comp hψ, fun F => ?_, hlim⟩
  exact (hconv F).comp hψ.tendsto_atTop

/-- A density bounded a.e. by `C` bounds the measure by `C · vol`. -/
theorem measure_le_of_density_le {d : ℕ} {μ : EmpSpace d} {ρ : UnitAddTorus (Fin d) → ℝ}
    (hρ : IsDensity μ ρ) {C : ℝ} (hC : ∀ᵐ x, ρ x ≤ C) (A : Set (UnitAddTorus (Fin d)))
    (hA : MeasurableSet A) :
    μ.toMeasure A ≤ ENNReal.ofReal C * volume A := by
  rw [hρ.2.2, withDensity_apply _ hA, ← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_of_ae hC).mono fun x hx => ENNReal.ofReal_le_ofReal hx)

/-- **`eq:macrobnd` from its node statements** (CONDITIONAL HELPER; L654–L855). -/
theorem macroBnd_of_parts (hW : WeakStmt) (hZ : ZeroBetaCaseStmt) (hU : LimitUEnergyStmt)
    (hF : FourierSobolevStmt) (hD : DensityRegularityStmt) (hP : PairTermIdStmt)
    (hE : DistributionalEqStmt) (hH : LogDensityH1Stmt) (hJ : JensenSupBoundStmt) :
    MacroBndStmt := by
  intro d hd s a B L κ α hs hsd ha hL
  obtain ⟨c, hc⟩ := TorusKernel.rieszKernel_bddBelow d hd s a hs hsd ha
  set G₀ : ℝ := max c 0 with hG₀_def
  set Lb : ℝ := 3 * L with hLb_def
  have hLb : 0 ≤ Lb := by positivity
  have hG₀ : 0 ≤ G₀ := le_max_right _ _
  have hgG : ∀ z, -G₀ ≤ RieszKernel d s a 0 z := fun z => by
    have h1 := hc z
    have h2 := le_max_left c 0
    linarith
  refine ⟨Real.exp (Lb * torusDiam d + B * G₀), ?_⟩
  intro N β b b₁ b₂ b₃ c₀ f hbad φ hφ Q hconv
  obtain ⟨ψ, -, βlim, hβ0, hβB, hML⟩ :=
    empiricalLimitExtraction d s a B L κ α N β b b₁ b₂ b₃ c₀ f hbad φ hφ Q hconv
  have hB : 0 ≤ B := hβ0.trans hβB
  have hweak := hW d hd s a B L κ α hs hsd ha hL N β b b₁ b₂ b₃ c₀ f (φ ∘ ψ) Q βlim hML
  rcases hβ0.eq_or_lt with h0 | hpos
  · -- `β = 0` (L781–L787)
    filter_upwards [hweak] with μ hμ
    have h1 : ∀ v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d), SmoothField v →
        |∫ x, torusDiv v x ∂μ.toMeasure| ≤ Lb * ∫ x, ‖v x‖ ∂μ.toMeasure := fun v hv => by
      have := hμ v hv
      rwa [weakDefect, ← h0, zero_div, zero_mul, sub_zero] at this
    intro A hA
    refine (hZ d hd Lb hLb μ h1 A hA).trans ?_
    gcongr
    nlinarith
  · -- `β > 0` (L689–L853)
    obtain ⟨CU, hCU⟩ := hU d hd s a B L κ α hs hsd ha hL βlim hpos
    obtain ⟨-, -, hUae, -⟩ := hCU N β b b₁ b₂ b₃ c₀ f (φ ∘ ψ) Q hML
    obtain ⟨CF, R₀, hCF⟩ := hF d hd s a B L κ α hs hsd ha hL
    obtain ⟨-, -, hSae⟩ := hCF N β b b₁ b₂ b₃ c₀ f (φ ∘ ψ) Q βlim hML hpos
    obtain ⟨CD, hCD⟩ := hD d hd s a hs hsd ha
    filter_upwards [hweak, hUae, hSae] with μ hμw hμU hμS
    obtain ⟨ρ, hρ, hρ2, G, hG2, hGw, -, hρG⟩ := hCD μ hμS
    have hpair := hP d hd s a hs hsd ha μ ρ G hρ hρ2 hμU hG2 hGw
    have hwk : ∀ v : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d), SmoothField v →
        |∫ x, torusDiv v x ∂μ.toMeasure - βlim * ∫ x, inner ℝ (v x) (G x) * ρ x| ≤
          Lb * ∫ x, ‖v x‖ ∂μ.toMeasure := fun v hv => by
      have := hμw v hv
      have e : βlim / 2 * pairInt s a v μ = βlim * (pairInt s a v μ / 2) := by ring
      rwa [weakDefect, e, hpair v hv] at this
    obtain ⟨F, hFm, hFb, hρw⟩ := hE d hd μ ρ G βlim Lb hpos hLb hρ hρ2 hG2 hρG hwk
    obtain ⟨hρpos, hlog2, -, hhw⟩ :=
      hH d hd s a hs hsd ha μ ρ G F βlim Lb hpos.le hLb hρ hρ2 hG2 hGw hFm hFb hρw
    obtain ⟨-, hbound⟩ :=
      hJ d hd s a hs hsd ha μ ρ F βlim Lb G₀ hpos.le hLb hρ hρ2 hρpos hlog2 hgG hFm hFb hhw
    refine measure_le_of_density_le hρ (hbound.mono fun x hx => hx.trans ?_)
    gcongr

end RieszPoincare.Providers.SmoothCase.MacroBnd
