module

public import RieszPoincare.Providers.SmoothCase.Interfaces

@[expose] public section

set_option autoImplicit false

/-!
# Conditional assembly of `thm:scoreextension#smooth-case` (source L1548–L1566)

`scoreExtensionSmooth_of_parts : EqBadStmt → MacroLevelsStmt → ShrinkingLevelsStmt →
ScoreExtensionSmooth`.  The proof follows L1549–L1566: choose `K, M` above all thresholds
(`thm:scoreextension#parameter-choice`, L1549–L1553, here the maximum of the thresholds of the
three interfaces), suppose no uniform constant exists, take the sequence of `eq:bad`, the
subsequence of `#macro-levels`, `r₀` from `#shrinking-levels` with `ε = 1/4`, and contradict
`E[f_N² 1_{𝒢_N^c}] → 1` through the scale partition (`sec:reduction#scale-partition`, proved in
Partition.lean).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace RieszPoincare.Providers.SmoothCase

/-- **Smooth case of `thm:scoreextension`, conditional on the three source-node interfaces**
(graph node `thm:scoreextension#smooth-case`, L1548–L1566). -/
theorem scoreExtensionSmooth_of_parts (hbad : EqBadStmt) (hmac : MacroLevelsStmt)
    (hshr : ShrinkingLevelsStmt) : Mollify.ScoreExtensionSmooth := by
  rw [scoreExtensionSmooth_iff]
  intro d hd s a B L κ α hs hsd ha hL
  obtain ⟨K₁, M₁, h1⟩ := hbad d hd s a B L κ α hs hsd ha hL
  obtain ⟨K₂, M₂, h2⟩ := hmac d hd s a B L κ α hs hsd ha hL
  obtain ⟨K₃, M₃, h3⟩ := hshr d hd s a B L κ α hs hsd ha hL
  -- `thm:scoreextension#parameter-choice`: `K, M` above every threshold
  set K := max K₁ (max K₂ K₃) with hK
  set M := max M₁ (max M₂ M₃) with hM
  have hK₁ : K₁ ≤ K := le_max_left _ _
  have hK₂ : K₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₃ : K₃ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hM₁ : M₁ ≤ M := le_max_left _ _
  have hM₂ : M₂ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₃ : M₃ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  by_contra hno
  obtain ⟨N, β, b, b₁, b₂, b₃, c₀, f, hseq, hconc⟩ := h1 K hK₁ M hM₁ hno
  obtain ⟨φ, hφ, hmacro⟩ := h2 K hK₂ M hM₂ N β b b₁ b₂ b₃ c₀ f hseq
  obtain ⟨r₁, hr₁, hshrink⟩ := h3 K hK₃ M hM₃ N β b b₁ b₂ b₃ c₀ f hseq (1 / 4) (by norm_num)
  have hm := hmacro r₁ hr₁
  have hsφ := hφ.tendsto_atTop.eventually (hshrink r₁ hr₁ le_rfl)
  have hcφ := hconc.comp hφ.tendsto_atTop
  obtain ⟨-, -, hβ, href, hf, -, -, -, -⟩ := hseq
  have hbound : ∀ k,
      ∫ X in (goodSet d s K M ((d + s) / 2) (N k))ᶜ, f k X ^ 2
        ∂(smoothLaw d s a (N k) (β k) (b k)) ≤
      ∫ X in macroViol d s K M ((d + s) / 2) (N k) r₁, f k X ^ 2
        ∂(smoothLaw d s a (N k) (β k) (b k)) +
      ∫ X in shrinkViol d s K M ((d + s) / 2) (N k) r₁, f k X ^ 2
        ∂(smoothLaw d s a (N k) (β k) (b k)) := fun k => by
    have := smoothLaw_isProbability hd hs hsd ha (N := N k) (hβ k).1 (href k).1
    exact setIntegral_compl_goodSet_le (integrable_sq_of_smoothCore (hf k) _)
      (fun X => sq_nonneg _) r₁
  have hm' := hm.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  have hc' := hcφ.eventually (lt_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))
  obtain ⟨k, hk1, hk2, hk3⟩ := (hm'.and (hsφ.and hc')).exists
  have := hbound (φ k)
  simp only [Function.comp_apply] at hk2 hk3
  linarith

end RieszPoincare.Providers.SmoothCase
