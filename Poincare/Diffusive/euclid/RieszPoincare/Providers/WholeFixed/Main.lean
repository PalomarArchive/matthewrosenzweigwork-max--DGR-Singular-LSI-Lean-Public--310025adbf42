import RieszPoincare.Providers.WholeFixed.WellExtract
import RieszPoincare.Providers.WholeFixed.Exclusion
import RieszPoincare.Providers.MacroEuWire.Main

set_option autoImplicit false

/-!
# `sec:closeeu#fixed-scale-exclusion` (L3357–L3363)

`fixedScaleExclusion_of_macroEu : MacroEuStmt → FixedScaleExclusionStmt` and the closed
`fixedScaleExclusion : FixedScaleExclusionStmt` (from the audited `MacroEuWire.macroEu`).

Route: `Kρ = max K_macro 0` with `K_macro` the common density bound of `pr:macroeu`.  Every
subsequence of `ν_k(event)` has a further subsequence tending to `0`
(`Filter.tendsto_of_subseq_tendsto`): make the particle numbers strictly increasing, extract
`β → β* ∈ [0,B]` (Bolzano–Weierstrass) and `V → V*` locally uniformly (`wells_subseq`,
Arzelà–Ascoli; the wells are already centred with `V(0) = 0` by hypothesis), rewrite the coupling
`s*b*β = β*b*s` (`wholeLaw = macroLaw`), apply `pr:macroeu`, and conclude with
`tendsto_fixedScale_of_empirical`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

namespace RieszPoincare.Providers.WholeFixed

open RieszPoincare.Providers.EuclidBulk RieszPoincare.Providers.WholeMain RieszPoincare.EuclidMacro

/-- The coupling rewrite `s*b*β = β*b*s`: the `th:whole` law is the `pr:macroeu` law. -/
lemma wholeLaw_eq_macroLaw (d N : ℕ) (s b β : ℝ) (V : OneParticle d → ℝ) :
    wholeLaw d N s b β V = macroLaw d N s b β V := by
  unfold wholeLaw macroLaw
  rw [show s * b * β = β * b * s by ring]

/-- **`sec:closeeu#fixed-scale-exclusion`** from `pr:macroeu`. -/
theorem fixedScaleExclusion_of_macroEu (hmacro : MacroEuStmt) : FixedScaleExclusionStmt := by
  intro d s b B lam Lam C₀ hP
  obtain ⟨hd, hs, hsd, hb, hlam, hLam, hC₀⟩ := hP
  obtain ⟨Km, hKm⟩ := hmacro d s b B lam Lam C₀ hd hs hsd hb hlam hLam hC₀
  refine ⟨max Km 0, ?_⟩
  intro K hK M a ha T r₀ hr₀ N βs Vs g hseq hwell
  obtain ⟨hNmono, hN2, hβ, hgsm, hg1, hE⟩ := hseq
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hu0 : 0 < wholeU d s := by unfold wholeU; linarith
  have hud : wholeU d s ≤ d := by unfold wholeU; linarith
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ψ, hψ, hnsψ⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns
  -- `β` extraction
  obtain ⟨β, -, θ₁, hθ₁, hβlim⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) B)).tendsto_subseq
    (x := fun n => βs (ns (ψ n))) (fun n => ⟨(hβ _).1, (hβ _).2⟩)
  -- well extraction (Arzelà–Ascoli)
  obtain ⟨θ₂, hθ₂, V, hV⟩ := wells_subseq hlam hLam hC₀ (fun n => Vs (ns (ψ (θ₁ n))))
    (fun n => (hwell _).1.1) (fun n => (hwell _).1.2.1) (fun n => (hwell _).1.2.2)
    (fun n => (hwell _).2)
  set c : ℕ → ℕ := fun n => ns (ψ (θ₁ (θ₂ n))) with hc_def
  have hc : StrictMono c := hnsψ.comp (hθ₁.comp hθ₂)
  have hcT : Tendsto c atTop atTop := hc.tendsto_atTop
  refine ⟨fun n => ψ (θ₁ (θ₂ n)), ?_⟩
  obtain ⟨ρ, -, hρ0, -, -, -, -, -, -, -, -, hρK, hconv⟩ :=
    hKm (fun n => N (c n)) (hNmono.comp hc) (fun n => βs (c n)) β (fun n => hβ _)
      (hβlim.comp hθ₂.tendsto_atTop) (fun n => Vs (c n)) V
      (fun n => (hwell _).1.1) (fun n => (hwell _).1.2.1) (fun n => (hwell _).1.2.2)
      (fun n => (hwell _).2) hV (fun n => g (c n)) (fun n => (hgsm _).1)
      (fun n => (hgsm _).2)
      (fun n => by rw [← wholeLaw_eq_macroLaw]; exact hg1 _)
      (by simp only [← wholeLaw_eq_macroLaw]; exact hE.comp hcT)
  exact tendsto_fixedScale_of_empirical M ha hr₀ hu0 hud (lt_of_le_of_lt (le_max_left Km 0) hK)
    (fun n => N (c n)) (fun n => lt_of_lt_of_le two_pos (hN2 _))
    (fun n => testMeasure (wholeLaw d (N (c n)) s b (βs (c n)) (Vs (c n))) (g (c n)))
    ρ hρ0 hρK
    (fun φ ε hε => by simpa only [testMeasure, wholeLaw_eq_macroLaw] using hconv φ ε hε)

/-- **`sec:closeeu#fixed-scale-exclusion`** (closed, from the audited `pr:macroeu`). -/
theorem fixedScaleExclusion : FixedScaleExclusionStmt :=
  fixedScaleExclusion_of_macroEu RieszPoincare.Providers.MacroEuWire.macroEu

end RieszPoincare.Providers.WholeFixed
