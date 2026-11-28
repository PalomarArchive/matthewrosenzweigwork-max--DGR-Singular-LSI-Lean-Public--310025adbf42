import RieszPoincare.Providers.EuclidLimReg.PairEnergy
import RieszPoincare.Providers.EuclidLimReg.EuMult

/-!
# Residual of `LimitRegularityStmt`

`limit_finitePairEnergy` discharges the finite-pair-energy conjunct.  What remains is the
Fourier half (`pr:macroeu#fourier-regularity` → `#limit-density-regularity`, source L2670–L2707),
stated below as the open Prop `LimitHighFreqStmt` (NOT a source node; a residual interface).
`limitRegularity_of_highFreq` is the conditional assembly.
-/

open MeasureTheory Filter Topology

namespace RieszPoincare.EuclidLimReg

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro

/-- Open residual: for `β > 0`, `Θ`-a.e. `μ` is absolutely continuous with
`∫_{|ℓ|≥1}|ℓ|^{2−p}|μ̂|² < ∞` (source L2670–L2707). -/
def LimitHighFreqStmt : Prop :=
  ∀ (d : ℕ) (s b B lam Lam C₀ : ℝ) (N : ℕ → ℕ) (βs : ℕ → ℝ) (β : ℝ)
    (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ)
    (f : ∀ k, ParticleConfig d (N k) → ℝ),
    MacroSetting d s b B lam Lam C₀ N βs β Vs V f → 0 < β →
  ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ Θ : Measure (ProbabilityMeasure (OneParticle d)),
    IsProbabilityMeasure Θ →
    LawLimit (fun k => testLaw d (N (σ k)) s b (βs (σ k)) (Vs (σ k)) (f (σ k))) Θ →
  ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, (μ : Measure (OneParticle d)) ≪ volume ∧
    highFreqEnergy d s (μ : Measure (OneParticle d)) < ⊤

/-- Conditional assembly: the Fourier residual plus the proved finite pair energy give
`LimitRegularityStmt`. -/
theorem limitRegularity_of_highFreq (h : LimitHighFreqStmt) : LimitRegularityStmt := by
  intro d s b B lam Lam C₀ N βs β Vs V f hset hβ σ hσ Θ hΘ hlaw
  have hsd : s < d := hset.1.2.2.1
  have h1 := h d s b B lam Lam C₀ N βs β Vs V f hset hβ σ hσ Θ hΘ hlaw
  have h2 := limit_finitePairEnergy d s b B lam Lam C₀ N βs β Vs V f hset hβ σ hσ Θ hΘ hlaw
    ((s + d) / 2) (by linarith) (by linarith)
  filter_upwards [h1, h2] with μ hμ1 hμ2
  exact ⟨hμ1.1, ⟨(s + d) / 2, by linarith, by linarith, hμ2⟩, hμ1.2⟩

end RieszPoincare.EuclidLimReg
