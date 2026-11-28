import RieszPoincare.Providers.EuclidLimFirst.AbsCont
import RieszPoincare.Providers.EuclidLimFirst.Reduction

/-!
# `pr:macroeu#beta-zero-density` (source L2775–L2803) and the final theorem

`betaZeroAC : BetaZeroACStmt`; `limitFirstOrder : LimitFirstOrderStmt`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail

/-- **`pr:macroeu#beta-zero-density`.** -/
theorem betaZeroAC : BetaZeroACStmt := by
  intro d s b B lam Lam C₀ N βs β Vs V f hset hβ Θ hΘ hlaw
  have hs := MacroSetting.s_pos hset
  have hW : WellSeq lam Lam C₀ Vs V := hset.2.2.2.2.1
  have hsd : s < d := hset.1.2.2.1
  set t₀ := (s + d) / 2 with ht₀
  have hst : s < t₀ := by rw [ht₀]; linarith
  have htd : t₀ < d := by rw [ht₀]; linarith
  obtain ⟨𝒱, h𝒱c, h𝒱, h𝒱d⟩ := exists_countable_dense_fields (d := d)
  have hsand : ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, ∀ u ∈ 𝒱, ∀ m : ℕ,
      ∫ x, loF Lam V u (1 / ((m : ℝ) + 1)) x ∂(μ : Measure (OneParticle d)) ≤
          Hval s b β u (μ : Measure (OneParticle d)) ∧
        Hval s b β u (μ : Measure (OneParticle d)) ≤
          ∫ x, hiF Lam V u (1 / ((m : ℝ) + 1)) x ∂(μ : Measure (OneParticle d)) := by
    rw [ae_ball_iff h𝒱c]
    intro u hu
    rw [ae_all_iff]
    intro m
    exact sandwich hset hlaw hst htd (h𝒱 u hu).1 (h𝒱 u hu).2 (by positivity)
  filter_upwards [hsand] with μ hμs
  have hH : ∀ u, Hval s b β u (μ : Measure (OneParticle d)) =
      ∫ x, divergence u x ∂(μ : Measure (OneParticle d)) := fun u => by
    simp [Hval, hβ]
  have hsand' : ∀ u ∈ 𝒱, ∀ m : ℕ,
      ∫ x, loF Lam V u (1 / ((m : ℝ) + 1)) x ∂(μ : Measure (OneParticle d)) ≤
          ∫ x, divergence u x ∂(μ : Measure (OneParticle d)) ∧
        ∫ x, divergence u x ∂(μ : Measure (OneParticle d)) ≤
          ∫ x, hiF Lam V u (1 / ((m : ℝ) + 1)) x ∂(μ : Measure (OneParticle d)) :=
    fun u hu m => by rw [← hH u]; exact hμs u hu m
  exact absCont_of_div (K := fun R : ℕ => lipW lam Lam C₀ ((R : ℝ) + 2))
    (fun R => lipW_nonneg _ _ _ _)
    (fun R v hv hvR hv1 => abs_integral_div_le hW h𝒱 h𝒱d hsand' R hv hvR hv1)

/-- **`LimitFirstOrderStmt`** (`pr:macroeu#finite-n-first-order-identity`, `#marked-limit`,
`#cylinder-localization`, `eq:eufirst`, `#beta-zero-density`,
`#gradient-mark-identification`; source L2724–L2817). -/
theorem limitFirstOrder : LimitFirstOrderStmt :=
  limitFirstOrder_of_betaZero betaZeroAC

end RieszPoincare.EuclidLimFirst
