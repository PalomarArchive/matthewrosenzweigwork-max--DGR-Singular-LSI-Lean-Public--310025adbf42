module

public import Mathlib
public import UniformLSI.Lib.ZeroHeat.Weights
public import UniformLSI.Lib.ZeroHeat.SmoothFacts

/-!
# The zero-heat limit on smooth tests

If `Ent_{P_ε}(f²) ≤ C ‖∇f‖²_{P_ε}` for all smooth `f` and all small `ε > 0`, the same holds at
`ε = 0`: the entropy and energy of a smooth (bounded) test converge by `tendsto_integral_repLaw`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.ZeroHeat

open UniformLSI UniformLSI.Lib.ReplGap

noncomputable section

variable {d N : ℕ}

theorem exists_bound_mul_log_sq {φ : Config d N → ℝ} {H : ℝ} (hH : ∀ X, |φ X| ≤ H) :
    ∃ Cl, ∀ X, |φ X ^ 2 * Real.log (φ X ^ 2)| ≤ Cl := by
  obtain ⟨Cl, hCl⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := H ^ 2)).exists_bound_of_continuousOn
    (Real.continuous_mul_log.continuousOn)
  refine ⟨Cl, fun X => ?_⟩
  have hX : φ X ^ 2 ∈ Set.Icc (0 : ℝ) (H ^ 2) := by
    refine ⟨sq_nonneg _, ?_⟩
    calc φ X ^ 2 = |φ X| ^ 2 := (sq_abs _).symm
      _ ≤ H ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hH X) 2
  simpa [Real.norm_eq_abs] using hCl _ hX

theorem isProbabilityMeasure_repLaw_kernel (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (ε : ℝ≥0) {β : ℝ} (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ}
    (hqm : ∀ i, Measurable (q i)) (hq0 : ∀ i z, 0 ≤ q i z)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) :
    IsProbabilityMeasure (repLaw (kernel d s a hd hs hsd ha ε) β q) := by
  obtain ⟨L, hL, hLb⟩ := Kernel.kernel_lower_bound d s a hd hs hsd ha
  exact (Gibbs.gibbs_wellDefined_of_lowerBound (Kernel.measurable_kernel d s a hd hs hsd ha ε) hL
    (hLb ε) hβ hqm (fun i => Eventually.of_forall (hq0 i)) hq1).2.2

/-- The zero-heat limit on smooth tests, for pointwise-bounded references. -/
theorem zero_heat_smooth_pt (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    {β : ℝ} (hβ : 0 ≤ β) {q : Fin N → Torus d → ℝ} (hqm : ∀ i, Measurable (q i))
    (hq0 : ∀ i z, 0 ≤ q i z) {M : ℝ} (hqM : ∀ i z, q i z ≤ M)
    (hq1 : ∀ i, ∫ x, q i x ∂torusHaar d = 1) (C : ℝ) (ε₀ : ℝ≥0) (hε₀ : 0 < ε₀)
    (hLSI : ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
      ∀ (P : Measure (Config d N)) [IsProbabilityMeasure P],
        P = repLaw (kernel d s a hd hs hsd ha ε) β q →
        ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P), (f, v) ∈ smoothGraph P →
          entropyExt P (fun X => ‖f X‖₊ ^ 2)
              ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
            ENNReal.ofReal (C * ‖v‖ ^ 2)) :
    ∀ (P : Measure (Config d N)) [IsProbabilityMeasure P],
      P = repLaw (kernel d s a hd hs hsd ha 0) β q →
      ∀ (f : Lp ℝ 2 P) (v : Lp (Cover d N) 2 P), (f, v) ∈ smoothGraph P →
        entropyExt P (fun X => ‖f X‖₊ ^ 2)
            ((Lp.aestronglyMeasurable f).aemeasurable.nnnorm.pow_const 2) ≤
          ENNReal.ofReal (C * ‖v‖ ^ 2) := by
  intro P instP hP f v hfv
  subst hP
  obtain ⟨φ, hsm, hf, hg, hfv'⟩ := hfv
  simp only [Prod.mk.injEq] at hfv'
  obtain ⟨rfl, rfl⟩ := hfv'
  have hφm := GroundState.measurable_of_isSmoothTest hsm
  obtain ⟨Hφ, hHφ⟩ := GroundState.exists_bound_of_isSmoothTest hsm
  obtain ⟨Hg, hHg⟩ := bounded_normSq_labeledGradient φ hsm
  obtain ⟨Cl, hCl⟩ := exists_bound_mul_log_sq hHφ
  have hΨb : ∀ X, |φ X ^ 2| ≤ Hφ ^ 2 := fun X => by
    rw [abs_of_nonneg (sq_nonneg _)]
    calc φ X ^ 2 = |φ X| ^ 2 := (sq_abs _).symm
      _ ≤ Hφ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hHφ X) 2
  have hΨ := tendsto_integral_repLaw s a hd hs hsd ha hβ hqm hq0 hqM hq1
    (hφm.pow_const 2) hΨb
  have hΘ := tendsto_integral_repLaw s a hd hs hsd ha hβ hqm hq0 hqM hq1
    (h := fun X => φ X ^ 2 * Real.log (φ X ^ 2))
    ((hφm.pow_const 2).mul (Real.measurable_log.comp (hφm.pow_const 2))) hCl
  have hΓ := tendsto_integral_repLaw s a hd hs hsd ha hβ hqm hq0 hqM hq1
    (measurable_normSq_labeledGradient φ hsm) hHg
  have hent := hΘ.sub (((Real.continuous_mul_log).tendsto _).comp hΨ)
  have hen := hΓ.const_mul C
  -- the inequality for each small `ε > 0`
  have hineq : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0),
      ENNReal.ofReal (∫ X, φ X ^ 2 * Real.log (φ X ^ 2)
          ∂repLaw (kernel d s a hd hs hsd ha ε) β q -
        (∫ X, φ X ^ 2 ∂repLaw (kernel d s a hd hs hsd ha ε) β q) *
          Real.log (∫ X, φ X ^ 2 ∂repLaw (kernel d s a hd hs hsd ha ε) β q)) ≤
      ENNReal.ofReal (C * ∫ X, ‖labeledGradient φ hsm X‖ ^ 2
          ∂repLaw (kernel d s a hd hs hsd ha ε) β q) := by
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    have := isProbabilityMeasure_repLaw_kernel s a hd hs hsd ha ε hβ hqm hq0 hq1
    obtain ⟨h1, h2, hmem⟩ := Calculus.smooth_mem_smoothGraph'
      (repLaw (kernel d s a hd hs hsd ha ε) β q) φ hsm
    have := hLSI ε hε.1 hε.2 _ rfl _ _ hmem
    rw [entropyExt_toLp_sq _ hφm hHφ h1, norm_toLp_sq h2] at this
    exact this
  rw [entropyExt_toLp_sq _ hφm hHφ hf, norm_toLp_sq hg]
  exact le_of_tendsto_of_tendsto
    (ENNReal.tendsto_ofReal (hent.mono_left nhdsWithin_le_nhds))
    (ENNReal.tendsto_ofReal (hen.mono_left nhdsWithin_le_nhds)) hineq

end

end UniformLSI.Lib.ZeroHeat

end
