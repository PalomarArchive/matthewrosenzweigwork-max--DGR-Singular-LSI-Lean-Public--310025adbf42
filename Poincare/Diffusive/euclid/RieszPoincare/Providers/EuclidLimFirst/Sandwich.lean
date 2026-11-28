import RieszPoincare.Providers.EuclidLimFirst.Limit

/-!
# Localized sandwich (`pr:macroeu#cylinder-localization` + `eq:eufirst`, route deviation)

`sandwich`: for every compactly supported smooth `v` and `t > 0`, `Θ`-a.e.
`∫ loF_t dμ ≤ ∫ div v dμ − (β/2) ∬ q_v dμdμ ≤ ∫ hiF_t dμ`,
where `loF_t ≤ v·∇V ≤ hiF_t` are the semiconcavity difference quotients of the limit well.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal BoundedContinuousFunction

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail

variable {d : ℕ}

/-- `H(μ) = ∫ div v dμ − (β/2) ∬ q_v dμdμ`. -/
noncomputable def Hval (s b β : ℝ) (v : OneParticle d → OneParticle d)
    (μ : Measure (OneParticle d)) : ℝ :=
  ∫ x, divergence v x ∂μ - β / 2 * PF s b v μ

lemma hasCompactSupport_hiF {Lam : ℝ} {V : OneParticle d → ℝ} {v : OneParticle d → OneParticle d}
    (hvc : HasCompactSupport v) (t : ℝ) : HasCompactSupport (hiF Lam V v t) :=
  hvc.mono' fun x hx => subset_tsupport _ fun h => hx (hiF_eq_zero h)

lemma hasCompactSupport_loF {Lam : ℝ} {V : OneParticle d → ℝ} {v : OneParticle d → OneParticle d}
    (hvc : HasCompactSupport v) (t : ℝ) : HasCompactSupport (loF Lam V v t) :=
  hvc.mono' fun x hx => subset_tsupport _ fun h => hx (loF_eq_zero h)

section

variable {s b B lam Lam C₀ : ℝ} {N : ℕ → ℕ} {βs : ℕ → ℝ} {β : ℝ}
  {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ} {f : ∀ k, ParticleConfig d (N k) → ℝ}

lemma integrable_Kfun (hset : MacroSetting d s b B lam Lam C₀ N βs β Vs V f)
    {Θ : Measure (ProbabilityMeasure (OneParticle d))} [IsProbabilityMeasure Θ]
    (hlaw : LawLimit (fun k => testLaw d (N k) s b (βs k) (Vs k) (f k)) Θ)
    {t₀ : ℝ} (hst : s < t₀) (htd : t₀ < d)
    {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (σ : ℝ) {wl : OneParticle d → ℝ} (hwc : Continuous wl) (hws : HasCompactSupport wl) :
    Integrable (fun μ : ProbabilityMeasure (OneParticle d) =>
      Kfun s b β v σ wl (μ : Measure (OneParticle d))) Θ := by
  have hs := MacroSetting.s_pos hset
  have hb := MacroSetting.b_pos hset
  have hβ0 := MacroSetting.beta_nonneg hset
  obtain ⟨Cw, hCw⟩ := hwc.bounded_above_of_compact_support hws
  obtain ⟨Dd, hDd⟩ := (continuous_divergence hv).bounded_above_of_compact_support
    (hasCompactSupport_divergence hvc)
  set wB : OneParticle d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup wl hwc Cw hCw
  set dB : OneParticle d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (divergence v)
    (continuous_divergence hv) Dd hDd
  have hWi : Integrable (fun μ : ProbabilityMeasure (OneParticle d) =>
      ∫ x, wl x ∂(μ : Measure (OneParticle d))) Θ :=
    Integrable.of_bound (continuous_oneIntegral wB).aestronglyMeasurable Cw
      (Eventually.of_forall fun μ =>
        (norm_integral_le_of_norm_le_const (C := Cw) (Eventually.of_forall hCw)).trans (by simp))
  have hDi : Integrable (fun μ : ProbabilityMeasure (OneParticle d) =>
      ∫ x, divergence v x ∂(μ : Measure (OneParticle d))) Θ :=
    Integrable.of_bound (continuous_oneIntegral dB).aestronglyMeasurable Dd
      (Eventually.of_forall fun μ =>
        (norm_integral_le_of_norm_le_const (C := Dd) (Eventually.of_forall hDd)).trans (by simp))
  rcases hβ0.lt_or_eq with hβ | hβ
  · obtain ⟨Lv0, hLv0⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hvc hv (by simp)
    have hL : (0 : ℝ) < (Lv0 : ℝ) + 1 := by positivity
    have hvL : ∀ x y, ‖v x - v y‖ ≤ ((Lv0 : ℝ) + 1) * ‖x - y‖ := fun x y => by
      have := hLv0.norm_sub_le x y
      nlinarith [norm_nonneg (x - y)]
    have hPF := integrable_PF hs hb hst hv.continuous hvL hL
      (expected_pairEnergy_lt_top hset hβ hst htd Θ hlaw) (Θ := Θ)
    exact ((hWi.sub (hDi.sub (hPF.const_mul (β / 2)))).const_mul σ).congr
      (Eventually.of_forall fun μ => by simp [Kfun])
  · subst hβ
    exact ((hWi.sub hDi).const_mul σ).congr (Eventually.of_forall fun μ => by simp [Kfun])

/-- **Localized sandwich.** -/
theorem sandwich (hset : MacroSetting d s b B lam Lam C₀ N βs β Vs V f)
    {Θ : Measure (ProbabilityMeasure (OneParticle d))} [IsProbabilityMeasure Θ]
    (hlaw : LawLimit (fun k => testLaw d (N k) s b (βs k) (Vs k) (f k)) Θ)
    {t₀ : ℝ} (hst : s < t₀) (htd : t₀ < d)
    {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, ∫ x, loF Lam V v t x ∂(μ : Measure (OneParticle d)) ≤
        Hval s b β v (μ : Measure (OneParticle d)) ∧
      Hval s b β v (μ : Measure (OneParticle d)) ≤
        ∫ x, hiF Lam V v t x ∂(μ : Measure (OneParticle d)) := by
  have hVc := MacroSetting.V_cont hset
  have hset' := hset
  obtain ⟨-, -, -, -, ⟨-, -, -, hVs, hH, -, -, hVlim⟩, -⟩ := hset'
  have hvcont := hv.continuous
  -- upper bound
  have hhi : ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, 0 ≤ Kfun s b β v 1 (hiF Lam V v t) (μ : Measure (OneParticle d)) := by
    obtain ⟨Cw, hCw⟩ := (continuous_hiF (Lam := Lam) hVc hvcont t).bounded_above_of_compact_support
      (hasCompactSupport_hiF hvc t)
    refine ae_nonneg_of_lipTest (integrable_Kfun hset hlaw hst htd hv hvc 1
      (continuous_hiF hVc hvcont t) (hasCompactSupport_hiF hvc t)) fun Φ hΦ => ?_
    exact limit_ineq hset hlaw hst htd hΦ hv hvc (σ := 1) (by simp)
      (w := fun k => hiF Lam (Vs k) v t)
      (fun k x => by simpa using inner_le_hiF (hVs k) (hH k) v ht x)
      (fun k => continuous_hiF (hVs k).continuous hvcont t) (continuous_hiF hVc hvcont t)
      (Cw := Cw) (fun x => by rw [← Real.norm_eq_abs]; exact hCw x)
      (fun ε hε => tendsto_unif_hiF hVlim hvcont hvc ht hε)
  have hlo : ∀ᵐ (μ : ProbabilityMeasure (OneParticle d)) ∂Θ, 0 ≤ Kfun s b β v (-1) (loF Lam V v t) (μ : Measure (OneParticle d)) := by
    obtain ⟨Cw, hCw⟩ := (continuous_loF (Lam := Lam) hVc hvcont t).bounded_above_of_compact_support
      (hasCompactSupport_loF hvc t)
    refine ae_nonneg_of_lipTest (integrable_Kfun hset hlaw hst htd hv hvc (-1)
      (continuous_loF hVc hvcont t) (hasCompactSupport_loF hvc t)) fun Φ hΦ => ?_
    exact limit_ineq hset hlaw hst htd hΦ hv hvc (σ := -1) (by simp)
      (w := fun k => loF Lam (Vs k) v t)
      (fun k x => by
        have := loF_le_inner (hVs k) (hH k) v ht x
        simp only [neg_mul, one_mul, neg_le_neg_iff]; exact this)
      (fun k => continuous_loF (hVs k).continuous hvcont t) (continuous_loF hVc hvcont t)
      (Cw := Cw) (fun x => by rw [← Real.norm_eq_abs]; exact hCw x)
      (fun ε hε => tendsto_unif_loF hVlim hvcont hvc ht hε)
  filter_upwards [hhi, hlo] with μ h1 h2
  simp only [Kfun, one_mul, neg_mul, one_mul, Left.nonneg_neg_iff, sub_nonpos, sub_nonneg] at h1 h2
  exact ⟨h2, h1⟩

end

end RieszPoincare.EuclidLimFirst
