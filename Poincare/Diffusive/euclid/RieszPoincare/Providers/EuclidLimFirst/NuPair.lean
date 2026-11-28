import RieszPoincare.Providers.EuclidLimFirst.Setting

/-!
# The `ν_N`-level diagonal error (`pr:macroeu#diagonal-error`, L2672–L2685, L2758–L2761)

`β E_ν |PF(μ_N) − PFr(μ_N)| ≤ b s L r^{t−s} · (β/N²) E_P[f² ∑_{i≠j}|xᵢ−xⱼ|^{-t}]`, the right
side being controlled by `eq:eumoment` (`euMoment`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal BoundedContinuousFunction

namespace RieszPoincare.EuclidLimFirst

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidMacro RieszPoincare.WholeTail
  RieszPoincare.EuclidIBP

variable {d : ℕ}

lemma measurable_distinctPairSum {n : ℕ} (t : ℝ) :
    Measurable (distinctPairSum (d := d) (N := n) t) := by
  unfold distinctPairSum
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  split_ifs
  · exact ((continuous_particlePosition i).sub
      (continuous_particlePosition j)).norm.measurable.pow_const _
  · exact measurable_const

lemma distinctPairSum_nonneg {n : ℕ} (t : ℝ) (X : ParticleConfig d n) :
    0 ≤ distinctPairSum t X := by
  unfold distinctPairSum
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

/-- Pointwise empirical diagonal error. -/
lemma abs_PF_sub_PFr_empirical_le {n : ℕ} (hn : 0 < n) {s b L t r : ℝ} (hs : 0 < s)
    (hb : 0 ≤ b) (hst : s ≤ t) {v : OneParticle d → OneParticle d}
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L) (hr : 0 < r)
    {X : ParticleConfig d n} :
    |PF s b v (empiricalProb X) - PFr s b v r (empiricalProb X)| ≤
      b * s * L * r ^ (t - s) * ((n : ℝ)⁻¹ ^ 2 * distinctPairSum t X) := by
  unfold PF PFr
  rw [integral_prod_empirical hn, integral_prod_empirical hn, ← mul_sub,
    ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hc : 0 ≤ b * s * L * r ^ (t - s) := by
    have := Real.rpow_nonneg hr.le (t - s)
    exact mul_nonneg (mul_nonneg (mul_nonneg hb hs.le) hL) this
  calc (n : ℝ)⁻¹ ^ 2 * |∑ i : Fin n, ∑ j : Fin n,
        (pairForce s b v (ParticlePosition X i, ParticlePosition X j) -
          pfR s b v r (ParticlePosition X i, ParticlePosition X j))|
      ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          (b * s * L * r ^ (t - s) * (if i ≠ j then
            ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) else 0)) := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        by_cases hij : i = j
        · subst hij; simp [pfR]
        · simp only [ne_eq, hij, not_false_eq_true, if_true]
          exact abs_pairForce_sub_pfR_le hs hb hst hv hL hr _
    _ = b * s * L * r ^ (t - s) * ((n : ℝ)⁻¹ ^ 2 * distinctPairSum t X) := by
        unfold distinctPairSum
        simp_rw [← Finset.mul_sum]
        ring

/-- `β E_ν|PF − PFr| ≤ b s L r^{t−s} (β/N²) E_P[f² ∑_{i≠j}|xᵢ−xⱼ|^{-t}]`. -/
lemma pairErr_le {n : ℕ} (hn : 0 < n) {s b β L t r : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hβ : 0 ≤ β) (hst : s ≤ t) {V : OneParticle d → ℝ} (hVc : Continuous V)
    {f : ParticleConfig d n → ℝ} (hfm : Measurable f) {v : OneParticle d → OneParticle d}
    (hv : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L) (hr : 0 < r) :
    ENNReal.ofReal β * ∫⁻ X, ENNReal.ofReal
        |PF s b v (empiricalProb X) - PFr s b v r (empiricalProb X)| ∂(testLaw d n s b β V f)
      ≤ ENNReal.ofReal (b * s * L * r ^ (t - s)) * (ENNReal.ofReal (β / (n : ℝ) ^ 2) *
        ∫⁻ X, ENNReal.ofReal (f X ^ 2 * distinctPairSum t X) ∂(macroLaw d n s b β V)) := by
  rcases hβ.lt_or_eq with hβ | hβ
  swap
  · subst hβ; simp
  set P := macroLaw d n s b β V
  have hPg : P = GibbsLaw (N := n) (ReferenceLaw V (fun _ => 1)) s (β * b * s) 0 := rfl
  have hc : 0 ≤ b * s * L * r ^ (t - s) := by
    have := Real.rpow_nonneg hr.le (t - s)
    exact mul_nonneg (mul_nonneg (mul_nonneg hb.le hs.le) hL) this
  have hDm := measurable_distinctPairSum (d := d) (n := n) t
  have hν : testLaw d n s b β V f = P.withDensity fun X => ENNReal.ofReal (f X ^ 2) := rfl
  calc ENNReal.ofReal β * ∫⁻ X, ENNReal.ofReal
        |PF s b v (empiricalProb X) - PFr s b v r (empiricalProb X)| ∂(testLaw d n s b β V f)
      ≤ ENNReal.ofReal β * ∫⁻ X, ENNReal.ofReal (b * s * L * r ^ (t - s) *
          ((n : ℝ)⁻¹ ^ 2 * distinctPairSum t X)) ∂(testLaw d n s b β V f) := by
        gcongr
        exact abs_PF_sub_PFr_empirical_le hn hs hb.le hst hv hL hr
    _ = ENNReal.ofReal β * (ENNReal.ofReal (b * s * L * r ^ (t - s)) *
          ENNReal.ofReal ((n : ℝ)⁻¹ ^ 2) *
          ∫⁻ X, ENNReal.ofReal (f X ^ 2 * distinctPairSum t X) ∂P) := by
        congr 1
        have hgm : Measurable fun X => ENNReal.ofReal (b * s * L * r ^ (t - s) *
            ((n : ℝ)⁻¹ ^ 2 * distinctPairSum t X)) :=
          Measurable.ennreal_ofReal (measurable_const.mul (measurable_const.mul hDm) :
            Measurable fun X => b * s * L * r ^ (t - s) * ((n : ℝ)⁻¹ ^ 2 * distinctPairSum t X))
        rw [hν, lintegral_withDensity_eq_lintegral_mul _ (hfm.pow_const 2).ennreal_ofReal hgm,
          ← lintegral_const_mul (f := fun X => ENNReal.ofReal (f X ^ 2 * distinctPairSum t X)) _
            ((hfm.pow_const 2).mul hDm).ennreal_ofReal]
        refine lintegral_congr fun X => ?_
        simp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (sq_nonneg (f X)), ← ENNReal.ofReal_mul hc,
          ← ENNReal.ofReal_mul (mul_nonneg hc (by positivity))]
        congr 1; ring
    _ = _ := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul hβ.le, ← inv_pow]
        ring

end RieszPoincare.EuclidLimFirst
