import RieszPoincare.Providers.WholeTail.WholeTailReduction
import RieszPoincare.Providers.WholeTail.OutwardDriftBounds
import RieszPoincare.Providers.WholeTail.Kraichnan.EnvelopeFields
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Local integrability of `|x_i − x_j|^{-t}` (`t < d`) under the Gibbs law

For `i ≠ j`, `t < d` and a continuous compactly supported `g`,
`X ↦ g(X) |x_i − x_j|^{-t}` is `P`-integrable (`integrable_gibbs_mul_rpow`).  The Gibbs law has a
continuous density against `configHaar = (Lebesgue)^{⊗N}`; Tonelli in the `i`-th particle and the
local integrability of `|u|^{-t}` on `ℝ^d` do the rest.  Used to dominate the high-frequency error
in the removal of the frequency cutoff (source L2158–L2163).
-/

open MeasureTheory Set Filter Topology RieszPoincare.EuclidIBP
open scoped ENNReal

namespace RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma lintegral_ball_rpow_lt_top {t : ℝ} (ht : t < ((n + 1 : ℕ) : ℝ)) (R : ℝ) :
    ∫⁻ u : E n, (Metric.closedBall (0 : E n) R).indicator
      (fun u => ENNReal.ofReal (‖u‖ ^ (-t))) u < ∞ := by
  have hI : IntegrableOn (fun u : E n => ‖u‖ ^ (-t)) (Metric.ball 0 (R + 1)) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := t) (by simp) (by simpa using ht)
      (Eventually.of_forall fun u => ?_) (by fun_prop : Measurable fun u : E n => ‖u‖ ^ (-t)).aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
  have hfin := hI.hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin
  refine lt_of_le_of_lt ?_ hfin
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
  refine lintegral_mono fun u => ?_
  by_cases hu : u ∈ Metric.closedBall (0 : E n) R
  · have hu' : u ∈ Metric.ball (0 : E n) (R + 1) := by
      simp only [Metric.mem_closedBall, Metric.mem_ball] at hu ⊢; linarith
    rw [indicator_of_mem hu, indicator_of_mem hu', Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (by positivity)]
  · rw [indicator_of_notMem hu]; exact zero_le

/-- Tonelli bound: `∫_{all |Y_l| ≤ R} |Y_i − Y_j|^{-t} dY < ∞` for `i ≠ j`, `t < d`. -/
lemma lintegral_box_rpow_lt_top {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j) {t : ℝ}
    (ht : t < ((n + 1 : ℕ) : ℝ)) (R : ℝ) :
    ∫⁻ Y, (Set.pi univ fun _ => Metric.closedBall (0 : E n) R).indicator
        (fun Y : Fin (m + 1) → E n => ENNReal.ofReal (‖Y i - Y j‖ ^ (-t))) Y
      ∂(Measure.pi fun _ => (volume : Measure (E n))) < ∞ := by
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E n) i
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure (E n)))
    i).symm e
  set box' : Set (Fin m → E n) := Set.pi univ fun _ => Metric.closedBall (0 : E n) R
  set A := ∫⁻ u : E n, (Metric.closedBall (0 : E n) (R + R)).indicator
      (fun u => ENNReal.ofReal (‖u‖ ^ (-t))) u
  have hA : A < ∞ := lintegral_ball_rpow_lt_top ht (R + R)
  set G : (E n) × (Fin m → E n) → ℝ≥0∞ := fun p =>
    box'.indicator (fun _ => 1) p.2 *
      (Metric.closedBall (0 : E n) R).indicator
        (fun y => ENNReal.ofReal (‖y - p.2 j'‖ ^ (-t))) p.1
  have hGm : Measurable G := by
    refine (measurable_const.indicator (MeasurableSet.univ_pi fun _ =>
      Metric.isClosed_closedBall.measurableSet)).comp measurable_snd |>.mul ?_
    refine Measurable.ite (Metric.isClosed_closedBall.measurableSet.preimage measurable_fst)
      ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [hmp.lintegral_map_equiv]
  calc ∫⁻ p, (Set.pi univ fun _ => Metric.closedBall (0 : E n) R).indicator
          (fun Y : Fin (m + 1) → E n => ENNReal.ofReal (‖Y i - Y (i.succAbove j')‖ ^ (-t)))
          (e.symm p) ∂((volume : Measure (E n)).prod (Measure.pi fun _ => volume))
      ≤ ∫⁻ p, G p ∂((volume : Measure (E n)).prod (Measure.pi fun _ => volume)) := by
        refine lintegral_mono fun p => ?_
        by_cases hp : e.symm p ∈ Set.pi univ fun _ => Metric.closedBall (0 : E n) R
        · rw [indicator_of_mem hp]
          have hy : p.1 ∈ Metric.closedBall (0 : E n) R := by
            have := hp i (mem_univ _); simpa [e] using this
          have hr : p.2 ∈ box' := fun l _ => by
            have := hp (i.succAbove l) (mem_univ _); simpa [e] using this
          simp only [G, indicator_of_mem hr, indicator_of_mem hy, one_mul]
          simp [e]
        · rw [indicator_of_notMem hp]; exact zero_le
    _ = ∫⁻ r, ∫⁻ y, G (y, r) ∂volume ∂(Measure.pi fun _ => volume) := lintegral_prod_symm' G hGm
    _ ≤ ∫⁻ r, box'.indicator (fun _ => A) r ∂(Measure.pi fun _ => volume) := by
        refine lintegral_mono fun r => ?_
        by_cases hr : r ∈ box'
        · simp only [G, indicator_of_mem hr, one_mul]
          have hrj : ‖r j'‖ ≤ R := by have := hr j' (mem_univ _); simpa using this
          calc ∫⁻ y, (Metric.closedBall (0 : E n) R).indicator
                (fun y => ENNReal.ofReal (‖y - r j'‖ ^ (-t))) y
              ≤ ∫⁻ y, (Metric.closedBall (0 : E n) (R + R)).indicator
                (fun u => ENNReal.ofReal (‖u‖ ^ (-t))) (y - r j') := by
                refine lintegral_mono fun y => ?_
                by_cases hy : y ∈ Metric.closedBall (0 : E n) R
                · have hy' : y - r j' ∈ Metric.closedBall (0 : E n) (R + R) := by
                    simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
                    exact (norm_sub_le _ _).trans (add_le_add hy hrj)
                  rw [indicator_of_mem hy, indicator_of_mem hy']
                · rw [indicator_of_notMem hy]; exact zero_le
            _ = A := lintegral_sub_right_eq_self _ _
        · simp [G, indicator_of_notMem hr]
    _ = A * (Measure.pi fun _ => (volume : Measure (E n))) box' := by
        rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ =>
          Metric.isClosed_closedBall.measurableSet)]
    _ < ∞ := by
        refine ENNReal.mul_lt_top hA ?_
        rw [Measure.pi_pi]
        exact ENNReal.prod_lt_top fun _ _ => measure_closedBall_lt_top

/-- **`g(X)|x_i − x_j|^{-t}` is `P`-integrable** for `i ≠ j`, `t < d`, `g` continuous with compact
support. -/
theorem integrable_gibbs_mul_rpow {N : ℕ} (hN : 0 < N) {s coupling : ℝ} (hs : 0 < s)
    (hc : 0 ≤ coupling) {V : OneParticle (n + 1) → ℝ} (hV : ContDiff ℝ 1 V)
    {g : ParticleConfig (n + 1) N → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    {i j : Fin N} (hij : i ≠ j) {t : ℝ} (ht : t < ((n + 1 : ℕ) : ℝ)) :
    Integrable (fun X => g X * ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t))
      (GibbsLaw (N := N) (ReferenceLaw V (fun _ => 1)) s coupling 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hρ : ContDiff ℝ 1 (gibbsDensity (n + 1) (m + 1) V s coupling) :=
    contDiff_gibbsDensity hV hs hc hN
  rw [gibbsLaw_eq_withDensity V hV.continuous hs hc hN,
    integrable_withDensity_ofReal hρ.continuous.measurable (gibbsDensity_nonneg V s coupling)]
  set q := fun X => gibbsDensity (n + 1) (m + 1) V s coupling X * g X
  have hq : Continuous q := hρ.continuous.mul hg
  have hqc : HasCompactSupport q := hgc.mul_left
  obtain ⟨Cq, hCq⟩ := hq.bounded_above_of_compact_support hqc
  obtain ⟨R, hR⟩ := hqc.isCompact.isBounded.subset_closedBall 0
  have hmeas : AEStronglyMeasurable (fun X : ParticleConfig (n + 1) (m + 1) =>
      gibbsDensity (n + 1) (m + 1) V s coupling X * (g X *
        ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t))) (configHaar (n + 1) (m + 1)) := by
    have : Measurable fun X : ParticleConfig (n + 1) (m + 1) =>
        ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-t) :=
      ((posCLM (n + 1) (m + 1) i).continuous.sub
        (posCLM (n + 1) (m + 1) j).continuous).norm.measurable.pow_const _
    exact (hρ.continuous.measurable.mul (hg.measurable.mul this)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  set e := (configEquiv (n + 1) (m + 1)).toHomeomorph.toMeasurableEquiv
  have hconf : configHaar (n + 1) (m + 1) =
      Measure.map e (Measure.pi fun _ => (volume : Measure (E n))) := rfl
  rw [hconf, lintegral_map_equiv]
  -- domination by `Cq · 1_{box} |Y_i − Y_j|^{-t}`
  calc ∫⁻ Y, ‖gibbsDensity (n + 1) (m + 1) V s coupling (e Y) * (g (e Y) *
          ‖ParticlePosition (e Y) i - ParticlePosition (e Y) j‖ ^ (-t))‖ₑ
          ∂(Measure.pi fun _ => (volume : Measure (E n)))
      ≤ ∫⁻ Y, ENNReal.ofReal Cq * (Set.pi univ fun _ => Metric.closedBall (0 : E n) R).indicator
          (fun Y : Fin (m + 1) → E n => ENNReal.ofReal (‖Y i - Y j‖ ^ (-t))) Y
          ∂(Measure.pi fun _ => (volume : Measure (E n))) := by
        refine lintegral_mono fun Y => ?_
        have hpos : ∀ l, ParticlePosition (e Y) l = Y l := fun l => by
          ext k; rfl
        simp only [hpos]
        by_cases hY : e Y ∈ tsupport q
        · have hbox : Y ∈ Set.pi univ fun _ => Metric.closedBall (0 : E n) R := by
            intro l _
            have hX := hR hY
            simp only [Metric.mem_closedBall, dist_zero_right] at hX ⊢
            rw [← hpos l]
            calc ‖ParticlePosition (e Y) l‖ = ‖posCLM (n + 1) (m + 1) l (e Y)‖ := rfl
              _ ≤ ‖e Y‖ := by
                  have h2 := norm_sq_config (e Y)
                  have h3 : ‖ParticlePosition (e Y) l‖ ^ 2 ≤ ‖e Y‖ ^ 2 := by
                    rw [h2]
                    exact Finset.single_le_sum (f := fun l => ‖ParticlePosition (e Y) l‖ ^ 2)
                      (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
                  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h3
              _ ≤ R := hX
          rw [indicator_of_mem hbox, ← mul_assoc, enorm_mul, Real.enorm_eq_ofReal_abs,
            Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤
            ‖Y i - Y j‖ ^ (-t))]
          exact mul_le_mul_left
            (ENNReal.ofReal_le_ofReal (by simpa [q, Real.norm_eq_abs] using hCq (e Y))) _
        · have : q (e Y) = 0 := image_eq_zero_of_notMem_tsupport hY
          simp only [q] at this
          rw [← mul_assoc, this, zero_mul, enorm_zero]; exact zero_le
    _ = ENNReal.ofReal Cq * ∫⁻ Y, (Set.pi univ fun _ => Metric.closedBall (0 : E n) R).indicator
          (fun Y : Fin (m + 1) → E n => ENNReal.ofReal (‖Y i - Y j‖ ^ (-t))) Y
          ∂(Measure.pi fun _ => (volume : Measure (E n))) := by
        rw [lintegral_const_mul]
        refine Measurable.indicator ?_ (MeasurableSet.univ_pi fun _ =>
          Metric.isClosed_closedBall.measurableSet)
        exact ENNReal.measurable_ofReal.comp (by fun_prop)
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_box_rpow_lt_top hij ht R)

end RieszPoincare.WholeTail.Kraichnan
