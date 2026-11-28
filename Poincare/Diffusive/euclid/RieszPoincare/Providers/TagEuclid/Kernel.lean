import Tablet.OneParticle

/-!
# Local integrability of the Euclidean Riesz kernel against a probability density

Part of `sec:model#kernel-regularity-euclid`: for `0 ≤ s < d`, the convolution
`y ↦ ‖x - y‖^{-s} q y` is integrable for a.e. `x` whenever `q ∈ L¹`, `q ≥ 0`.
(Needed so that the hypothesis `∫ y, bds * ‖x - y‖ ^ (-s) * q y ≤ K` is not a junk value.)
-/

set_option autoImplicit false

open MeasureTheory Metric
open scoped ENNReal

namespace RieszPoincare.Providers.TagEuclid

theorem integrableOn_ball_rpow_neg {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hsd : s < d) :
    IntegrableOn (fun z : OneParticle d => ‖z‖ ^ (-s)) (ball 0 1) volume := by
  have hfr : Module.finrank ℝ (OneParticle d) = d := finrank_euclideanSpace_fin
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := s) (by rw [hfr]; exact hd)
    (by rw [hfr]; exact hsd) (Filter.Eventually.of_forall fun z => ?_)
    (measurable_norm.pow_const _).aestronglyMeasurable
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]

theorem rpow_neg_le_one_add_indicator {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (z : OneParticle d) :
    ‖z‖ ^ (-s) ≤ 1 + (ball (0 : OneParticle d) 1).indicator (fun z => ‖z‖ ^ (-s)) z := by
  by_cases hz : z ∈ ball (0 : OneParticle d) 1
  · rw [Set.indicator_of_mem hz]; linarith
  · rw [Set.indicator_of_notMem hz, add_zero]
    rw [mem_ball, dist_zero_right, not_lt] at hz
    exact Real.rpow_le_one_of_one_le_of_nonpos hz (by linarith)

/-- For a.e. `x`, `y ↦ ‖x - y‖^{-s} q y` is integrable (`0 ≤ s < d`, `q ∈ L¹`, `q ≥ 0`). -/
theorem ae_integrable_rpow_neg_mul {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hsd : s < d)
    (q : OneParticle d → ℝ) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (hqi : Integrable q) :
    ∀ᵐ x : OneParticle d, Integrable (fun y => ‖x - y‖ ^ (-s) * q y) := by
  set k1 : OneParticle d → ℝ := (ball (0 : OneParticle d) 1).indicator (fun z => ‖z‖ ^ (-s))
  have hk1m : Measurable k1 :=
    (measurable_norm.pow_const _).indicator measurableSet_ball
  have hk1i : Integrable k1 :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_ball_rpow_neg hd hsd)
  have hk10 : ∀ z, 0 ≤ k1 z := fun z => Set.indicator_nonneg
    (fun z _ => Real.rpow_nonneg (norm_nonneg _) _) z
  set I : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (k1 z)
  have hI : I ≠ ⊤ := by
    have := hk1i.lintegral_lt_top
    exact this.ne
  set J : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (q y)
  have hJ : J ≠ ⊤ := hqi.lintegral_lt_top.ne
  have hmeas2 : Measurable (Function.uncurry fun (x y : OneParticle d) =>
      ENNReal.ofReal (k1 (x - y)) * ENNReal.ofReal (q y)) :=
    (hk1m.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal.mul
      (hqm.comp measurable_snd).ennreal_ofReal
  have htot : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (k1 (x - y)) * ENNReal.ofReal (q y) ≠ ⊤ := by
    rw [lintegral_lintegral_swap hmeas2.aemeasurable]
    have : ∀ y : OneParticle d, ∫⁻ x, ENNReal.ofReal (k1 (x - y)) * ENNReal.ofReal (q y) =
        I * ENNReal.ofReal (q y) := by
      intro y
      have hm : Measurable fun x : OneParticle d => ENNReal.ofReal (k1 (x - y)) :=
        (hk1m.comp (f := fun x => x - y) (by fun_prop)).ennreal_ofReal
      rw [lintegral_mul_const _ hm]
      congr 1
      exact lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (k1 z)) y
    simp_rw [this]
    rw [lintegral_const_mul _ hqm.ennreal_ofReal]
    exact ENNReal.mul_ne_top hI hJ
  have hfin := ae_lt_top (hmeas2.lintegral_prod_right') htot
  filter_upwards [hfin] with x hx
  refine ⟨((measurable_const.sub measurable_id).norm.pow_const _ |>.mul hqm).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hq0 y))]
  calc ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s) * q y)
      ≤ ∫⁻ y, (ENNReal.ofReal (q y) + ENNReal.ofReal (k1 (x - y)) * ENNReal.ofReal (q y)) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (hk10 _), ← ENNReal.ofReal_add (hq0 y)
          (mul_nonneg (hk10 _) (hq0 y))]
        refine ENNReal.ofReal_le_ofReal ?_
        have := rpow_neg_le_one_add_indicator hs (x - y)
        nlinarith [hq0 y]
    _ = J + ∫⁻ y, ENNReal.ofReal (k1 (x - y)) * ENNReal.ofReal (q y) := by
        rw [lintegral_add_left hqm.ennreal_ofReal]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hJ.lt_top, hx⟩

end RieszPoincare.Providers.TagEuclid
