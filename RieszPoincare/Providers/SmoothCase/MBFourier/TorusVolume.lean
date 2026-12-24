module

public import RieszPoincare.Providers.SmoothCase.MBFourier.TorusMollifier

@[expose] public section

set_option autoImplicit false

/-!
# Small torus balls

* triangle inequalities for `|x| = torusDist x 0`;
* `lintegral_radial`: a radial integrand supported in `|x| < ρ ≤ 1/2` has the same integral on
  `𝕋^d` as on `ℝ^d` (the fundamental cell `(-1/2, 1/2]^d` contains the ball);
* `volume_torusBall`: `|{|x| < ρ}| = ρ^d |B_1|`; `lintegral_torusBall_rpow`:
  `∫_{|x|<ρ} |x|^{-s} = ρ^{d-s} ∫_{B_1} |z|^{-s}` (scaling), for `ρ ≤ 1/2`;
* `molT_le`: `molT r ≤ M r^{-d}` for `r ≤ 1/2`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Pointwise

namespace RieszPoincare.Providers.SmoothCase.MBFourier

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.SmoothCase.MacroBnd RieszPoincare.Providers.TorusPair

variable {d : ℕ}

local notation "𝕋" d => UnitAddTorus (Fin d)
local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Triangle inequalities -/

lemma td_add_le (x y : 𝕋 d) : torusDist (x + y) 0 ≤ torusDist x 0 + torusDist y 0 := by
  simp only [torusDist_eq, sub_zero]
  refine (norm_shortLift_le (z := shortLift d x + shortLift d y) ?_).trans (norm_add_le _ _)
  rw [torusProj_add, torusProj_shortLift, torusProj_shortLift]

lemma td_neg (x : 𝕋 d) : torusDist (-x) 0 = torusDist x 0 := by
  have h := torusDist_sub_zero (0 : 𝕋 d) x
  rw [zero_sub] at h
  rw [h, torusDist_comm, ← torusDist_sub_zero x 0, sub_zero]

lemma td_sub_le (x y : 𝕋 d) : torusDist (x - y) 0 ≤ torusDist x 0 + torusDist y 0 := by
  rw [sub_eq_add_neg, ← td_neg y]
  exact td_add_le _ _

lemma td_ge (x c : 𝕋 d) : torusDist c 0 - torusDist x 0 ≤ torusDist (x + c) 0 := by
  have := td_sub_le (x + c) x
  rw [add_sub_cancel_left] at this
  linarith

/-! ### Radial integrals on small balls -/

/-- A radial integrand supported in `|x| < ρ ≤ 1/2` integrates on `𝕋^d` as on `ℝ^d`. -/
theorem lintegral_radial {G : ℝ → ℝ≥0∞} (hG : Measurable G) {ρ : ℝ} (hρ : ρ ≤ 1 / 2)
    (hsupp : ∀ t, ρ ≤ t → G t = 0) :
    ∫⁻ x : 𝕋 d, G (torusDist x 0) = ∫⁻ z : E d, G ‖z‖ := by
  set I : Set ℝ := Ioc (-(1 / 2)) (-(1 / 2) + 1)
  have hF : Measurable fun z : E d => G ‖z‖ := hG.comp continuous_norm.measurable
  have e1 : (fun x : 𝕋 d => G (torusDist x 0)) = fun x => G ‖shortLift d x‖ :=
    funext fun x => by rw [torusDist_eq, sub_zero]
  have hF' : Measurable fun x : 𝕋 d => G ‖shortLift d x‖ := hF.comp measurable_shortLift
  rw [e1, ← measurePreserving_coverMap.lintegral_comp hF', ← Measure.restrict_pi_pi]
  have hbox : MeasurableSet (Set.univ.pi fun _ : Fin d => I) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hae : ∀ᵐ y ∂((Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict
      (Set.univ.pi fun _ => I)),
      G ‖shortLift d (coverMap d y)‖ = G ‖(WithLp.toLp 2 y : E d)‖ := by
    filter_upwards [ae_restrict_mem hbox] with y hy
    rw [norm_shortLift_coverMap fun j => hy j (mem_univ j)]
  rw [lintegral_congr_ae hae]
  have hsub : (Function.support fun y : Fin d → ℝ => G ‖(WithLp.toLp 2 y : E d)‖) ⊆
      Set.univ.pi fun _ => I := by
    intro y hy j _
    have hlt : ‖(WithLp.toLp 2 y : E d)‖ < ρ := by
      by_contra h
      push Not at h
      exact hy (hsupp _ h)
    have hj : |y j| ≤ ‖(WithLp.toLp 2 y : E d)‖ := by
      have := PiLp.norm_apply_le (WithLp.toLp 2 y : E d) j
      simpa using this
    have := abs_lt.1 (hj.trans_lt (hlt.trans_le hρ))
    simp only [I, Set.mem_Ioc]
    constructor <;> linarith [this.1, this.2]
  rw [setLIntegral_eq_of_support_subset hsub]
  exact (PiLp.volume_preserving_toLp (Fin d)).lintegral_comp hF

/-- `|{x : |x| < ρ}| = ρ^d |B_1|` for `0 < ρ ≤ 1/2`. -/
theorem volume_torusBall {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) :
    volume {x : 𝕋 d | torusDist x 0 < ρ} =
      ENNReal.ofReal (ρ ^ d) * volume (ball (0 : E d) 1) := by
  have hG : Measurable ((Iio ρ).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Iio
  have h := lintegral_radial (d := d) hG hρ (fun t ht => by
    simp [Set.indicator_of_notMem (show t ∉ Iio ρ from not_lt.2 ht)])
  have e1 : ∫⁻ x : 𝕋 d, (Iio ρ).indicator (1 : ℝ → ℝ≥0∞) (torusDist x 0) =
      volume {x : 𝕋 d | torusDist x 0 < ρ} := by
    rw [← lintegral_indicator_one (measurableSet_lt continuous_torusDist_zero.measurable
      measurable_const)]
    refine lintegral_congr fun x => ?_
    by_cases hx : torusDist x 0 < ρ <;> simp [hx]
  have e2 : ∫⁻ z : E d, (Iio ρ).indicator (1 : ℝ → ℝ≥0∞) ‖z‖ = volume (ball (0 : E d) ρ) := by
    rw [← lintegral_indicator_one measurableSet_ball]
    refine lintegral_congr fun z => ?_
    by_cases hz : ‖z‖ < ρ <;> simp [hz]
  rw [← e1, h, e2, Measure.addHaar_ball_of_pos _ _ hρ0, finrank_euclideanSpace_fin]

/-- `∫_{|x|<ρ} |x|^{-s} = ρ^{d-s} ∫_{B_1} |z|^{-s}` for `0 < ρ ≤ 1/2`, `s < d`. -/
theorem lintegral_torusBall_rpow (hd : 1 ≤ d) {s : ℝ} (hsd : s < d) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ 1 / 2) :
    ∫⁻ x : 𝕋 d, (Iio ρ).indicator (fun t => ENNReal.ofReal (t ^ (-s))) (torusDist x 0) =
      ENNReal.ofReal (ρ ^ ((d : ℝ) - s) * ∫ z in ball (0 : E d) 1, ‖z‖ ^ (-s)) := by
  have hG : Measurable ((Iio ρ).indicator (fun t : ℝ => ENNReal.ofReal (t ^ (-s)))) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Iio
  rw [lintegral_radial (d := d) hG hρ (fun t ht => Set.indicator_of_notMem
    (show t ∉ Iio ρ from not_lt.2 ht) _)]
  have hint : ∀ r : ℝ, IntegrableOn (fun z : E d => ‖z‖ ^ (-s)) (ball 0 r) := fun r => by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := s) (by simpa using hd)
      (by simpa using hsd) (ae_of_all _ fun z => ?_)
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have e1 : (fun z : E d => (Iio ρ).indicator (fun t => ENNReal.ofReal (t ^ (-s))) ‖z‖) =
      (ball (0 : E d) ρ).indicator fun z => ENNReal.ofReal (‖z‖ ^ (-s)) := by
    funext z
    by_cases hz : ‖z‖ < ρ
    · rw [Set.indicator_of_mem (show ‖z‖ ∈ Iio ρ from hz),
        Set.indicator_of_mem (show z ∈ ball (0 : E d) ρ from mem_ball_zero_iff.2 hz)]
    · rw [Set.indicator_of_notMem (show ‖z‖ ∉ Iio ρ from hz),
        Set.indicator_of_notMem (show z ∉ ball (0 : E d) ρ from fun h => hz (mem_ball_zero_iff.1 h))]
  rw [e1, lintegral_indicator measurableSet_ball,
    ← ofReal_integral_eq_lintegral_ofReal (hint ρ)
      (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  -- scaling
  have hsc := Measure.setIntegral_comp_smul_of_pos (volume : Measure (E d))
    (fun z : E d => ‖z‖ ^ (-s)) (ball (0 : E d) 1) hρ0
  have hball : ρ • ball (0 : E d) 1 = ball 0 ρ := by
    rw [_root_.smul_ball hρ0.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hρ0, mul_one]
  rw [hball, finrank_euclideanSpace_fin] at hsc
  have hlhs : ∫ x in ball (0 : E d) 1, ‖ρ • x‖ ^ (-s) =
      ρ ^ (-s) * ∫ x in ball (0 : E d) 1, ‖x‖ ^ (-s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0, Real.mul_rpow hρ0.le (norm_nonneg _)]
  rw [hlhs, smul_eq_mul] at hsc
  have hρd : (0 : ℝ) < ρ ^ d := pow_pos hρ0 d
  have : ∫ x in ball (0 : E d) ρ, ‖x‖ ^ (-s) =
      ρ ^ d * (ρ ^ (-s) * ∫ x in ball (0 : E d) 1, ‖x‖ ^ (-s)) := by
    rw [hsc]; field_simp
  rw [this, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hρ0, ← sub_eq_add_neg]

/-! ### Sup bound for the torus mollifiers -/

/-- `molT r ≤ M r^{-d}` for `0 < r ≤ 1/2`. -/
theorem exists_molT_le : ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ x : 𝕋 d,
    molT d r x ≤ M * (r ^ d)⁻¹ := by
  set V := (volume (ball (0 : E d) 1)).toReal with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  refine ⟨8 ^ d / V, by positivity, fun r hr hr2 x => ?_⟩
  have hr8 : 0 < r / 8 := by positivity
  -- lower bound for the normalization
  have hZ : (r / 8) ^ d * V ≤ ∫ z, bumpT d r z := by
    have hvol := volume_torusBall (d := d) hr8 (by linarith)
    have hle : ∫⁻ z : 𝕋 d, {x : 𝕋 d | torusDist x 0 < r / 8}.indicator 1 z ≤
        ∫⁻ z, ENNReal.ofReal (bumpT d r z) := by
      refine lintegral_mono fun z => ?_
      by_cases hz : torusDist z 0 < r / 8
      · rw [Set.indicator_of_mem (show z ∈ {x : 𝕋 d | torusDist x 0 < r / 8} from hz),
          bumpT_eq_one hr hz]
        simp
      · rw [Set.indicator_of_notMem (show z ∉ {x : 𝕋 d | torusDist x 0 < r / 8} from hz)]
        exact zero_le
    rw [lintegral_indicator_one (measurableSet_lt continuous_torusDist_zero.measurable
      measurable_const), hvol, ← ofReal_integral_eq_lintegral_ofReal (integrable_bumpT r)
      (ae_of_all _ fun z => bumpT_nonneg r z)] at hle
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun z => bumpT_nonneg r z)] at this
  have hb1 : bumpT d r x ≤ 1 := Ann.chi_le_one _
  have hZpos : 0 < (r / 8) ^ d * V := by positivity
  unfold molT
  calc (∫ z, bumpT d r z)⁻¹ * bumpT d r x ≤ ((r / 8) ^ d * V)⁻¹ * 1 := by
        refine mul_le_mul (inv_anti₀ hZpos hZ) hb1 (bumpT_nonneg r x) (by positivity)
    _ = 8 ^ d / V * (r ^ d)⁻¹ := by rw [div_pow]; field_simp

end RieszPoincare.Providers.SmoothCase.MBFourier
