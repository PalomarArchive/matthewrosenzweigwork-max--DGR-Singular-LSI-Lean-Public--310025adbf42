module

public import RieszPoincare.Providers.TorusCrs.HeatLemmas

@[expose] public section

/-!
# Smoothness of the remainder pieces near the origin (TorusCrs)

* `farIntegral`: the short-time (`0 < t ≤ 1`) Gaussian lattice images with `n ≠ 0`
  (piece R₂ of SC-1), smooth on `ball 0 (3/4)`;
* `longGauss`: the long-time (`t > 1`) Euclidean Gaussian (piece R₁ of SC-1), smooth on `ℝ^d`.
-/

open MeasureTheory Set Function Filter
open scoped ContDiff Topology

namespace RieszPoincare.Providers.TorusCrs

/-- Lattice images with the `n = 0` image removed. -/
noncomputable def farImage {d : ℕ} (α : ℝ) (n : Fin d → ℤ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if n = 0 then 0 else image α n t y

theorem farImage_smooth {d : ℕ} (α : ℝ) (n : Fin d → ℤ) (t : ℝ) :
    ContDiff ℝ ∞ (farImage α n t) := by
  by_cases hn : n = 0
  · have : farImage α n t = fun _ => (0 : ℝ) := by funext y; simp [farImage, hn]
    rw [this]; exact contDiff_const
  · have : farImage α n t = image α n t := by funext y; simp [farImage, hn]
    rw [this]; exact image_smooth α n t

theorem farImage_exp_joint_smooth {d : ℕ} (α : ℝ) (n : Fin d → ℤ) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) => farImage α n (Real.exp p.1) p.2) := by
  by_cases hn : n = 0
  · simp only [farImage, hn, if_true]; exact contDiff_const
  · simp only [farImage, hn, if_false]; exact image_exp_joint_smooth α n

set_option maxHeartbeats 1000000 in
theorem farImage_product_derivative_measurable (d : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (m : ℕ) :
    AEStronglyMeasurable (fun p : ℝ × (Fin d → ℤ) => iteratedFDeriv ℝ m (farImage α p.2 p.1) y)
      (μ d) := by
  letI : MeasurableSpace (EuclideanSpace ℝ (Fin d)[×m]→L[ℝ]ℝ) := borel _
  letI : BorelSpace (EuclideanSpace ℝ (Fin d)[×m]→L[ℝ]ℝ) := ⟨rfl⟩
  have hbranch (n : Fin d → ℤ) : StronglyMeasurable (fun t : ℝ =>
      iteratedFDeriv ℝ m (farImage α n (Real.exp (Real.log t))) y) := by
    have hc := (partial_iterated_smooth
      (fun u : ℝ => farImage α n (Real.exp u)) (farImage_exp_joint_smooth α n) m).continuous
    exact hc.stronglyMeasurable.comp_measurable (Real.measurable_log.prodMk (measurable_const (a := y)))
  have hm : StronglyMeasurable (fun p : ℝ × (Fin d → ℤ) =>
      iteratedFDeriv ℝ m (farImage α p.2 (Real.exp (Real.log p.1))) y) := by
    apply stronglyMeasurable_iff_measurable_separable.mpr
    constructor
    · exact measurable_from_prod_countable_left (fun n => (hbranch n).measurable)
    · have hs := TopologicalSpace.IsSeparable.iUnion (fun n => (hbranch n).isSeparable_range)
      apply hs.mono
      rintro _ ⟨⟨t, n⟩, rfl⟩
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_range_self t⟩
  have hpos : ∀ᵐ p : ℝ × (Fin d → ℤ) ∂μ d, 0 < p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Filter.Eventually.of_forall (fun n => ht.1)
  apply hm.aestronglyMeasurable.congr
  filter_upwards [hpos] with p hp
  rw [Real.exp_log hp]

theorem latticePoint_norm_ge_one {d : ℕ} (n : Fin d → ℤ) (hn : n ≠ 0) :
    1 ≤ ‖latticePoint n‖ := by
  obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hn (funext h)
  have h1 : (1 : ℝ) ≤ (n j : ℝ) ^ 2 := by
    have h0 := Int.one_le_abs hj
    have : (1 : ℤ) ≤ (n j) ^ 2 := by nlinarith [sq_abs (n j)]
    exact_mod_cast this
  have h2 : (n j : ℝ) ^ 2 ≤ ∑ i, (n i : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have h3 := lattice_norm_sq n
  nlinarith [norm_nonneg (latticePoint n)]

theorem far_separation {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (hz : ‖z‖ ≤ 3 / 4)
    (n : Fin d → ℤ) (hn : n ≠ 0) : 1 / 4 ≤ ‖z + latticePoint n‖ := by
  have h1 := latticePoint_norm_ge_one n hn
  have h2 : ‖latticePoint n‖ ≤ ‖z + latticePoint n‖ + ‖z‖ := by
    have := norm_sub_le (z + latticePoint n) z
    simp only [add_sub_cancel_left] at this
    exact this
  linarith

theorem farImage_local_dominated (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)) (m : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ × (Fin d → ℤ) → ℝ, Integrable b (μ d) ∧
      ∀ᵐ p : ℝ × (Fin d → ℤ) ∂μ d, ∀ z ∈ Metric.ball x ρ,
        ‖iteratedFDeriv ℝ m (farImage α p.2 p.1) z‖ ≤ b p := by
  have hx' : ‖x‖ < 3 / 4 := by simpa using hx
  have hδ : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨3 / 4 - ‖x‖, by linarith, (fun p => (m.factorial : ℝ) * (4 * ((3/4:ℝ) + 1) ^ 2) ^ m *
    timeBound d α (1/4:ℝ) m p.1 * latticeBound d (3/4:ℝ) (1/4:ℝ) m p.2), joint_bound_integrable d α (3/4:ℝ) (1/4:ℝ) hδ m, ?_⟩
  have ht : ∀ᵐ p : ℝ × (Fin d → ℤ) ∂μ d, p.1 ∈ Ioc 0 1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Filter.Eventually.of_forall (fun n => ht)
  filter_upwards [ht] with p hp
  intro z hz
  have hzR : ‖z‖ ≤ (3/4:ℝ) := by
    have h1 : dist z x < 3 / 4 - ‖x‖ := hz
    rw [dist_eq_norm] at h1
    have := norm_le_insert' z x
    have h2 : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
      have := norm_add_le (z - x) x
      simpa using this
    linarith
  have hb0 : 0 ≤ (m.factorial : ℝ) * (4 * ((3/4:ℝ) + 1) ^ 2) ^ m *
      timeBound d α (1/4:ℝ) m p.1 * latticeBound d (3/4:ℝ) (1/4:ℝ) m p.2 := by
    have : 0 < p.1 := hp.1
    simp only [timeBound, latticeBound]
    positivity
  by_cases hn : p.2 = 0
  · have : farImage α p.2 p.1 = fun _ => (0 : ℝ) := by funext y; simp [farImage, hn]
    rw [this, iteratedFDeriv_fun_zero]
    simpa using hb0
  · have : farImage α p.2 p.1 = image α p.2 p.1 := by funext y; simp [farImage, hn]
    rw [this]
    have hb := image_derivative_local_bound α z p.2 (3/4:ℝ) (1/4:ℝ) p.1 (by norm_num) hδ hzR
      (far_separation z hzR p.2 hn) hp.1 hp.2 m
    calc
      _ ≤ (p.1 ^ (α - 1) * (4 * Real.pi * p.1) ^ (-(d : ℝ) / 2)) *
          ((m.factorial : ℝ) * (4 * ((3/4:ℝ) + 1) ^ 2) ^ m * (p.1⁻¹) ^ m * Real.exp (-(1/4:ℝ) ^ 2 / (8 * p.1)) *
            (Real.exp (-((1/4:ℝ) ^ 2 / (16 * ((1/4:ℝ) ^ 2 + (3/4:ℝ) ^ 2 + 1))) * (∑ j, (p.2 j : ℝ) ^ 2)) *
              (1 + ∑ j, (p.2 j : ℝ) ^ 2) ^ m)) := hb
      _ = _ := by dsimp [timeBound, latticeBound]; ring

/-- Piece R₂ of SC-1: the far lattice images over `0 < t ≤ 1`. -/
noncomputable def farIntegral (d : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ p : ℝ × (Fin d → ℤ), farImage α p.2 p.1 y ∂μ d

theorem farIntegral_smooth (d : ℕ) (α : ℝ) :
    ContDiffOn ℝ ∞ (farIntegral d α) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)) := by
  apply DominatedSmoothIntegral (μ d) _ Metric.isOpen_ball (fun y p => farImage α p.2 p.1 y)
  · exact Filter.Eventually.of_forall (fun p => farImage_smooth α p.2 p.1)
  · intro m y _
    exact farImage_product_derivative_measurable d α y m
  · intro y hy m
    exact farImage_local_dominated d α y hy m

theorem farImage_integrable (d : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)) :
    Integrable (fun p : ℝ × (Fin d → ℤ) => farImage α p.2 p.1 y) (μ d) := by
  obtain ⟨ρ, hρ, b, hbi, hb⟩ := farImage_local_dominated d α y hy 0
  have hm := farImage_product_derivative_measurable d α y 0
  simp only [norm_iteratedFDeriv_zero] at hb
  have hmeas : AEStronglyMeasurable (fun p : ℝ × (Fin d → ℤ) => farImage α p.2 p.1 y) (μ d) := by
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply] using
      (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).continuous.comp_aestronglyMeasurable hm
  apply hbi.mono' hmeas
  filter_upwards [hb] with p hp
  exact hp y (Metric.mem_ball_self hρ)

theorem latticePoint_zero {d : ℕ} : latticePoint (0 : Fin d → ℤ) = 0 := by
  ext j; simp [latticePoint]

theorem gaussian_largetime_derivative_bound {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a x : E) (t : ℝ) (ht : 1 ≤ t) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y : E => Real.exp (-‖y + a‖ ^ 2 / (4 * t))) x‖ ≤
      (m.factorial : ℝ) * (2 * (‖x + a‖ + 1) ^ 2) ^ m := by
  have heq : (fun y : E => Real.exp (-‖y + a‖ ^ 2 / (4 * t))) =
      (fun y : E => Real.exp (-(1 / (4 * t)) * ‖y + a‖ ^ 2)) := by
    funext y; congr 1; ring
  rw [heq]
  have hm : max (1 / (4 * t)) 1 = 1 :=
    max_eq_right (by rw [div_le_one (by positivity)]; linarith)
  have hb := exponential_square_bound a x (1 / (4 * t)) (by positivity) m
  rw [hm, mul_one] at hb
  have he : Real.exp (-(1 / (4 * t)) * ‖x + a‖ ^ 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ 1 / (4 * t) * ‖x + a‖ ^ 2 := by positivity
    linarith
  calc _ ≤ _ := hb
    _ ≤ (m.factorial : ℝ) * 1 * (2 * (‖x + a‖ + 1) ^ 2) ^ m := by gcongr
    _ = _ := by ring

theorem image_largetime_bound {d : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ)
    (t : ℝ) (ht : 1 ≤ t) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (image α n t) y‖ ≤
      (t ^ (α - 1) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2)) *
        ((m.factorial : ℝ) * (2 * (‖y + latticePoint n‖ + 1) ^ 2) ^ m) := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hg : ContDiffAt ℝ m (fun z : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-‖z + latticePoint n‖ ^ 2 / (4 * t))) y := by
    apply (Real.contDiff_exp.comp (((contDiff_id.add contDiff_const).norm_sq (𝕜 := ℝ)).neg.div_const
      (4 * t))).contDiffAt.of_le
    exact nat_le_inf m
  change ‖iteratedFDeriv ℝ m ((t ^ (α - 1) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2)) •
      (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-‖z + latticePoint n‖ ^ 2 / (4 * t)))) y‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (gaussian_largetime_derivative_bound (latticePoint n) y t ht m) (by positivity)

theorem image_derivative_measurable_Ioi {d : ℕ} (α : ℝ) (n : Fin d → ℤ)
    (y : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    AEStronglyMeasurable (fun t : ℝ => iteratedFDeriv ℝ m (image α n t) y)
      (volume.restrict (Ioi 1)) := by
  have hc := (partial_iterated_smooth
    (fun u : ℝ => image α n (Real.exp u)) (image_exp_joint_smooth α n) m).continuous
  have hm := hc.stronglyMeasurable.comp_measurable
    (Real.measurable_log.prodMk (measurable_const (a := y)))
  have hae : (fun t : ℝ => iteratedFDeriv ℝ m (image α n t) y) =ᵐ[volume.restrict (Ioi 1)]
      (fun t => iteratedFDeriv ℝ m (image α n (Real.exp (Real.log t))) y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.exp_log (lt_trans one_pos ht)]
  exact hm.aestronglyMeasurable.congr hae.symm

theorem heatWeight_integrable_Ioi (d : ℕ) (α : ℝ) (hα : α - 1 - (d : ℝ) / 2 < -1) :
    IntegrableOn (fun t : ℝ => t ^ (α - 1) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2)) (Ioi 1) := by
  have hi : IntegrableOn (fun t : ℝ => (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (α - 1 - (d : ℝ) / 2))
      (Ioi 1) := (integrableOn_Ioi_rpow_of_lt hα one_pos).const_mul _
  refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := lt_trans one_pos ht
  simp only
  rw [Real.mul_rpow (by positivity) ht0.le,
    show α - 1 - (d : ℝ) / 2 = (α - 1) + (-(d : ℝ) / 2) by ring, Real.rpow_add ht0]
  ring

/-- Piece R₁ of SC-1: the long-time Euclidean Gaussian. -/
noncomputable def longGauss (d : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Ioi 1, image α 0 t y

theorem longGauss_local_dominated (d : ℕ) (α : ℝ) (hα : α - 1 - (d : ℝ) / 2 < -1)
    (x : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ b : ℝ → ℝ, Integrable b (volume.restrict (Ioi 1)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioi 1)), ∀ z ∈ Metric.ball x ρ,
        ‖iteratedFDeriv ℝ m (image α (0 : Fin d → ℤ) t) z‖ ≤ b t := by
  refine ⟨1, one_pos, fun t => (t ^ (α - 1) * (4 * Real.pi * t) ^ (-(d : ℝ) / 2)) *
    ((m.factorial : ℝ) * (2 * (‖x‖ + 2) ^ 2) ^ m),
    (heatWeight_integrable_Ioi d α hα).mul_const _, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  intro z hz
  have ht1 : 1 ≤ t := le_of_lt ht
  have ht0 : 0 < t := lt_trans one_pos ht
  have hb := image_largetime_bound α z 0 t ht1 m
  rw [latticePoint_zero, add_zero] at hb
  have hzx : ‖z‖ + 1 ≤ ‖x‖ + 2 := by
    have h1 : dist z x < 1 := hz
    rw [dist_eq_norm] at h1
    have := norm_add_le (z - x) x
    simp only [sub_add_cancel] at this
    linarith
  refine hb.trans ?_
  gcongr

theorem longGauss_smooth (d : ℕ) (α : ℝ) (hα : α - 1 - (d : ℝ) / 2 < -1) :
    ContDiff ℝ ∞ (longGauss d α) := by
  rw [← contDiffOn_univ]
  apply DominatedSmoothIntegral (volume.restrict (Ioi 1)) univ isOpen_univ
    (fun y t => image α (0 : Fin d → ℤ) t y)
  · exact Filter.Eventually.of_forall (fun t => image_smooth α 0 t)
  · intro m y _
    exact image_derivative_measurable_Ioi α 0 y m
  · intro y _ m
    exact longGauss_local_dominated d α hα y m

end RieszPoincare.Providers.TorusCrs
