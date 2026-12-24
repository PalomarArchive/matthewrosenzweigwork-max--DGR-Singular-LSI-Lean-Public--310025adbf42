module

public import RieszPoincare.Providers.PlanarCount.LineDeriv

@[expose] public section

/-!
# Bounds on the partial derivative of the periodic Riesz kernel (App. B, `eq:rough-pair-drift`)

For `g = RieszKernel d s a 0`, `2 ≤ d`, `0 < s < d`, `0 < a`, with `y = x̃` the centred lift:
* `riesz_differentiableAt`: `g ∘ π` is differentiable off the lattice;
* `kdir_bounds`: one `c > 0`, `C ≥ 0` with `|∂_k g(x) + c s |y|^{-s-2} y_k| ≤ C` for `|y| < 1/2`
  and `|∂_k g(x)| ≤ C + c s |y|^{-s-1}` for all `x ≠ 0` (from the local expansion
  `periodicRiesz_localBounds`, replacing `ext:crs`, and compactness away from the chart);
* `integrable_kdir_pair`: `X ↦ ∂_k g(X_i - X_j)` is integrable for `i ≠ j` when `s + 1 < d`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal ContDiff
open RieszPoincareDraft (torusProj)
open RieszPoincare.Providers.TorusPair (shortLift torusProj_shortLift)

namespace RieszPoincare.Providers.PlanarCount

variable {d N : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma isOpen_torusProj_ne_zero (d : ℕ) : IsOpen {y : E d | torusProj d y ≠ 0} :=
  isOpen_compl_singleton.preimage (RieszPoincare.Providers.TorusCrs.lift_continuous d)

lemma riesz_contDiffOn (d : ℕ) (s a : ℝ) (hsd : s < (d : ℝ)) :
    ContDiffOn ℝ ∞ (fun y : E d => RieszKernel d s a 0 (torusProj d y))
      {y : E d | torusProj d y ≠ 0} := by
  refine (RieszPoincare.Providers.TorusCrs.periodicRiesz_smooth_offLattice d s a hsd).mono ?_
  intro y hy n hn
  apply hy
  rw [hn]
  exact RieszPoincare.Providers.TorusCrs.lift_lattice n

theorem riesz_differentiableAt (d : ℕ) (s a : ℝ) (hsd : s < (d : ℝ)) :
    ∀ y : E d, torusProj d y ≠ 0 →
      DifferentiableAt ℝ (fun z : E d => RieszKernel d s a 0 (torusProj d z)) y := fun y hy =>
  ((riesz_contDiffOn d s a hsd).contDiffAt ((isOpen_torusProj_ne_zero d).mem_nhds hy)).differentiableAt
    (by simp)

lemma abs_clm_single_le (L : (E d) →L[ℝ] ℝ) (k : Fin d) :
    |L (EuclideanSpace.single k (1 : ℝ))| ≤ ‖L‖ := by
  have := L.le_opNorm (EuclideanSpace.single k (1 : ℝ))
  rw [EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs] at this
  exact this

/-- Far from the origin (`|x̃| ≥ 1/2`) the kernel gradient is bounded. -/
theorem kdir_far_bound (d : ℕ) (s a : ℝ) (hsd : s < (d : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin d) (x : UnitAddTorus (Fin d)), 1 / 2 ≤ ‖shortLift d x‖ →
      |kdir (RieszKernel d s a 0) k x| ≤ C := by
  set K : Set (E d) := {y | (∀ j, |y j| ≤ 1 / 2) ∧ 1 / 2 ≤ ‖y‖} with hK
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hK' : K = (⋂ j, {y : E d | |y j| ≤ 1 / 2}) ∩ {y : E d | 1 / 2 ≤ ‖y‖} := by
        ext y; simp [hK]
      rw [hK']
      refine IsClosed.inter ?_ (isClosed_le continuous_const continuous_norm)
      exact isClosed_iInter fun j =>
        isClosed_le (by fun_prop : Continuous fun y : E d => |y j|) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : E d)) (r := (d : ℝ) / 4 + 1)).subset ?_
      intro y hy
      have h2 := RieszPoincare.Providers.TorusPair.norm_sq_le_of_half hy.1
      simp only [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg y]
  have hKU : K ⊆ {y : E d | torusProj d y ≠ 0} := by
    intro y hy h0
    have hy0 : y = 0 := by
      ext j
      have hj := congrFun h0 j
      change ((y j : ℝ) : UnitAddCircle) = 0 at hj
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hj
      have hm' : (m : ℝ) = y j := by simpa using hm
      have hb := hy.1 j
      rw [← hm'] at hb ⊢
      have : |m| < 1 := by
        have : |(m : ℝ)| < 1 := by linarith
        exact_mod_cast this
      have : m = 0 := by rcases abs_lt.mp this with ⟨h1, h2⟩; omega
      simp [this]
    have := hy.2
    rw [hy0, norm_zero] at this
    norm_num at this
  have hcont : ContinuousOn (fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y))) K :=
    ((riesz_contDiffOn d s a hsd).continuousOn_fderiv_of_isOpen (isOpen_torusProj_ne_zero d)
      (by simp)).mono hKU
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun k x hx => ?_⟩
  have hmem : shortLift d x ∈ K :=
    ⟨fun j => RieszPoincare.Providers.TorusPair.abs_shortLift_le x j, hx⟩
  exact (abs_clm_single_le _ k).trans ((hC _ hmem).trans (le_max_left _ _))

/-- **Kernel gradient bounds** (`eq:rough-pair-drift` inputs). -/
theorem kdir_bounds (d : ℕ) (hd : 2 ≤ d) (s a : ℝ) (hs : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) :
    ∃ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin d) (x : UnitAddTorus (Fin d)), x ≠ 0 →
      (‖shortLift d x‖ < 1 / 2 →
        |kdir (RieszKernel d s a 0) k x +
            c * s * ‖shortLift d x‖ ^ (-s - 2) * shortLift d x k| ≤ C) ∧
      |kdir (RieszKernel d s a 0) k x| ≤ C + c * s * ‖shortLift d x‖ ^ (-s - 1) := by
  obtain ⟨c, hc, C₀, hC₀, hloc⟩ :=
    RieszPoincare.Providers.TorusCrs.periodicRiesz_localBounds d hd s a hs hsd ha
  obtain ⟨C₁, hC₁, hfar⟩ := kdir_far_bound d s a hsd
  refine ⟨c, hc, max C₀ C₁, le_max_of_le_left hC₀, fun k x hx => ?_⟩
  set y := shortLift d x with hy
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 (RieszPoincare.Providers.TorusPair.shortLift_ne_zero hx)
  have hnear : ‖y‖ < 1 / 2 →
      |kdir (RieszKernel d s a 0) k x + c * s * ‖y‖ ^ (-s - 2) * y k| ≤ C₀ := by
    intro hlt
    have h2 := (hloc y hy0 hlt).2.1
    have := abs_clm_single_le
      (fderiv ℝ (fun z => RieszKernel d s a 0 (torusProj d z)) y +
        (c * s * ‖y‖ ^ (-s - 2)) • innerSL ℝ y) k
    refine le_trans (le_of_eq ?_) (this.trans h2)
    congr 1
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, kdir, smul_eq_mul, one_mul]
    simp [hy]
  have hpow : ‖y‖ ^ (-s - 2) * ‖y‖ = ‖y‖ ^ (-s - 1) := by
    rw [show -s - 1 = (-s - 2) + 1 by ring, Real.rpow_add hy0, Real.rpow_one]
  have hyk : |y k| ≤ ‖y‖ := by
    have := PiLp.norm_apply_le y k
    rwa [Real.norm_eq_abs] at this
  have hcs : 0 ≤ c * s * ‖y‖ ^ (-s - 1) := by positivity
  refine ⟨fun hlt => (hnear hlt).trans (le_max_left _ _), ?_⟩
  by_cases hlt : ‖y‖ < 1 / 2
  · have h1 := hnear hlt
    have h3 : |c * s * ‖y‖ ^ (-s - 2) * y k| ≤ c * s * ‖y‖ ^ (-s - 1) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ c * s * ‖y‖ ^ (-s - 2)), ← hpow,
        show c * s * (‖y‖ ^ (-s - 2) * ‖y‖) = c * s * ‖y‖ ^ (-s - 2) * ‖y‖ by ring]
      exact mul_le_mul_of_nonneg_left hyk (by positivity)
    have := abs_sub (kdir (RieszKernel d s a 0) k x + c * s * ‖y‖ ^ (-s - 2) * y k)
      (c * s * ‖y‖ ^ (-s - 2) * y k)
    rw [add_sub_cancel_right] at this
    linarith [le_max_left C₀ C₁]
  · push_neg at hlt
    have := hfar k x hlt
    linarith [le_max_right C₀ C₁]

/-- The pair kernel gradient is integrable (`s + 1 < d`). -/
theorem integrable_kdir_pair (hd : 2 ≤ d) {s a : ℝ} (hs : 0 < s) (hsd : s + 1 < (d : ℝ))
    (ha : 0 < a) (k : Fin d) {i j : Fin N} (hij : i ≠ j) :
    Integrable (fun X : Configuration d N => kdir (RieszKernel d s a 0) k (X i - X j)) := by
  obtain ⟨c, hc, C, hC, hb⟩ := kdir_bounds d hd s a hs (by linarith) ha
  have hm : Measurable fun X : Configuration d N => kdir (RieszKernel d s a 0) k (X i - X j) :=
    (measurable_kdir _ k).comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have hfin := RieszPoincare.Providers.TorusPair.lintegral_pair_rpow_lt_top (N := N)
    (by omega : 1 ≤ d) (t := s + 1) hsd hij
  have hdm : Measurable fun X : Configuration d N =>
      RieszPoincare.Providers.TorusPair.torusDist (X i) (X j) ^ (-(s + 1)) := by
    simp only [RieszPoincare.Providers.TorusPair.torusDist_eq]
    exact ((continuous_norm.measurable.comp RieszPoincare.Providers.TorusPair.measurable_shortLift).comp
      ((measurable_pi_apply i).sub (measurable_pi_apply j))).pow_const _
  have hint : Integrable (fun X : Configuration d N =>
      RieszPoincare.Providers.TorusPair.torusDist (X i) (X j) ^ (-(s + 1))) := by
    refine ⟨hdm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun X => by
      rw [RieszPoincare.Providers.TorusPair.torusDist_eq]; positivity)]
    exact hfin
  refine Integrable.mono' ((integrable_const C).add (hint.const_mul (c * s)))
    hm.aestronglyMeasurable ?_
  obtain ⟨m, -⟩ : ∃ m : Fin d, True := ⟨⟨0, by omega⟩, trivial⟩
  filter_upwards [ae_coord_ne hij m] with X hX
  have hne : X i - X j ≠ 0 := fun h => hX (by rw [sub_eq_zero.1 h])
  have := (hb k (X i - X j) hne).2
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply, RieszPoincare.Providers.TorusPair.torusDist_eq]
  rwa [show -(s + 1) = -s - 1 by ring]

end RieszPoincare.Providers.PlanarCount
