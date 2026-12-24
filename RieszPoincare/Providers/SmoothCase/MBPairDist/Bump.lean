module

public import RieszPoincare.Providers.SmoothCase.MBPairDist.Basic

@[expose] public section

set_option autoImplicit false

/-!
# Torus bumps and the mollifier family (support for `eq:macrobnd#pair-term-identification`)

* A Euclidean function `H` vanishing for `‖y‖ ≥ 3/8` satisfies `H (shortLift (π w)) = H w` for
  `|w_j| < 5/8` (`comp_shortLift_eq`); hence `∫_{𝕋^d} H(x̃) dx = ∫_{ℝ^d} H` (`integral_shortLift`).
* For a smooth `ψ` vanishing for `‖y‖ ≥ 1/4`, the torus bump `x ↦ ψ(x̃)` has a smooth periodic lift
  with derivative `Dψ(x̃)` (`contDiff_bumpLift`, `fderiv_bumpLift`).
* The mollifiers `moll ε y = ε^{-d} ψ₁(y/ε)` (`ψ₁` a normed `ContDiffBump`): smooth, nonnegative,
  even, total mass one, vanishing for `‖y‖ ≥ ε`, `‖Dψ_ε‖ ≤ C ε^{-(d+1)}`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff RealInnerProductSpace ENNReal

namespace RieszPoincare.Providers.SmoothCase.MBPairDist

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase.MacroBnd
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

instance torusVolume_isNegInvariant (d : ℕ) :
    (volume : Measure (UnitAddTorus (Fin d))).IsNegInvariant :=
  Measure.IsAddHaarMeasure.isNegInvariant_of_regular _

instance torusVolume_isProbability (d : ℕ) :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
  torus_volume_isProbability d

theorem abs_apply_le_norm (y : E d) (j : Fin d) : |y j| ≤ ‖y‖ := by
  have := PiLp.norm_apply_le y j
  rwa [Real.norm_eq_abs] at this

theorem comp_shortLift_eq {Y : Type*} [Zero Y] {H : (E d) → Y}
    (hH : ∀ y, 3 / 8 ≤ ‖y‖ → H y = 0) {w : E d} (hw : ∀ j, |w j| < 5 / 8) :
    H (shortLift d (torusProj d w)) = H w := by
  obtain ⟨n, hn⟩ := exists_int_of_torusProj_eq (torusProj_shortLift (d := d) (torusProj d w))
  by_cases h0 : ∀ j, n j = 0
  · congr 1
    ext j
    have := hn j
    rw [h0 j] at this
    simp only [Int.cast_zero] at this
    linarith
  · push Not at h0
    obtain ⟨j, hj⟩ := h0
    have h1 : (1 : ℝ) ≤ |(n j : ℝ)| := by
      have : (1 : ℤ) ≤ |n j| := Int.one_le_abs hj
      exact_mod_cast this
    have hz := abs_shortLift_le (torusProj d w) j
    have hzj := hn j
    set z := shortLift d (torusProj d w)
    have e1 : |(n j : ℝ)| ≤ |z j| + |w j| := by rw [← hzj]; exact abs_sub _ _
    rw [hH _ ((show (3 / 8 : ℝ) ≤ |z j| by linarith [hw j]).trans (abs_apply_le_norm z j)),
      hH _ ((show (3 / 8 : ℝ) ≤ |w j| by linarith).trans (abs_apply_le_norm w j))]

/-- Vanishing of `ψ` outside `‖y‖ < 1/4`. -/
def SmallSupp (ψ : (E d) → ℝ) : Prop := ∀ y, 1 / 4 ≤ ‖y‖ → ψ y = 0

theorem SmallSupp.fderiv_eq_zero {ψ : (E d) → ℝ} (hψ : SmallSupp ψ) {y : E d}
    (hy : 1 / 4 < ‖y‖) : fderiv ℝ ψ y = 0 := by
  have h : ψ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact hψ z (le_of_lt hz)
  rw [h.fderiv_eq, fderiv_const_apply]

theorem SmallSupp.vanish38 {ψ : (E d) → ℝ} (hψ : SmallSupp ψ) :
    ∀ y, 3 / 8 ≤ ‖y‖ → ψ y = 0 := fun y hy => hψ y (by linarith)

theorem SmallSupp.fderiv_vanish38 {ψ : (E d) → ℝ} (hψ : SmallSupp ψ) :
    ∀ y, 3 / 8 ≤ ‖y‖ → fderiv ℝ ψ y = 0 := fun y hy => hψ.fderiv_eq_zero (by linarith)

/-- An integer translate `k` of `z₀` with `|z₀ - k|_∞ ≤ 1/2`. -/
noncomputable def roundVec (z₀ : E d) : E d := WithLp.toLp 2 fun j => ((round (z₀ j) : ℤ) : ℝ)

theorem torusProj_roundVec (z₀ : E d) : torusProj d (roundVec z₀) = 0 := by
  funext j
  simp only [torusProj, roundVec, PiLp.toLp_apply, Pi.zero_apply]
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨round (z₀ j), by simp⟩

theorem abs_sub_roundVec (z₀ : E d) (j : Fin d) : |(z₀ - roundVec z₀) j| ≤ 1 / 2 := by
  simp only [roundVec, PiLp.sub_apply, PiLp.toLp_apply]
  exact abs_sub_round _

theorem bumpLift_eventuallyEq {ψ : (E d) → ℝ} (hψ : SmallSupp ψ) (z₀ : E d) :
    (fun z => ψ (shortLift d (torusProj d z))) =ᶠ[𝓝 z₀] fun z => ψ (z - roundVec z₀) := by
  filter_upwards [ball_mem_nhds z₀ (show (0 : ℝ) < 1 / 8 by norm_num)] with z hz
  have hp : torusProj d (z - roundVec z₀) = torusProj d z := by
    rw [torusProj_sub, torusProj_roundVec, sub_zero]
  rw [← hp]
  refine comp_shortLift_eq hψ.vanish38 fun j => ?_
  have h1 := abs_sub_roundVec z₀ j
  have h2 : |(z - z₀) j| < 1 / 8 :=
    lt_of_le_of_lt (abs_apply_le_norm _ j) (by rw [← dist_eq_norm]; exact hz)
  have : (z - roundVec z₀) j = (z - z₀) j + (z₀ - roundVec z₀) j := by
    simp only [PiLp.sub_apply]; ring
  rw [this]
  calc |(z - z₀) j + (z₀ - roundVec z₀) j| ≤ |(z - z₀) j| + |(z₀ - roundVec z₀) j| :=
        abs_add_le _ _
    _ < 5 / 8 := by linarith

theorem contDiff_bumpLift {ψ : (E d) → ℝ} (hψs : ContDiff ℝ ∞ ψ) (hψ : SmallSupp ψ) :
    ContDiff ℝ ∞ (fun z => ψ (shortLift d (torusProj d z))) := by
  refine contDiff_iff_contDiffAt.2 fun z₀ => ?_
  have h : ContDiffAt ℝ ∞ (fun z => ψ (z - roundVec z₀)) z₀ :=
    (hψs.comp (contDiff_id.sub contDiff_const)).contDiffAt
  exact h.congr_of_eventuallyEq (bumpLift_eventuallyEq hψ z₀)

theorem fderiv_bumpLift {ψ : (E d) → ℝ} (hψ : SmallSupp ψ) (z₀ : E d) :
    fderiv ℝ (fun z => ψ (shortLift d (torusProj d z))) z₀ =
      fderiv ℝ ψ (shortLift d (torusProj d z₀)) := by
  rw [(bumpLift_eventuallyEq hψ z₀).fderiv_eq]
  have h1 : fderiv ℝ (fun z => ψ (z - roundVec z₀)) z₀ = fderiv ℝ ψ (z₀ - roundVec z₀) := by
    simpa [sub_eq_add_neg] using fderiv_comp_add_right (f := ψ) (x := z₀) (-roundVec z₀)
  rw [h1]
  have hp : torusProj d (z₀ - roundVec z₀) = torusProj d z₀ := by
    rw [torusProj_sub, torusProj_roundVec, sub_zero]
  rw [← hp]
  exact (comp_shortLift_eq hψ.fderiv_vanish38 fun j =>
    lt_of_le_of_lt (abs_sub_roundVec z₀ j) (by norm_num)).symm

/-! ### Transfer between the torus and `ℝ^d` -/

theorem integral_shortLift {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H : (E d) → Y}
    (hHm : StronglyMeasurable H) (hH : ∀ y, 3 / 8 ≤ ‖y‖ → H y = 0) :
    ∫ t, H (shortLift d t) = ∫ y, H y := by
  set I : Set ℝ := Ioc (-(1 / 2)) (-(1 / 2) + 1)
  have hmp := measurePreserving_coverMap (d := d)
  have hcm : Measurable (coverMap d) := hmp.measurable
  rw [← hmp.map_eq, integral_map hcm.aemeasurable
    (by rw [hmp.map_eq]; exact (hHm.comp_measurable measurable_shortLift).aestronglyMeasurable)]
  rw [← Measure.restrict_pi_pi]
  have hbox : MeasurableSet (Set.univ.pi fun _ : Fin d => I) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hcong : ∀ y ∈ (Set.univ.pi fun _ : Fin d => I),
      H (shortLift d (coverMap d y)) = H (WithLp.toLp 2 y) := by
    intro y hy
    have hproj : torusProj d (WithLp.toLp 2 y) = coverMap d y := rfl
    rw [← hproj]
    refine comp_shortLift_eq hH fun j => ?_
    have := hy j (mem_univ j)
    simp only [I, Set.mem_Ioc] at this
    simp only [PiLp.toLp_apply]
    rw [abs_lt]; constructor <;> linarith [this.1, this.2]
  rw [setIntegral_congr_fun hbox hcong]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)]
  · rw [← (PiLp.volume_preserving_toLp (Fin d)).map_eq, integral_map
      (PiLp.volume_preserving_toLp (Fin d)).measurable.aemeasurable
      (by rw [(PiLp.volume_preserving_toLp (Fin d)).map_eq]; exact hHm.aestronglyMeasurable)]
    rfl
  · simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
    obtain ⟨j, hj⟩ := hy
    simp only [I, Set.mem_Ioc, not_and_or, not_lt, not_le] at hj
    refine hH _ ((show (3 / 8 : ℝ) ≤ |y j| by
      rcases hj with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith).trans ?_)
    exact abs_apply_le_norm (WithLp.toLp 2 y : E d) j

theorem lintegral_shortLift {H : (E d) → ℝ≥0∞} (hHm : Measurable H)
    (hH : ∀ y, 3 / 8 ≤ ‖y‖ → H y = 0) :
    ∫⁻ t, H (shortLift d t) = ∫⁻ y, H y := by
  set I : Set ℝ := Ioc (-(1 / 2)) (-(1 / 2) + 1)
  have hmp := measurePreserving_coverMap (d := d)
  rw [← hmp.lintegral_comp (f := fun t => H (shortLift d t)) (hHm.comp measurable_shortLift)]
  rw [← Measure.restrict_pi_pi]
  have hbox : MeasurableSet (Set.univ.pi fun _ : Fin d => I) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hcong : ∀ y ∈ (Set.univ.pi fun _ : Fin d => I),
      H (shortLift d (coverMap d y)) = H (WithLp.toLp 2 y) := by
    intro y hy
    have hproj : torusProj d (WithLp.toLp 2 y) = coverMap d y := rfl
    rw [← hproj]
    refine comp_shortLift_eq hH fun j => ?_
    have := hy j (mem_univ j)
    simp only [I, Set.mem_Ioc] at this
    simp only [PiLp.toLp_apply]
    rw [abs_lt]; constructor <;> linarith [this.1, this.2]
  rw [setLIntegral_congr_fun hbox hcong]
  have hzero : ∀ y ∉ (Set.univ.pi fun _ : Fin d => I), H (WithLp.toLp 2 y) = 0 := by
    intro y hy
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
    obtain ⟨j, hj⟩ := hy
    simp only [I, Set.mem_Ioc, not_and_or, not_lt, not_le] at hj
    refine hH _ ((show (3 / 8 : ℝ) ≤ |y j| by
      rcases hj with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith).trans ?_)
    exact abs_apply_le_norm (WithLp.toLp 2 y : E d) j
  have hfull : ∫⁻ y in (Set.univ.pi fun _ : Fin d => I), H (WithLp.toLp 2 y)
        ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)) =
      ∫⁻ y, H (WithLp.toLp 2 y) ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
    rw [← lintegral_indicator hbox]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ (Set.univ.pi fun _ : Fin d => I)
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hzero y hy]
  rw [hfull, ← volume_pi, (PiLp.volume_preserving_toLp (Fin d)).lintegral_comp hHm]

/-! ### The mollifier family -/

/-- The base bump: support `ball 0 (1/8)`. -/
noncomputable def baseBump (d : ℕ) : ContDiffBump (0 : E d) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

/-- `ψ₁`: the normed base bump, mass one. -/
noncomputable def psi1 (d : ℕ) : (E d) → ℝ := (baseBump d).normed volume

/-- The mollifier `ψ_ε(y) = ε^{-d} ψ₁(ε⁻¹ y)`. -/
noncomputable def moll (d : ℕ) (ε : ℝ) (y : E d) : ℝ := (ε ^ d)⁻¹ * psi1 d (ε⁻¹ • y)

theorem psi1_contDiff : ContDiff ℝ ∞ (psi1 d) := (baseBump d).contDiff_normed

theorem psi1_nonneg (y : E d) : 0 ≤ psi1 d y := (baseBump d).nonneg_normed y

theorem psi1_neg (y : E d) : psi1 d (-y) = psi1 d y := (baseBump d).normed_neg (μ := volume) y

theorem psi1_eq_zero {y : E d} (hy : 1 / 8 ≤ ‖y‖) : psi1 d y = 0 := by
  by_contra h
  have : y ∈ Function.support (psi1 d) := h
  rw [psi1, (baseBump d).support_normed_eq] at this
  simp only [mem_ball, dist_zero_right] at this
  exact absurd hy (not_le.2 (by simpa [baseBump] using this))

theorem psi1_integral : ∫ y, psi1 d y = 1 := (baseBump d).integral_normed

theorem psi1_fderiv_bound : ∃ C, 0 ≤ C ∧ ∀ y : E d, ‖fderiv ℝ (psi1 d) y‖ ≤ C := by
  have hc : HasCompactSupport (psi1 d) := (baseBump d).hasCompactSupport_normed
  obtain ⟨C, hC⟩ := (psi1_contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  exact ⟨max C 0, le_max_right _ _, fun y => (hC y).trans (le_max_left _ _)⟩

variable {ε : ℝ}

theorem moll_contDiff (ε : ℝ) : ContDiff ℝ ∞ (moll d ε) :=
  contDiff_const.mul (psi1_contDiff.comp (contDiff_id.const_smul ε⁻¹))

theorem moll_nonneg (hε : 0 < ε) (y : E d) : 0 ≤ moll d ε y :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg hε.le _)) (psi1_nonneg _)

theorem moll_neg (y : E d) : moll d ε (-y) = moll d ε y := by
  simp only [moll, smul_neg, psi1_neg]

theorem moll_eq_zero (hε : 0 < ε) {y : E d} (hy : ε / 8 ≤ ‖y‖) : moll d ε y = 0 := by
  unfold moll
  rw [psi1_eq_zero, mul_zero]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
  rw [le_inv_mul_iff₀ hε]
  linarith

theorem moll_eq_zero' (hε : 0 < ε) {y : E d} (hy : ε ≤ ‖y‖) : moll d ε y = 0 :=
  moll_eq_zero hε (by linarith)

theorem moll_smallSupp (hε : 0 < ε) (hε1 : ε ≤ 1) : SmallSupp (moll d ε) := fun y hy =>
  moll_eq_zero hε (by linarith)

theorem moll_integral (hε : 0 < ε) : ∫ y, moll d ε y = 1 := by
  unfold moll
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (psi1 d) hε.le,
    psi1_integral, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, mul_one,
    inv_mul_cancel₀ (pow_ne_zero _ hε.ne')]

theorem moll_integrable (hε : 0 < ε) : Integrable (moll d ε) := by
  have hc : HasCompactSupport (psi1 d) := (baseBump d).hasCompactSupport_normed
  have h2 : HasCompactSupport (fun y : E d => psi1 d (ε⁻¹ • y)) :=
    hc.comp_smul (inv_ne_zero hε.ne')
  exact (moll_contDiff ε).continuous.integrable_of_hasCompactSupport (h2.mul_left)

theorem moll_fderiv_bound : ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ y : E d,
    ‖fderiv ℝ (moll d ε) y‖ ≤ C / ε ^ (d + 1) := by
  obtain ⟨C, hC0, hC⟩ := psi1_fderiv_bound (d := d)
  refine ⟨C, hC0, fun ε hε y => ?_⟩
  have hd : HasFDerivAt (moll d ε)
      ((ε ^ d)⁻¹ • (fderiv ℝ (psi1 d) (ε⁻¹ • y)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (E d)))
      y := by
    have h1 : HasFDerivAt (fun y : E d => ε⁻¹ • y) (ε⁻¹ • ContinuousLinearMap.id ℝ (E d)) y :=
      (hasFDerivAt_id y).const_smul ε⁻¹
    have h2 := ((psi1_contDiff (d := d)).differentiable (by simp) (ε⁻¹ • y)).hasFDerivAt.comp y h1
    exact h2.const_mul (ε ^ d)⁻¹
  rw [hd.fderiv]
  have hεi : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
  calc ‖(ε ^ d)⁻¹ • (fderiv ℝ (psi1 d) (ε⁻¹ • y)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (E d))‖
      ≤ (ε ^ d)⁻¹ * (‖fderiv ℝ (psi1 d) (ε⁻¹ • y)‖ * ‖ε⁻¹ • ContinuousLinearMap.id ℝ (E d)‖) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hε.le _))]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
          (inv_nonneg.2 (pow_nonneg hε.le _))
    _ ≤ (ε ^ d)⁻¹ * (C * ε⁻¹) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hC _) ?_ (norm_nonneg _) hC0)
          (inv_nonneg.2 (pow_nonneg hε.le _))
        rw [norm_smul, Real.norm_of_nonneg hεi]
        exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hεi).trans (by simp)
    _ = C / ε ^ (d + 1) := by
        rw [pow_succ]; field_simp

end RieszPoincare.Providers.SmoothCase.MBPairDist
