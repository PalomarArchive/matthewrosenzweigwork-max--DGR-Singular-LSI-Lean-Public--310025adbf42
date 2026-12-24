module

public import RieszPoincare.Providers.SmoothCase.MBFourier.Parseval
public import RieszPoincare.Providers.Ann.IBP

@[expose] public section

set_option autoImplicit false

/-!
# Smooth mollifiers on the torus

`molT d r = cut_r / ∫ cut_r` with the periodic cutoff `cut_r = χ(ϑ/r²)` of `Ann.IBP`
(`ϑ(y) = ∑_j (1 - cos 2πy_j)`, comparable to `|y|²` on the cell): a smooth nonnegative approximate
identity supported within torus distance `r` (`isMollifier_molT`), continuous on `𝕋^d`.
-/

open MeasureTheory Filter Topology Set

namespace RieszPoincare.Providers.SmoothCase.MBFourier

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.SmoothCase.MacroBnd RieszPoincare.Providers.TorusPair

variable {d : ℕ}

local notation "𝕋" d => UnitAddTorus (Fin d)

/-- The unnormalized periodic bump `x ↦ cut_r(x̃)`. -/
noncomputable def bumpT (d : ℕ) (r : ℝ) (x : 𝕋 d) : ℝ := Ann.cut r (shortLift d x)

lemma bumpT_torusProj (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    bumpT d r (torusProj d y) = Ann.cut r y :=
  (Ann.cut_latInv r).eq_of_proj (torusProj_shortLift (torusProj d y))

lemma continuous_bumpT (r : ℝ) : Continuous (bumpT d r) := by
  refine continuous_of_lift ?_
  have : (fun y => bumpT d r (torusProj d y)) = Ann.cut r := funext (bumpT_torusProj r)
  rw [this]
  exact (Ann.contDiff_cut r).continuous

lemma bumpT_nonneg (r : ℝ) (x : 𝕋 d) : 0 ≤ bumpT d r x := Ann.chi_nonneg _

lemma bumpT_eq_zero {r : ℝ} (hr : 0 < r) {x : 𝕋 d} (hx : r ≤ torusDist x 0) :
    bumpT d r x = 0 := by
  unfold bumpT
  refine Ann.cut_eq_zero_of_gt ?_ hr
  have h1 := Ann.theta_ge (Ann.shortLift_mem_cell x)
  rw [torusDist_eq, sub_zero] at hx
  have h2 : r ^ 2 ≤ ‖shortLift d x‖ ^ 2 := pow_le_pow_left₀ hr.le hx 2
  nlinarith

lemma bumpT_eq_one {r : ℝ} (hr : 0 < r) {x : 𝕋 d} (hx : torusDist x 0 < r / 8) :
    bumpT d r x = 1 := by
  unfold bumpT
  refine Ann.cut_eq_one_of_lt ?_ hr
  have h1 := Ann.theta_le (shortLift d x)
  rw [torusDist_eq, sub_zero] at hx
  have h0 := norm_nonneg (shortLift d x)
  have h2 : ‖shortLift d x‖ ^ 2 < (r / 8) ^ 2 := pow_lt_pow_left₀ hx h0 two_ne_zero
  have hpi : Real.pi ^ 2 ≤ 16 := by
    have := Real.pi_le_four
    have := Real.pi_pos
    nlinarith
  nlinarith

lemma integrable_bumpT (r : ℝ) : Integrable (bumpT d r) :=
  (continuous_bumpT r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_bumpT_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ x, bumpT d r x := by
  rw [integral_pos_iff_support_of_nonneg (fun x => bumpT_nonneg r x) (integrable_bumpT r)]
  have hU : IsOpen {x : 𝕋 d | torusDist x 0 < r / 8} :=
    isOpen_lt continuous_torusDist_zero continuous_const
  have h0 : (0 : 𝕋 d) ∈ {x : 𝕋 d | torusDist x 0 < r / 8} := by
    show torusDist (0 : 𝕋 d) 0 < r / 8
    rw [torusDist_self]; positivity
  refine (hU.measure_pos volume ⟨0, h0⟩).trans_le (measure_mono fun x hx => ?_)
  rw [Function.mem_support, bumpT_eq_one hr hx]
  exact one_ne_zero

/-- The normalized torus mollifier at scale `r`. -/
noncomputable def molT (d : ℕ) (r : ℝ) (x : 𝕋 d) : ℝ := (∫ z, bumpT d r z)⁻¹ * bumpT d r x

lemma continuous_molT (r : ℝ) : Continuous (molT d r) :=
  continuous_const.mul (continuous_bumpT r)

theorem isMollifier_molT {r : ℝ} (hr : 0 < r) : IsMollifier (molT d r) r := by
  have hZ := integral_bumpT_pos (d := d) hr
  refine ⟨?_, fun z => ?_, ?_, fun z hz => ?_⟩
  · have : (fun y => molT d r (torusProj d y)) =
        fun y => (∫ z, bumpT d r z)⁻¹ * Ann.cut r y :=
      funext fun y => by rw [molT, bumpT_torusProj]
    rw [this]
    exact contDiff_const.mul (Ann.contDiff_cut r)
  · exact mul_nonneg (inv_nonneg.2 hZ.le) (bumpT_nonneg r z)
  · unfold molT
    rw [integral_const_mul, inv_mul_cancel₀ hZ.ne']
  · unfold molT
    rw [bumpT_eq_zero hr hz, mul_zero]

/-- The scales `r_n = 1/(n+1) → 0⁺`. -/
lemma tendsto_rSeq_nhdsWithin : Tendsto rSeq atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_rSeq
    (Eventually.of_forall fun n => rSeq_pos n)

end RieszPoincare.Providers.SmoothCase.MBFourier
