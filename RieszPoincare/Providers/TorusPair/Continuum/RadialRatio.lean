module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# A radial Beta-type recursion (helper for `prop:whole-tail#increment-tensor-form`)

`I(m,p) = ∫_0^∞ r^{m-1}(1+r²)^{-p} dr` satisfies, for `0 < m < 2p`,
`I(m,p+1) = (2p − m)/(2p) · I(m,p)` (integration by parts of `d/dr [r^m(1+r²)^{-p}]`).
-/

open MeasureTheory Set Filter Topology

namespace RieszPoincare.WholeTail.Kraichnan

/-- The radial integrand `r^{m-1}(1+r²)^{-p}`. -/
noncomputable def radialG (m p r : ℝ) : ℝ := r ^ (m - 1) * (1 + r ^ 2) ^ (-p)

/-- `I(m,p) = ∫_0^∞ r^{m-1}(1+r²)^{-p} dr`. -/
noncomputable def radialI (m p : ℝ) : ℝ := ∫ r in Ioi 0, radialG m p r

lemma radialG_nonneg (m p : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ radialG m p r := by
  unfold radialG; positivity

lemma integrableOn_radialG {m p : ℝ} (hm : 0 < m) (hmp : m < 2 * p) :
    IntegrableOn (radialG m p) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  have hmeas : ∀ s, AEStronglyMeasurable (radialG m p) (volume.restrict s) := fun s =>
    (Measurable.aestronglyMeasurable (by unfold radialG; fun_prop))
  refine IntegrableOn.union ?_ ?_
  · -- near 0: `≤ r^{m-1}`
    have hint : IntegrableOn (fun r : ℝ => r ^ (m - 1)) (Ioc 0 1) := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := m - 1)
        (by linarith))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
      exact this
    refine hint.mono' (hmeas _) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 < r := hr.1
    rw [Real.norm_eq_abs, abs_of_nonneg (radialG_nonneg m p hr0.le)]
    unfold radialG
    have h1 : (1 + r ^ 2) ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
    have h2 : 0 ≤ r ^ (m - 1) := by positivity
    nlinarith
  · -- at infinity: `≤ r^{m-1-2p}`
    have hint : IntegrableOn (fun r : ℝ => r ^ (m - 1 - 2 * p)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine hint.mono' (hmeas _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 < r := lt_trans one_pos hr
    rw [Real.norm_eq_abs, abs_of_nonneg (radialG_nonneg m p hr0.le)]
    unfold radialG
    have h1 : (1 + r ^ 2) ^ (-p) ≤ (r ^ 2) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h2 : (r ^ 2) ^ (-p) = r ^ (-2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
    have h3 : r ^ (m - 1 - 2 * p) = r ^ (m - 1) * r ^ (-2 * p) := by
      rw [← Real.rpow_add hr0]; ring_nf
    rw [h3, ← h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `I(m,p+1) = (2p − m)/(2p) · I(m,p)` for `0 < m < 2p`. -/
theorem radialI_succ {m p : ℝ} (hm : 0 < m) (hmp : m < 2 * p) :
    radialI m (p + 1) = (2 * p - m) / (2 * p) * radialI m p := by
  have hp : 0 < p := by linarith
  set f : ℝ → ℝ := fun r => r ^ m * (1 + r ^ 2) ^ (-p) with hf
  set f' : ℝ → ℝ := fun r => m * radialG m p r - 2 * p * (radialG m p r - radialG m (p + 1) r)
    with hf'
  have hIp := integrableOn_radialG hm hmp
  have hIp1 := integrableOn_radialG (p := p + 1) hm (by linarith)
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r := by
    intro r hr
    have hr0 : 0 < r := hr
    have hq : 0 < 1 + r ^ 2 := by positivity
    have h1 : HasDerivAt (fun r : ℝ => r ^ m) (m * r ^ (m - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr0.ne')
    have h2 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).const_add 1)
    have h3 : HasDerivAt (fun r : ℝ => (1 + r ^ 2) ^ (-p))
        ((-p) * (1 + r ^ 2) ^ (-p - 1) * (2 * r)) r := by
      have := h2.rpow_const (p := -p) (Or.inl hq.ne')
      simpa [mul_comm, mul_assoc, mul_left_comm] using this
    have h := h1.mul h3
    refine h.congr_deriv ?_
    simp only [hf', radialG]
    have e1 : (1 + r ^ 2) ^ (-(p + 1)) = (1 + r ^ 2) ^ (-p - 1) := by ring_nf
    have e2 : (1 + r ^ 2) ^ (-p) = (1 + r ^ 2) * (1 + r ^ 2) ^ (-p - 1) := by
      rw [show -p = (-p - 1) + 1 by ring, Real.rpow_add_one hq.ne']; ring
    have e3 : r ^ m = r ^ (m - 1) * r := by
      rw [← Real.rpow_add_one hr0.ne']; ring_nf
    rw [e1, e2, e3]
    ring
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    refine (Continuous.continuousWithinAt ?_)
    exact (Real.continuous_rpow_const hm.le).mul
      ((continuous_const.add (continuous_pow 2)).rpow_const fun r => Or.inl (ne_of_gt (by have := sq_nonneg r; show (0:ℝ) < 1 + r ^ 2; linarith)))
  have hsub : IntegrableOn (fun r => radialG m p r - radialG m (p + 1) r) (Ioi 0) :=
    hIp.sub hIp1
  have hf'int : IntegrableOn f' (Ioi 0) :=
    (hIp.const_mul m).sub (hsub.const_mul (2 * p))
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hbound : Tendsto (fun r : ℝ => r ^ (m - 2 * p)) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (y := 2 * p - m) (by linarith)
      simpa [neg_sub] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr
      simp only [hf]; positivity
    · filter_upwards [eventually_gt_atTop 0] with r hr
      simp only [hf]
      have h1 : (1 + r ^ 2) ^ (-p) ≤ (r ^ 2) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have h2 : (r ^ 2) ^ (-p) = r ^ (-2 * p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
      have h3 : r ^ (m - 2 * p) = r ^ m * r ^ (-2 * p) := by
        rw [← Real.rpow_add hr]; ring_nf
      rw [h3, ← h2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hf'int hlim
  have hf0 : f 0 = 0 := by simp [hf, Real.zero_rpow hm.ne']
  rw [hf0, sub_zero] at hFTC
  have hsplitI : ∫ r in Ioi 0, f' r
      = m * radialI m p - 2 * p * (radialI m p - radialI m (p + 1)) := by
    simp only [hf']
    rw [integral_sub (hIp.const_mul m) (hsub.const_mul (2 * p)), integral_const_mul,
      integral_const_mul, integral_sub hIp hIp1]
    rfl
  rw [hsplitI] at hFTC
  field_simp
  linarith

end RieszPoincare.WholeTail.Kraichnan
