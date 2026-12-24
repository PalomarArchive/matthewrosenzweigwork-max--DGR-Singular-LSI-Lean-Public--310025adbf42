module

public import Mathlib

@[expose] public section

/-!
# Cylindrical–polar reduction of integrals over `ℝ × ℝ^{n+1}`

For `f : ℝ × ℝ → ℝ` bounded, measurable and supported in the disc of radius `2R`,
`∫_{ℝ × ℝ^{n+1}} f(x, |y|) = c_n ∫_{r>0} ∫_{-π}^{π} r (r sin θ)₊^n f(r cos θ, r sin θ)`,
with `c_n = (n+1)·|B^{n+1}|`.  Used to reduce the annular average of `eq:eumult`
(source L2612–L2654) to zonal integrals.
-/

open Real MeasureTheory Set Function

namespace RieszPoincare.EuclidLimReg

lemma integrableOn_of_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {s t : Set X} (ht : MeasurableSet t) (hs : μ s ≠ ⊤) (hf : AEStronglyMeasurable f μ) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hsupp : ∀ x ∈ t, x ∉ s → f x = 0) : IntegrableOn f t μ := by
  have h1 : IntegrableOn f s μ := Measure.integrableOn_of_bounded hs hf (M := C)
    (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC x))
  exact IntegrableOn.of_inter_support ht (h1.mono_set (fun x hx => by
    by_contra hxs; exact hx.2 (hsupp x hx.1 hxs)))

/-- The 2D integrand `(x, ρ) ↦ 1_{ρ>0} ρ^n f(x, ρ)`. -/
noncomputable def halfPlane (n : ℕ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if 0 < z.2 then z.2 ^ n * f z else 0

/-- The integrand in polar coordinates `(r, θ)`. -/
noncomputable def polarInt (n : ℕ) (f : ℝ × ℝ → ℝ) (r θ : ℝ) : ℝ :=
  r * halfPlane n f (r * cos θ, r * sin θ)

/-- `c_n = (n+1)·|B^{n+1}|`. -/
noncomputable def cylConst (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (Metric.ball 0 1)

lemma cylConst_nonneg (n : ℕ) : 0 ≤ cylConst n := by
  unfold cylConst; positivity

theorem cyl_polar (n : ℕ) {R : ℝ} (hR : 0 < R) {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hsupp : ∀ z : ℝ × ℝ, 4 * R ^ 2 < z.1 ^ 2 + z.2 ^ 2 → f z = 0) :
    (∫ q : ℝ × EuclideanSpace ℝ (Fin (n + 1)), f (q.1, ‖q.2‖)) =
        cylConst n * ∫ r in Ioi 0, ∫ θ in Ioo (-π) π, polarInt n f r θ ∧
      IntegrableOn (fun r => ∫ θ in Ioo (-π) π, polarInt n f r θ) (Ioi 0) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hbig : ∀ x ρ : ℝ, ¬ (|x| ≤ 2 * R ∧ |ρ| ≤ 2 * R) → f (x, ρ) = 0 := by
    intro x ρ h
    apply hsupp
    simp only
    rcases not_and_or.1 h with h | h
    · push Not at h; nlinarith [sq_abs x, sq_nonneg ρ, abs_nonneg x]
    · push Not at h; nlinarith [sq_abs ρ, sq_nonneg x, abs_nonneg ρ]
  -- (a) integrability on `ℝ × ℝ^{n+1}`
  have hA : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => f (q.1, ‖q.2‖))
      (volume.prod volume) := by
    refine integrableOn_univ.1 (integrableOn_of_bdd (s := Icc (-(2 * R)) (2 * R) ×ˢ
      Metric.closedBall 0 (2 * R)) MeasurableSet.univ
      (isCompact_Icc.prod (isCompact_closedBall 0 _)).measure_lt_top.ne
      (hf.comp (measurable_fst.prodMk measurable_snd.norm)).aestronglyMeasurable
      (fun q => hC _) ?_)
    intro q _ hq
    apply hbig
    rintro ⟨h1, h2⟩
    apply hq
    refine ⟨abs_le.1 h1, ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using h2
  -- (b) radial integration in `ℝ^{n+1}`
  have hB : ∀ x : ℝ, ∫ y : EuclideanSpace ℝ (Fin (n + 1)), f (x, ‖y‖) =
      cylConst n * ∫ ρ, halfPlane n f (x, ρ) := by
    intro x
    rw [integral_fun_norm_addHaar volume (fun ρ => f (x, ρ))]
    have : (fun ρ => halfPlane n f (x, ρ)) = (Ioi (0 : ℝ)).indicator (fun ρ => ρ ^ n * f (x, ρ)) := by
      funext ρ; simp [halfPlane, indicator]
    rw [this, integral_indicator measurableSet_Ioi]
    simp [cylConst, smul_eq_mul, nsmul_eq_mul, mul_assoc]
  -- (c) the half-plane function
  have hg_meas : Measurable (halfPlane n f) := by
    unfold halfPlane
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((measurable_snd.pow_const n).mul hf) measurable_const
  have hg_bdd : ∀ z, |halfPlane n f z| ≤ (2 * R) ^ n * C := by
    intro z
    unfold halfPlane
    split_ifs with h
    · by_cases hz : |z.1| ≤ 2 * R ∧ |z.2| ≤ 2 * R
      · rw [abs_mul, abs_of_pos (pow_pos h n)]
        have : z.2 ^ n ≤ (2 * R) ^ n := pow_le_pow_left₀ h.le (le_of_abs_le hz.2) n
        exact mul_le_mul this (hC z) (abs_nonneg _) (by positivity)
      · have := hbig z.1 z.2 hz
        simp only [Prod.mk.eta] at this
        rw [this]; simp; positivity
    · simp; positivity
  have hg_int : Integrable (halfPlane n f) (volume.prod volume) := by
    refine integrableOn_univ.1 (integrableOn_of_bdd (s := Icc (-(2 * R)) (2 * R) ×ˢ
      Icc (-(2 * R)) (2 * R)) MeasurableSet.univ
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne hg_meas.aestronglyMeasurable hg_bdd ?_)
    intro z _ hz
    have := hbig z.1 z.2 (fun h => hz ⟨abs_le.1 h.1, abs_le.1 h.2⟩)
    simp only [Prod.mk.eta] at this
    simp [halfPlane, this]
  -- (d) polar integrand
  have hPeq : (fun p : ℝ × ℝ => p.1 • halfPlane n f (polarCoord.symm p)) =
      fun p => polarInt n f p.1 p.2 := by
    funext p; simp [polarInt, polarCoord_symm_apply]
  have hP_meas : Measurable (fun p : ℝ × ℝ => polarInt n f p.1 p.2) := by
    unfold polarInt
    exact measurable_fst.mul (hg_meas.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (p.1 * cos p.2, p.1 * sin p.2)).measurable)
  have hpolar0 : ∀ r θ : ℝ, 2 * R < |r| → halfPlane n f (r * cos θ, r * sin θ) = 0 := by
    intro r θ hr
    have hz : f (r * cos θ, r * sin θ) = 0 := by
      apply hsupp
      simp only
      have : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
        have := sin_sq_add_cos_sq θ; linear_combination r ^ 2 * this
      rw [this]; nlinarith [sq_abs r, abs_nonneg r]
    simp [halfPlane, hz]
  have hP_bdd : ∀ p : ℝ × ℝ, |polarInt n f p.1 p.2| ≤ 2 * R * ((2 * R) ^ n * C) := by
    intro p
    unfold polarInt
    by_cases hr : |p.1| ≤ 2 * R
    · rw [abs_mul]
      exact mul_le_mul hr (hg_bdd _) (abs_nonneg _) (by positivity)
    · rw [hpolar0 p.1 p.2 (not_le.1 hr)]; simp; positivity
  have hPint : IntegrableOn (fun p : ℝ × ℝ => polarInt n f p.1 p.2) (Ioi 0 ×ˢ Ioo (-π) π)
      (volume.prod volume) := by
    refine integrableOn_of_bdd (s := Icc (-(2 * R)) (2 * R) ×ˢ Icc (-π) π)
      (measurableSet_Ioi.prod measurableSet_Ioo)
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne hP_meas.aestronglyMeasurable hP_bdd ?_
    intro p hp hps
    have hr : 2 * R < |p.1| := by
      by_contra h
      exact hps ⟨abs_le.1 (not_lt.1 h), Ioo_subset_Icc_self hp.2⟩
    simp [polarInt, hpolar0 p.1 p.2 hr]
  refine ⟨?_, ?_⟩
  · calc (∫ q : ℝ × EuclideanSpace ℝ (Fin (n + 1)), f (q.1, ‖q.2‖))
        = ∫ x, ∫ y : EuclideanSpace ℝ (Fin (n + 1)), f (x, ‖y‖) := by
          rw [Measure.volume_eq_prod]; exact integral_prod _ hA
      _ = ∫ x, cylConst n * ∫ ρ, halfPlane n f (x, ρ) := by simp_rw [hB]
      _ = cylConst n * ∫ z, halfPlane n f z := by
          rw [integral_const_mul, Measure.volume_eq_prod (α := ℝ) (β := ℝ),
            integral_prod _ hg_int]
      _ = cylConst n * ∫ p in polarCoord.target, p.1 • halfPlane n f (polarCoord.symm p) := by
          rw [integral_comp_polarCoord_symm]
      _ = cylConst n * ∫ r in Ioi 0, ∫ θ in Ioo (-π) π, polarInt n f r θ := by
          rw [hPeq, polarCoord_target, Measure.volume_eq_prod, setIntegral_prod _ hPint]
  · have h2 : Integrable (fun p : ℝ × ℝ => polarInt n f p.1 p.2)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-π) π))) := by
      rw [Measure.prod_restrict]; exact hPint
    exact h2.integral_prod_left

end RieszPoincare.EuclidLimReg
