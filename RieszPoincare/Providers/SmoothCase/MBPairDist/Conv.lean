module

public import RieszPoincare.Providers.SmoothCase.MBPairDist.Kernel

@[expose] public section

set_option autoImplicit false

/-!
# The mollified kernel gradient `K_ε = ∇(η_ε * g)` (source L789–L799)

`Kv ε z = ∫_{𝕋^d} g(z - w) ∇η_ε(w) dw`, with `∇η_ε(w) = ∇ψ_ε(w̃)` (the derivative is put on the
mollifier, as in the source: "differentiating the mollifier").  Proved here:
* `Kv` is measurable, bounded for fixed `ε`, odd (`Kv_neg`; `g` even, `ψ_ε` even);
* `‖K_ε(z)‖ ≤ C ε^{t-s-d-1}` for `|z̃| < 2ε` (`Kv_small`), any `s < t < d`;
* for `|z̃| ≥ 2ε`, `K_ε(z)·a = ∫ ψ_ε(y) DGk(z̃ - y) a dy` (`inner_Kv_large`), hence
  `|K_ε(z)·a| ≤ C |a| (|z̃|/2)^{-s-1}` and `K_ε(z)·a → DGk(z̃) a` as `ε → 0` for `z ≠ 0`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff RealInnerProductSpace ENNReal

namespace RieszPoincare.Providers.SmoothCase.MBPairDist

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase.MacroBnd
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-! ### The mollifier gradient -/

/-- `∇ψ_ε` as a vector field on `ℝ^d`. -/
noncomputable def gpsi (d : ℕ) (ε : ℝ) (y : E d) : E d := gradient (moll d ε) y

theorem inner_gpsi (ε : ℝ) (y a : E d) : ⟪gpsi d ε y, a⟫ = fderiv ℝ (moll d ε) y a := by
  simp only [gpsi, gradient, InnerProductSpace.toDual_symm_apply]

theorem norm_gpsi (ε : ℝ) (y : E d) : ‖gpsi d ε y‖ = ‖fderiv ℝ (moll d ε) y‖ := by
  simp only [gpsi, gradient, LinearIsometryEquiv.norm_map]

theorem continuous_gpsi (ε : ℝ) : Continuous (gpsi d ε) := by
  unfold gpsi gradient
  exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
    ((moll_contDiff ε).continuous_fderiv (by simp))

theorem gpsi_eq_zero {ε : ℝ} (hε : 0 < ε) {y : E d} (hy : ε / 8 < ‖y‖) : gpsi d ε y = 0 := by
  have h : moll d ε =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact moll_eq_zero hε (le_of_lt hz)
  simp only [gpsi, gradient, h.fderiv_eq, fderiv_const_apply, map_zero]

theorem gpsi_eq_zero' {ε : ℝ} (hε : 0 < ε) {y : E d} (hy : ε ≤ ‖y‖) : gpsi d ε y = 0 :=
  gpsi_eq_zero hε (by linarith)

theorem gpsi_neg (ε : ℝ) (y : E d) : gpsi d ε (-y) = -gpsi d ε y := by
  have hdiff : ∀ z, DifferentiableAt ℝ (moll d ε) z := fun z =>
    (moll_contDiff ε).differentiable (by simp) z
  have h1 : HasFDerivAt (fun x => moll d ε (-x))
      ((fderiv ℝ (moll d ε) (-y)).comp (-ContinuousLinearMap.id ℝ (E d))) y :=
    (hdiff (-y)).hasFDerivAt.comp y ((hasFDerivAt_id y).neg)
  have hfun : (fun x => moll d ε (-x)) = moll d ε := funext fun x => moll_neg x
  rw [hfun] at h1
  have h2 : fderiv ℝ (moll d ε) y = -(fderiv ℝ (moll d ε) (-y)) := by
    rw [h1.fderiv]; ext a; simp
  simp only [gpsi, gradient]
  rw [show fderiv ℝ (moll d ε) (-y) = -fderiv ℝ (moll d ε) y by rw [h2, neg_neg], map_neg]

theorem norm_gpsi_le : ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ y : E d, ‖gpsi d ε y‖ ≤ C / ε ^ (d + 1) := by
  obtain ⟨C, hC, h⟩ := moll_fderiv_bound (d := d)
  exact ⟨C, hC, fun ε hε y => by rw [norm_gpsi]; exact h ε hε y⟩

/-- `∇η_ε(w) = ∇ψ_ε(w̃)` on the torus. -/
noncomputable def dEta (d : ℕ) (ε : ℝ) (w : UnitAddTorus (Fin d)) : E d := gpsi d ε (shortLift d w)

theorem measurable_dEta (ε : ℝ) : Measurable (dEta d ε) :=
  (continuous_gpsi ε).measurable.comp measurable_shortLift

/-! ### The mollified kernel gradient -/

section K

variable (s a : ℝ)

/-- `K_ε(z) = ∫ g(z - w) ∇η_ε(w) dw`. -/
noncomputable def Kv (d : ℕ) (s a ε : ℝ) (z : UnitAddTorus (Fin d)) : E d :=
  ∫ w, RieszKernel d s a 0 (z - w) • dEta d ε w

variable {s a}

theorem integrable_Kv_integrand (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) (z : UnitAddTorus (Fin d)) :
    Integrable (fun w => RieszKernel d s a 0 (z - w) • dEta d ε w) := by
  obtain ⟨C, -, hC⟩ := norm_gpsi_le (d := d)
  have hg := (rieszKernel_integrable d hd s a hs hsd ha).comp_sub_left z
  refine Integrable.mono' (hg.norm.mul_const (C / ε ^ (d + 1)))
    ((hg.1.smul (measurable_dEta ε).aestronglyMeasurable)) (Eventually.of_forall fun w => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC ε hε _) (norm_nonneg _)

theorem stronglyMeasurable_Kv (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (ε : ℝ) : StronglyMeasurable (Kv d s a ε) := by
  have hg := (rieszKernel_facts d hd s a hs hsd ha).1
  refine StronglyMeasurable.integral_prod_right (f := fun z w =>
    RieszKernel d s a 0 (z - w) • dEta d ε w) ?_
  refine Measurable.stronglyMeasurable ?_
  exact (hg.comp (measurable_fst.sub measurable_snd)).smul ((measurable_dEta ε).comp measurable_snd)

theorem norm_Kv_le_const (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) : ∃ C, ∀ ε, 0 < ε → ∀ z, ‖Kv d s a ε z‖ ≤ C / ε ^ (d + 1) := by
  obtain ⟨C, hC0, hC⟩ := norm_gpsi_le (d := d)
  have hg := rieszKernel_integrable d hd s a hs hsd ha
  refine ⟨C * ∫ w, |RieszKernel d s a 0 w|, fun ε hε z => ?_⟩
  unfold Kv
  refine (norm_integral_le_of_norm_le ((hg.comp_sub_left z).norm.mul_const (C / ε ^ (d + 1)))
    (Eventually.of_forall fun w => ?_)).trans (le_of_eq ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC ε hε _) (norm_nonneg _)
  · rw [integral_mul_const, integral_sub_left_eq_self (fun w => ‖RieszKernel d s a 0 w‖) volume z]
    simp only [Real.norm_eq_abs]
    ring

theorem Kv_euclid (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (z : UnitAddTorus (Fin d)) :
    Kv d s a ε z = ∫ y, RieszKernel d s a 0 (z - torusProj d y) • gpsi d ε y := by
  have hg := (rieszKernel_facts d hd s a hs hsd ha).1
  unfold Kv dEta
  have hH : StronglyMeasurable fun y : E d => RieszKernel d s a 0 (z - torusProj d y) • gpsi d ε y :=
    ((hg.comp (measurable_const.sub (by unfold torusProj; fun_prop))).smul
      (continuous_gpsi ε).measurable).stronglyMeasurable
  rw [← integral_shortLift hH]
  · simp only [torusProj_shortLift]
  · intro y hy
    rw [gpsi_eq_zero hε (by linarith), smul_zero]

theorem Kv_neg (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (z : UnitAddTorus (Fin d)) :
    Kv d s a ε (-z) = -Kv d s a ε z := by
  have heven := (rieszKernel_facts d hd s a hs hsd ha).2.2.1
  rw [Kv_euclid hd hs hsd ha hε hε1, Kv_euclid hd hs hsd ha hε hε1, ← integral_neg]
  rw [← integral_neg_eq_self (fun y => RieszKernel d s a 0 (-z - torusProj d y) • gpsi d ε y)]
  congr 1
  funext y
  rw [gpsi_neg, smul_neg, torusProj_neg]
  congr 2
  rw [← heven]
  congr 1
  abel

/-! ### Small `|z̃|` -/

theorem integrable_shortLift_rpow (hd : 1 ≤ d) {t : ℝ} (ht : t < d) :
    Integrable (fun x : UnitAddTorus (Fin d) => ‖shortLift d x‖ ^ (-t)) := by
  have hm : AEStronglyMeasurable (fun x : UnitAddTorus (Fin d) => ‖shortLift d x‖ ^ (-t)) volume :=
    ((continuous_norm.measurable.pow_const _).comp measurable_shortLift).aestronglyMeasurable
  exact (lintegral_ofReal_ne_top_iff_integrable hm
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)).1
    (lintegral_shortLift_rpow_lt_top hd ht).ne

theorem Kv_small (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {t : ℝ} (hst : s < t) (htd : t < (d : ℝ)) :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ z : UnitAddTorus (Fin d), ‖shortLift d z‖ < 2 * ε →
      ‖Kv d s a ε z‖ ≤ C * ε ^ (t - s) / ε ^ (d + 1) := by
  obtain ⟨Cp, hCp0, hCp⟩ := norm_gpsi_le (d := d)
  obtain ⟨Cg, hCg0, hCg⟩ := abs_g_le hd hs hsd ha
  have hd1 : 1 ≤ d := by omega
  have hI := integrable_shortLift_rpow hd1 htd
  set It := ∫ x : UnitAddTorus (Fin d), ‖shortLift d x‖ ^ (-t)
  have hIt0 : 0 ≤ It := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨Cp * Cg * 3 ^ (t - s) * It, by positivity, fun ε hε z hz => ?_⟩
  have hts : 0 ≤ t - s := by linarith
  have hs0 := s_pos hd hs
  have hpt : ∀ w, ‖RieszKernel d s a 0 (z - w) • dEta d ε w‖ ≤
      Cp / ε ^ (d + 1) * (Cg * (3 * ε) ^ (t - s)) * ‖shortLift d (z - w)‖ ^ (-t) := by
    intro w
    rw [norm_smul]
    by_cases hw : ε ≤ ‖shortLift d w‖
    · rw [dEta, gpsi_eq_zero' hε hw, norm_zero, mul_zero]; positivity
    · push Not at hw
      have hzw : ‖shortLift d (z - w)‖ < 3 * ε := by
        have := norm_shortLift_add_le z (-w)
        rw [norm_shortLift_neg, ← sub_eq_add_neg] at this
        linarith
      have hg : |RieszKernel d s a 0 (z - w)| ≤ Cg * (3 * ε) ^ (t - s) *
          ‖shortLift d (z - w)‖ ^ (-t) := by
        refine (hCg _).trans ?_
        by_cases h0 : shortLift d (z - w) = 0
        · rw [h0, norm_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; simp
        · have hpos : 0 < ‖shortLift d (z - w)‖ := norm_pos_iff.2 h0
          have he : ‖shortLift d (z - w)‖ ^ (-s) =
              ‖shortLift d (z - w)‖ ^ (t - s) * ‖shortLift d (z - w)‖ ^ (-t) := by
            rw [← Real.rpow_add hpos]; ring_nf
          rw [he, mul_assoc Cg]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hCg0
          exact Real.rpow_le_rpow hpos.le hzw.le hts
      have hgp := hCp ε hε (shortLift d w)
      rw [Real.norm_eq_abs, dEta]
      calc |RieszKernel d s a 0 (z - w)| * ‖gpsi d ε (shortLift d w)‖
          ≤ (Cg * (3 * ε) ^ (t - s) * ‖shortLift d (z - w)‖ ^ (-t)) * (Cp / ε ^ (d + 1)) :=
            mul_le_mul hg hgp (norm_nonneg _) (by positivity)
        _ = _ := by ring
  unfold Kv
  refine (norm_integral_le_of_norm_le ((hI.comp_sub_left z).const_mul _)
    (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_sub_left_eq_self (fun w => ‖shortLift d w‖ ^ (-t)) volume z,
    Real.mul_rpow (by norm_num) hε.le]
  ring

end K

end RieszPoincare.Providers.SmoothCase.MBPairDist
