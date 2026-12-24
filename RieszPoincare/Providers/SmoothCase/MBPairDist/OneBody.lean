module

public import RieszPoincare.Providers.SmoothCase.MBPairDist.ConvLarge

@[expose] public section

set_option autoImplicit false

/-!
# One-body side: `K_ε * ρ = η_ε * G` (source L789–L799)

For `u = g * ρ = BackgroundPotential g ρ` with weak gradient `G`:
`∫ ρ(y) K_ε(x - y)·a dy = ∫ u(t) ∂_a η_ε(x - t) dt` (Fubini, `bodyFubini`) and, testing the weak
gradient with the smooth field `t ↦ η_ε(x - t) a` (`weakGrad_bump`),
`= ∫ η_ε(x - t) G(t)·a dt = (η_ε * G)(x)·a` (`inner_convG`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff RealInnerProductSpace ENNReal

namespace RieszPoincare.Providers.SmoothCase.MBPairDist

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase.MacroBnd
open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

theorem sum_smul_single (a : E d) : ∑ j, a j • EuclideanSpace.single j (1 : ℝ) = a := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- The bump field `t ↦ η_ε(x - t) a`. -/
noncomputable def bumpField (d : ℕ) (ε : ℝ) (x : UnitAddTorus (Fin d)) (a : E d)
    (t : UnitAddTorus (Fin d)) : E d :=
  moll d ε (shortLift d (x - t)) • a

theorem bumpField_lift (ε : ℝ) (x : UnitAddTorus (Fin d)) (a : E d) (z : E d) :
    bumpField d ε x a (torusProj d z) =
      moll d ε (shortLift d (torusProj d (shortLift d x - z))) • a := by
  simp only [bumpField, torusProj_sub, torusProj_shortLift]

theorem smoothField_bumpField {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : UnitAddTorus (Fin d))
    (a : E d) : SmoothField (bumpField d ε x a) := by
  unfold SmoothField
  simp only [bumpField_lift]
  exact ((contDiff_bumpLift (moll_contDiff ε) (moll_smallSupp hε hε1)).comp
    (contDiff_const.sub contDiff_id)).smul contDiff_const

theorem torusDiv_bumpField {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : UnitAddTorus (Fin d))
    (a : E d) (t : UnitAddTorus (Fin d)) :
    torusDiv (bumpField d ε x a) t = -fderiv ℝ (moll d ε) (shortLift d (x - t)) a := by
  set Φ : (E d) → ℝ := fun z => moll d ε (shortLift d (torusProj d z))
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_bumpLift (moll_contDiff ε) (moll_smallSupp hε hε1)
  set xt := shortLift d x
  set p := torusRep d t
  have hcomp : ∀ j, (fun z => bumpField d ε x a (torusProj d z) j) =
      fun z => a j * Φ (xt - z) := fun j => by
    funext z; rw [bumpField_lift]; simp [Φ, xt, mul_comm]
  have hder : ∀ j, HasFDerivAt (fun z => a j * Φ (xt - z))
      (a j • (fderiv ℝ Φ (xt - p)).comp (-ContinuousLinearMap.id ℝ (E d))) p := fun j => by
    have h1 := (hΦ.differentiable (by simp) (xt - p)).hasFDerivAt.comp p
      ((hasFDerivAt_id p).const_sub xt)
    have h2 := h1.const_mul (a j)
    refine h2.congr_fderiv ?_
    ext v; simp
  set L := fderiv ℝ Φ (xt - p)
  have hsum : ∑ j, (a j • L.comp (-ContinuousLinearMap.id ℝ (E d)))
      (EuclideanSpace.single j 1) = -L a := by
    calc ∑ j, (a j • L.comp (-ContinuousLinearMap.id ℝ (E d))) (EuclideanSpace.single j 1)
        = ∑ j, -(a j • L (EuclideanSpace.single j 1)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp
      _ = -L (∑ j, a j • EuclideanSpace.single j (1 : ℝ)) := by
          rw [Finset.sum_neg_distrib, map_sum]
          simp only [map_smul]
      _ = -L a := by rw [sum_smul_single]
  have hL : L = fderiv ℝ (moll d ε) (shortLift d (x - t)) := by
    simp only [L, Φ]
    rw [fderiv_bumpLift (moll_smallSupp hε hε1)]
    congr 2
    rw [torusProj_sub, torusProj_shortLift, torusProj_torusRep]
  rw [← hL, ← hsum]
  unfold torusDiv
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcomp j, (hder j).fderiv]

theorem weakGrad_bump {u : UnitAddTorus (Fin d) → ℝ} {G : UnitAddTorus (Fin d) → E d}
    (hW : HasWeakGrad u G) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : UnitAddTorus (Fin d))
    (b : E d) :
    ∫ t, u t * fderiv ℝ (moll d ε) (shortLift d (x - t)) b =
      ∫ t, moll d ε (shortLift d (x - t)) * ⟪G t, b⟫ := by
  have h := hW.2.2 (bumpField d ε x b) (smoothField_bumpField hε hε1 x b)
  simp only [torusDiv_bumpField hε hε1, bumpField, inner_smul_right, mul_neg,
    integral_neg] at h
  exact neg_inj.1 h

theorem moll_bdd {ε : ℝ} (hε : 0 < ε) : ∃ M, 0 ≤ M ∧ ∀ y : E d, ‖moll d ε y‖ ≤ M := by
  have hc : HasCompactSupport (psi1 d) := (baseBump d).hasCompactSupport_normed
  have h2 : HasCompactSupport (fun y : E d => psi1 d (ε⁻¹ • y)) :=
    hc.comp_smul (inv_ne_zero hε.ne')
  obtain ⟨M, hM⟩ := (moll_contDiff (d := d) ε).continuous.bounded_above_of_compact_support
    h2.mul_left
  exact ⟨max M 0, le_max_right _ _, fun y => (hM y).trans (le_max_left _ _)⟩

theorem fderiv_moll_bdd {ε : ℝ} (hε : 0 < ε) (b : E d) :
    ∃ M, 0 ≤ M ∧ ∀ y : E d, ‖fderiv ℝ (moll d ε) y b‖ ≤ M := by
  obtain ⟨C, hC0, hC⟩ := moll_fderiv_bound (d := d)
  exact ⟨C / ε ^ (d + 1) * ‖b‖, by positivity, fun y =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC ε hε y)
      (norm_nonneg _))⟩

theorem measurable_fderiv_moll_shortLift (ε : ℝ) (b : E d) :
    Measurable fun w : UnitAddTorus (Fin d) => fderiv ℝ (moll d ε) (shortLift d w) b :=
  ((((moll_contDiff ε).continuous_fderiv (by simp)).clm_apply continuous_const).measurable).comp
    measurable_shortLift

theorem backgroundPotential_eq (g ρ : UnitAddTorus (Fin d) → ℝ) (t : UnitAddTorus (Fin d)) :
    BackgroundPotential g ρ t = ∫ y, ρ y * g (t - y) := by
  simp [BackgroundPotential, convolution]

section K

variable {s a : ℝ}

theorem inner_Kv_eq (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) (z : UnitAddTorus (Fin d)) (b : E d) :
    ⟪Kv d s a ε z, b⟫ = ∫ w, RieszKernel d s a 0 (z - w) *
      fderiv ℝ (moll d ε) (shortLift d w) b := by
  unfold Kv
  rw [real_inner_comm, ← integral_inner (integrable_Kv_integrand hd hs hsd ha hε z)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [inner_smul_right, dEta]
  rw [real_inner_comm, inner_gpsi]

theorem bodyFubini (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {ρ : UnitAddTorus (Fin d) → ℝ} (hρ : Integrable ρ) {ε : ℝ} (hε : 0 < ε)
    (x : UnitAddTorus (Fin d)) (b : E d) :
    ∫ y, ρ y * ⟪Kv d s a ε (x - y), b⟫ =
      ∫ t, BackgroundPotential (RieszKernel d s a 0) ρ t *
        fderiv ℝ (moll d ε) (shortLift d (x - t)) b := by
  set g := RieszKernel d s a 0
  set D : UnitAddTorus (Fin d) → ℝ := fun w => fderiv ℝ (moll d ε) (shortLift d w) b
  have hg := rieszKernel_integrable d hd s a hs hsd ha
  obtain ⟨M, -, hM⟩ := fderiv_moll_bdd (d := d) hε b
  have hDm : Measurable D := measurable_fderiv_moll_shortLift ε b
  -- inner substitution
  have hB : ∀ y, ⟪Kv d s a ε (x - y), b⟫ = ∫ t, g (t - y) * D (x - t) := fun y => by
    rw [inner_Kv_eq hd hs hsd ha hε]
    rw [← integral_sub_left_eq_self (fun w => g (x - y - w) * D w) volume x]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [D]
    congr 2
    abel
  simp only [hB, ← integral_const_mul]
  -- swap
  have hint : Integrable (Function.uncurry fun (t y : UnitAddTorus (Fin d)) =>
      ρ y * (g (t - y) * D (x - t))) (volume.prod volume) := by
    have h1 := hρ.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hg
    have h2 := h1.bdd_mul (c := M) (f := fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      D (x - p.1)) ((hDm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable)
      (Eventually.of_forall fun p => hM _)
    refine h2.congr (Eventually.of_forall fun p => ?_)
    obtain ⟨p1, p2⟩ := p
    simp only [Function.uncurry_apply_pair, ContinuousLinearMap.mul_apply', g]
    ring
  rw [← integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [backgroundPotential_eq, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  ring

/-- `(η_ε * G)(x) = ∫ η_ε(x - t) G(t) dt`. -/
noncomputable def convG (d : ℕ) (ε : ℝ) (G : UnitAddTorus (Fin d) → E d)
    (x : UnitAddTorus (Fin d)) : E d :=
  ∫ t, moll d ε (shortLift d (x - t)) • G t

theorem integrable_convG_integrand {ε : ℝ} (hε : 0 < ε) {G : UnitAddTorus (Fin d) → E d}
    (hG : Integrable G) (x : UnitAddTorus (Fin d)) :
    Integrable fun t => moll d ε (shortLift d (x - t)) • G t := by
  obtain ⟨M, -, hM⟩ := moll_bdd (d := d) hε
  refine Integrable.mono' (hG.norm.const_mul M) ?_ (Eventually.of_forall fun t => ?_)
  · exact (((moll_contDiff ε).continuous.measurable.comp
      (measurable_shortLift.comp (measurable_const.sub measurable_id))).aestronglyMeasurable).smul
      hG.1
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

theorem inner_convG (hd : 2 ≤ d) (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a)
    {ρ : UnitAddTorus (Fin d) → ℝ} (hρ : Integrable ρ) {G : UnitAddTorus (Fin d) → E d}
    (hG : Integrable G) (hW : HasWeakGrad (BackgroundPotential (RieszKernel d s a 0) ρ) G)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : UnitAddTorus (Fin d)) (b : E d) :
    ∫ y, ρ y * ⟪Kv d s a ε (x - y), b⟫ = ⟪convG d ε G x, b⟫ := by
  rw [bodyFubini hd hs hsd ha hρ hε, weakGrad_bump hW hε hε1, convG, real_inner_comm,
    ← integral_inner (integrable_convG_integrand hε hG x)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [inner_smul_right]
  rw [real_inner_comm]

end K

end RieszPoincare.Providers.SmoothCase.MBPairDist
