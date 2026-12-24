module

public import RieszPoincare.Providers.SmoothCase.MBFourier.AnnBridge
public import RieszPoincare.Providers.SmoothCase.MacroBnd.CutoffKernel

@[expose] public section

set_option autoImplicit false

/-!
# Regularity facts for `T_R` on the torus

* `isOpenQuotientMap_torusProj`: `torusProj : ℝ^d → 𝕋^d` is an open quotient map, so continuity
  of a function on the torus can be read on its lift.
* `continuousOn_macroAnnT`: `T_R` is continuous off `0` (its lift is `S_w : D²G`, smooth off the
  lattice).
* `macroAnnT_neg`: `T_R` is even.
-/

open MeasureTheory Filter Topology Set
open RieszPoincare.Providers.TorusPair RieszPoincareDraft

namespace RieszPoincare.Providers.SmoothCase.MBFourier

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `torusProj` is an open quotient map. -/
theorem isOpenQuotientMap_torusProj : IsOpenQuotientMap (torusProj d) := by
  have h1 : IsOpenQuotientMap
      (Pi.map fun (_ : Fin d) => (QuotientAddGroup.mk : ℝ → UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  have h2 : IsOpenQuotientMap (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) :=
    (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isOpenQuotientMap
  exact h1.comp h2

/-- Continuity on the torus from continuity of the lift. -/
theorem continuous_of_lift {α : Type*} [TopologicalSpace α] {F : UnitAddTorus (Fin d) → α}
    (hF : Continuous (fun y => F (torusProj d y))) : Continuous F :=
  isOpenQuotientMap_torusProj.continuous_comp_iff.1 hF

/-- Pointwise continuity on the torus from continuity of the lift. -/
theorem continuousAt_of_lift {α : Type*} [TopologicalSpace α] {F : UnitAddTorus (Fin d) → α}
    {y : E d} (hF : ContinuousAt (fun y => F (torusProj d y)) y) : ContinuousAt F (torusProj d y) :=
  (isOpenQuotientMap_torusProj.continuousAt_comp_iff (g := F)).1 hF

/-- The lift of `T_R`: `y ↦ S_w(y) : D²G(y)`. -/
noncomputable def annLift (d : ℕ) (s a : ℝ) (R : ℕ) (y : E d) : ℝ :=
  hessPair (covSK (annWeight d R) (annulus d R) y)
    (fderiv ℝ (fderiv ℝ (fun y => RieszKernel d s a 0 (torusProj d y))) y)

lemma macroAnnT_torusProj (s a : ℝ) (R : ℕ) (y : E d) :
    MacroBnd.annT d s a R (torusProj d y) = annLift d s a R y := by
  have h : torusProj d (torusRep d (torusProj d y)) = torusProj d y :=
    RieszPoincare.Providers.TorusKernel.torusProj_torusRep d _
  unfold MacroBnd.annT annLift
  rw [(covSK_latInv (annWeight d R) (annulus d R)).eq_of_proj h]
  have hD := ((Ann.kernelLift_latInv (d := d) s a).fderiv).fderiv
  have := hD.eq_of_proj h
  congr 1

lemma continuous_hessPair :
    Continuous (fun p : ((E d) →L[ℝ] (E d)) × ((E d) →L[ℝ] (E d) →L[ℝ] ℝ) =>
      hessPair p.1 p.2) := by
  unfold hessPair
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  refine Continuous.mul ?_ ?_
  · exact continuous_const.inner (continuous_fst.clm_apply continuous_const)
  · exact (continuous_snd.clm_apply continuous_const).clm_apply continuous_const

lemma continuous_covSK (w : (Fin d → ℤ) → ℝ) (K : Finset (Fin d → ℤ)) :
    Continuous (covSK w K) := by
  have h : covSK w K = fun z => ∑ k ∈ K, covTerm w z k := funext fun z => rfl
  rw [h]
  refine continuous_finsetSum _ fun k _ => ?_
  unfold covTerm
  refine (show Continuous (fun z : E d =>
    2 * w k * (1 - Real.cos (2 * Real.pi * inner ℝ (freqVec k) z))) from ?_).smul continuous_const
  refine continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp
    (continuous_const.mul ?_)))
  exact continuous_const.inner continuous_id

lemma continuousAt_annLift {s : ℝ} (hsd : s < (d : ℝ)) (a : ℝ) (R : ℕ) {y : E d}
    (hy : torusProj d y ≠ 0) : ContinuousAt (annLift d s a R) y := by
  have hG : ContDiffAt ℝ 2 (fun y : E d => RieszKernel d s a 0 (torusProj d y)) y :=
    (contDiffAt_kernelLift (a := a) hsd hy).of_le (by norm_cast)
  have hG1 : ContDiffAt ℝ 1 (fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y))) y :=
    hG.fderiv_right (m := 1) le_rfl
  have hD2 : ContinuousAt
      (fderiv ℝ (fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y)))) y :=
    (hG1.fderiv_right (m := 0) le_rfl).continuousAt
  have hP : ContinuousAt (fun y : E d => (covSK (annWeight d R) (annulus d R) y,
      fderiv ℝ (fderiv ℝ (fun y : E d => RieszKernel d s a 0 (torusProj d y))) y)) y :=
    ((continuous_covSK _ _).continuousAt).prodMk hD2
  have h3 := (continuous_hessPair (d := d)).continuousAt.comp hP
  unfold annLift
  exact h3

/-- `T_R` is continuous off `0`. -/
theorem continuousOn_macroAnnT {s : ℝ} (hsd : s < (d : ℝ)) (a : ℝ) (R : ℕ) :
    ContinuousOn (MacroBnd.annT d s a R) {0}ᶜ := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hz' : torusProj d (torusRep d z) = z :=
    RieszPoincare.Providers.TorusKernel.torusProj_torusRep d z
  have he : (fun y => MacroBnd.annT d s a R (torusProj d y)) = annLift d s a R :=
    funext fun y => macroAnnT_torusProj s a R y
  have hne : torusProj d (torusRep d z) ≠ 0 := by rw [hz']; exact hz
  have h1 : ContinuousAt (fun y => MacroBnd.annT d s a R (torusProj d y)) (torusRep d z) := by
    rw [he]; exact continuousAt_annLift hsd a R hne
  have h2 := continuousAt_of_lift h1
  rwa [hz'] at h2

/-! ### Evenness -/

lemma fderiv_comp_neg_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (E d) → F)
    (y : E d) : fderiv ℝ (fun x => f (-x)) y = -fderiv ℝ f (-y) := by
  have h := (ContinuousLinearEquiv.neg ℝ (M := E d)).comp_right_fderiv (f := f) (x := y)
  have e : (fun x => f (-x)) = f ∘ (ContinuousLinearEquiv.neg ℝ (M := E d)) := rfl
  rw [e, h]
  ext v
  simp

lemma fderiv_odd_of_even {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (E d) → F}
    (hf : ∀ y, f (-y) = f y) (y : E d) : fderiv ℝ f (-y) = -fderiv ℝ f y := by
  have h := fderiv_comp_neg_eq f y
  rw [show (fun x => f (-x)) = f from funext hf] at h
  rw [h, neg_neg]

lemma fderiv_fderiv_even {f : (E d) → ℝ} (hf : ∀ y, f (-y) = f y) (y : E d) :
    fderiv ℝ (fderiv ℝ f) (-y) = fderiv ℝ (fderiv ℝ f) y := by
  have hfun : fderiv ℝ f = fun x => -(fderiv ℝ f (-x)) :=
    funext fun x => by rw [fderiv_odd_of_even hf x, neg_neg]
  have h1 : fderiv ℝ (fderiv ℝ f) y = -fderiv ℝ (fun x => fderiv ℝ f (-x)) y := by
    conv_lhs => rw [hfun]
    exact fderiv_fun_neg
  rw [h1, fderiv_comp_neg_eq, neg_neg]

lemma covSK_neg (w : (Fin d → ℤ) → ℝ) (K : Finset (Fin d → ℤ)) (y : E d) :
    covSK w K (-y) = covSK w K y := by
  unfold covSK
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold covTerm
  rw [inner_neg_right, mul_neg, Real.cos_neg]

lemma annLift_neg (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (R : ℕ) (y : E d) : annLift d s a R (-y) = annLift d s a R y := by
  have hg := (RieszPoincare.Providers.TorusKernel.rieszKernel_facts d hd s a hs hsd ha).2.2.1
  have hG : ∀ y : E d, RieszKernel d s a 0 (torusProj d (-y)) = RieszKernel d s a 0 (torusProj d y) :=
    fun y => by rw [torusProj_neg, hg]
  unfold annLift
  rw [covSK_neg, fderiv_fderiv_even hG]

/-- `T_R` is even. -/
theorem macroAnnT_neg (hd : 2 ≤ d) {s a : ℝ} (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (R : ℕ) (z : UnitAddTorus (Fin d)) :
    MacroBnd.annT d s a R (-z) = MacroBnd.annT d s a R z := by
  have hz : torusProj d (torusRep d z) = z :=
    RieszPoincare.Providers.TorusKernel.torusProj_torusRep d z
  have hz' : torusProj d (-torusRep d z) = -z := by rw [torusProj_neg, hz]
  rw [← hz', macroAnnT_torusProj, annLift_neg hd hs hsd ha, ← macroAnnT_torusProj, hz]

end RieszPoincare.Providers.SmoothCase.MBFourier
