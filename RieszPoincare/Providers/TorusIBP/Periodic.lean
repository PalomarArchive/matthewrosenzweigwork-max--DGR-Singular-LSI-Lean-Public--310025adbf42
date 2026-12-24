module

public import Tablet.CoordinateGradient
public import Tablet.SmoothCore
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

@[expose] public section

/-!
# Periodic (torus) integration by parts in lift coordinates

`Configuration d N = Fin N → 𝕋^d` is integrated against Haar (`volume`); a function on the lift
space `E = EuclideanSpace ℝ (Fin N × Fin d)` is *lift-invariant* if it is unchanged by adding
any `v` with `ConfigurationLift v = 0` (a lattice vector).  `configRep` is the representative
in `[0,1)^{N×d}` used by the frozen `CoordinateGradient`.

Main results:
* `integral_fderiv_rep_eq_zero`: `∫_{𝕋} ∂_e F = 0` for `C¹` lift-invariant `F`
  (by translation invariance of Haar measure and differentiation under the integral);
* `torus_weighted_ibp`: the weighted IBP `∫ ρ D_Y f = -∫ f (ρ div Y + D_Y ρ)` on the torus.
-/

open MeasureTheory Filter Topology Set

namespace RieszPoincare.Providers.TorusIBP

/-- The lift space `ℝ^{N×d}`. -/
abbrev LiftSpace (d N : ℕ) := EuclideanSpace ℝ (Fin N × Fin d)

/-- Canonical representative in `[0,1)^{N×d}` (the point used by `CoordinateGradient`). -/
noncomputable def configRep (d N : ℕ) (X : Configuration d N) : LiftSpace d N :=
  WithLp.toLp 2 (fun ij : Fin N × Fin d => (AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2) : ℝ))

variable {d N : ℕ}

@[simp] lemma configRep_apply (X : Configuration d N) (ij : Fin N × Fin d) :
    configRep d N X ij = (AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2) : ℝ) := rfl

@[simp] lemma lift_configRep (X : Configuration d N) :
    ConfigurationLift d N (configRep d N X) = X := by
  funext i j
  simp [ConfigurationLift]

lemma configLift_add (y z : LiftSpace d N) :
    ConfigurationLift d N (y + z) = ConfigurationLift d N y + ConfigurationLift d N z := by
  funext i j
  simp [ConfigurationLift, AddCircle.coe_add]

lemma configLift_sub (y z : LiftSpace d N) :
    ConfigurationLift d N (y - z) = ConfigurationLift d N y - ConfigurationLift d N z := by
  funext i j
  simp [ConfigurationLift, AddCircle.coe_sub]

lemma continuous_configLift : Continuous (ConfigurationLift d N) := by
  unfold ConfigurationLift
  fun_prop

lemma measurable_configRep : Measurable (configRep d N) := by
  unfold configRep
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun ij => ?_)
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco 1 0).measurable.comp
    ((measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)))

instance isAddLeftInvariant_torus (d : ℕ) :
    (volume : Measure (UnitAddTorus (Fin d))).IsAddLeftInvariant :=
  Measure.pi.isAddLeftInvariant _

instance isAddLeftInvariant_config (d N : ℕ) :
    (volume : Measure (Configuration d N)).IsAddLeftInvariant :=
  Measure.pi.isAddLeftInvariant _

/-- Lift-invariance: `F (y + v) = F y` whenever `v` lifts to `0`. -/
def LiftInv {α : Type*} (F : LiftSpace d N → α) : Prop :=
  ∀ y v, ConfigurationLift d N v = 0 → F (y + v) = F y

lemma liftInv_comp_lift {α : Type*} (G : Configuration d N → α) :
    LiftInv (fun y => G (ConfigurationLift d N y)) := by
  intro y v hv
  simp [configLift_add, hv]

lemma LiftInv.eq_rep {α : Type*} {F : LiftSpace d N → α} (hF : LiftInv F) (y : LiftSpace d N) :
    F y = F (configRep d N (ConfigurationLift d N y)) := by
  have hv : ConfigurationLift d N (y - configRep d N (ConfigurationLift d N y)) = 0 := by
    rw [configLift_sub, lift_configRep, sub_self]
  have := hF (configRep d N (ConfigurationLift d N y)) _ hv
  rwa [add_sub_cancel] at this

lemma LiftInv.fderivInv {F : LiftSpace d N → ℝ} (hF : LiftInv F) :
    LiftInv (_root_.fderiv ℝ F) := by
  intro y v hv
  rw [← fderiv_comp_add_right]
  congr 1
  funext z
  exact hF z v hv

lemma LiftInv.fderivInv' {F : LiftSpace d N → LiftSpace d N} (hF : LiftInv F) :
    LiftInv (_root_.fderiv ℝ F) := by
  intro y v hv
  rw [← fderiv_comp_add_right]
  congr 1
  funext z
  exact hF z v hv

/-- The unit cube of representatives. -/
lemma configRep_mem_cube (X : Configuration d N) :
    configRep d N X ∈ WithLp.toLp 2 '' Icc (0 : Fin N × Fin d → ℝ) 1 := by
  refine ⟨_, ⟨fun ij => ?_, fun ij => ?_⟩, rfl⟩
  · exact (AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2)).2.1
  · have := (AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2)).2.2
    simp only [zero_add] at this
    exact this.le

lemma LiftInv.exists_bound {F : LiftSpace d N → ℝ} (hF : LiftInv F) (hc : Continuous F) :
    ∃ C, ∀ y, ‖F y‖ ≤ C := by
  have hK : IsCompact (WithLp.toLp 2 '' Icc (0 : Fin N × Fin d → ℝ) 1 : Set (LiftSpace d N)) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun y => by rw [hF.eq_rep y]; exact hC _ (configRep_mem_cube _)⟩

lemma LiftInv.exists_bound_clm {F : LiftSpace d N → (LiftSpace d N →L[ℝ] ℝ)} (hF : LiftInv F)
    (hc : Continuous F) : ∃ C, ∀ y, ‖F y‖ ≤ C := by
  have hK : IsCompact (WithLp.toLp 2 '' Icc (0 : Fin N × Fin d → ℝ) 1 : Set (LiftSpace d N)) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun y => by rw [hF.eq_rep y]; exact hC _ (configRep_mem_cube _)⟩

/-- A continuous lift-invariant function, read through the representative, is integrable. -/
lemma LiftInv.integrable {F : LiftSpace d N → ℝ} (hF : LiftInv F) (hc : Continuous F) :
    Integrable (fun X => F (configRep d N X)) (volume : Measure (Configuration d N)) := by
  obtain ⟨C, hC⟩ := hF.exists_bound hc
  exact Integrable.mono' (integrable_const C)
    (hc.measurable.comp measurable_configRep).aestronglyMeasurable
    (Eventually.of_forall fun X => hC _)

/-- **Torus fundamental theorem**: `∫_{𝕋^{Nd}} ∂_e F = 0` for `C¹` lift-invariant `F`. -/
theorem integral_fderiv_rep_eq_zero {F : LiftSpace d N → ℝ} (hF : ContDiff ℝ 1 F)
    (hinv : LiftInv F) (e : LiftSpace d N) :
    ∫ X, fderiv ℝ F (configRep d N X) e ∂(volume : Measure (Configuration d N)) = 0 := by
  set Φ : ℝ → ℝ := fun t => ∫ X, F (configRep d N X + t • e) ∂(volume : Measure _) with hΦ
  have hconst : ∀ t, Φ t = Φ 0 := by
    intro t
    have hX : ∀ X, F (configRep d N X + t • e) =
        F (configRep d N (ConfigurationLift d N (t • e) + X)) := by
      intro X
      rw [hinv.eq_rep (configRep d N X + t • e), configLift_add, lift_configRep, add_comm]
    simp only [hΦ, hX, zero_smul, add_zero]
    exact integral_add_left_eq_self (fun X => F (configRep d N X)) _
  have hcd : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hinv.fderivInv.exists_bound_clm hcd
  have hdiff : ∀ y, HasFDerivAt F (fderiv ℝ F y) y := fun y =>
    (hF.differentiable one_ne_zero y).hasFDerivAt
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure
      (Configuration d N))) (x₀ := (0 : ℝ)) (s := univ) univ_mem
    (F := fun t X => F (configRep d N X + t • e))
    (F' := fun t X => fderiv ℝ F (configRep d N X + t • e) e)
    (bound := fun _ => C * ‖e‖)
    (Eventually.of_forall fun t =>
      ((hF.continuous.comp (continuous_add_const (t • e))).measurable.comp
        measurable_configRep).aestronglyMeasurable)
    (by simpa using hinv.integrable hF.continuous)
    (((hcd.clm_apply continuous_const).comp (continuous_add_const ((0 : ℝ) • e))).measurable.comp
        measurable_configRep).aestronglyMeasurable
    (Eventually.of_forall fun X t _ => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))
    (integrable_const _)
    (Eventually.of_forall fun X t _ => by
      have h1 : HasDerivAt (fun t : ℝ => configRep d N X + t • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add (configRep d N X)
      exact (hdiff _).comp_hasDerivAt t h1)
  have h2 : HasDerivAt Φ 0 0 := by
    have : Φ = fun _ => Φ 0 := funext hconst
    rw [this]; exact hasDerivAt_const _ _
  have := key.2.unique h2
  simpa using this

lemma clm_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) (v : EuclideanSpace ℝ ι) :
    L v = ∑ k, v k * L (EuclideanSpace.single k 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v]
  simp [_root_.map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

/-- Weighted torus integration by parts for a general `C¹` lift-invariant field `Y`. -/
theorem torus_weighted_ibp {ρ f : LiftSpace d N → ℝ} {Y : LiftSpace d N → LiftSpace d N}
    (hρ : ContDiff ℝ 1 ρ) (hρi : LiftInv ρ) (hf : ContDiff ℝ 1 f) (hfi : LiftInv f)
    (hY : ContDiff ℝ 1 Y) (hYi : LiftInv Y) :
    ∫ X, ρ (configRep d N X) * fderiv ℝ f (configRep d N X) (Y (configRep d N X))
        ∂(volume : Measure (Configuration d N)) =
      -∫ X, f (configRep d N X) * (ρ (configRep d N X) *
          ∑ k, (fderiv ℝ Y (configRep d N X) (EuclideanSpace.single k 1)) k +
        fderiv ℝ ρ (configRep d N X) (Y (configRep d N X)))
        ∂(volume : Measure (Configuration d N)) := by
  classical
  set e : Fin N × Fin d → LiftSpace d N := fun k => EuclideanSpace.single k 1 with he
  have hYk : ∀ k, ContDiff ℝ 1 (fun X => Y X k) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hY
  have hg : ∀ k, ContDiff ℝ 1 (fun X => ρ X * Y X k) := fun k => hρ.mul (hYk k)
  have hgder : ∀ k X, fderiv ℝ (fun X => ρ X * Y X k) X (e k) =
      fderiv ℝ ρ X (e k) * Y X k + ρ X * (fderiv ℝ Y X (e k)) k := by
    intro k X
    have hYX : HasFDerivAt (fun X => Y X k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ Y X)) X :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp X
        ((hY.differentiable one_ne_zero X).hasFDerivAt)
    have hm : HasFDerivAt (fun X => ρ X * Y X k)
        (ρ X • (EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ Y X) +
          Y X k • fderiv ℝ ρ X) X :=
      ((hρ.differentiable one_ne_zero) X).hasFDerivAt.mul hYX
    rw [hm.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    simp only [EuclideanSpace.proj, PiLp.proj_apply]
    ring
  have hfgder : ∀ k X, fderiv ℝ (fun X => f X * (ρ X * Y X k)) X (e k) =
      fderiv ℝ f X (e k) * (ρ X * Y X k) +
        f X * (fderiv ℝ ρ X (e k) * Y X k + ρ X * (fderiv ℝ Y X (e k)) k) := by
    intro k X
    have hm : HasFDerivAt (fun X => f X * (ρ X * Y X k))
        (f X • fderiv ℝ (fun X => ρ X * Y X k) X + (ρ X * Y X k) • fderiv ℝ f X) X :=
      ((hf.differentiable one_ne_zero) X).hasFDerivAt.mul
        (((hg k).differentiable one_ne_zero) X).hasFDerivAt
    rw [hm.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hgder]
    ring
  have hcf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hcρ : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv one_ne_zero
  have hcY : Continuous (fderiv ℝ Y) := hY.continuous_fderiv one_ne_zero
  have hfi' := hfi.fderivInv
  have hρi' := hρi.fderivInv
  have hYi' := hYi.fderivInv'
  have hint : ∀ k, Integrable (fun X => fderiv ℝ f (configRep d N X) (e k) *
      (ρ (configRep d N X) * Y (configRep d N X) k)) (volume : Measure (Configuration d N)) :=
    fun k => LiftInv.integrable (F := fun y => fderiv ℝ f y (e k) * (ρ y * Y y k))
      (fun y v hv => by simp only [hfi' y v hv, hρi y v hv, hYi y v hv])
      ((hcf.clm_apply continuous_const).mul (hg k).continuous)
  have hint' : ∀ k, Integrable (fun X => f (configRep d N X) *
      (fderiv ℝ ρ (configRep d N X) (e k) * Y (configRep d N X) k +
        ρ (configRep d N X) * (fderiv ℝ Y (configRep d N X) (e k)) k))
      (volume : Measure (Configuration d N)) :=
    fun k => LiftInv.integrable
      (F := fun y => f y * (fderiv ℝ ρ y (e k) * Y y k + ρ y * (fderiv ℝ Y y (e k)) k))
      (fun y v hv => by simp only [hfi y v hv, hρi' y v hv, hYi y v hv, hρi y v hv,
        hYi' y v hv])
      (hf.continuous.mul (((hcρ.clm_apply continuous_const).mul (hYk k).continuous).add
        (hρ.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
          (hcY.clm_apply continuous_const)))))
  have hk : ∀ k, ∫ X, fderiv ℝ f (configRep d N X) (e k) *
      (ρ (configRep d N X) * Y (configRep d N X) k) ∂(volume : Measure (Configuration d N)) =
      -∫ X, f (configRep d N X) * (fderiv ℝ ρ (configRep d N X) (e k) *
        Y (configRep d N X) k + ρ (configRep d N X) * (fderiv ℝ Y (configRep d N X) (e k)) k)
        ∂(volume : Measure (Configuration d N)) := by
    intro k
    have h0 := integral_fderiv_rep_eq_zero (F := fun X => f X * (ρ X * Y X k))
      (hf.mul (hg k)) (fun y v hv => by simp only [hfi y v hv, hρi y v hv, hYi y v hv]) (e k)
    simp only [hfgder] at h0
    rw [integral_add (hint k) (hint' k)] at h0
    linarith
  calc ∫ X, ρ (configRep d N X) * fderiv ℝ f (configRep d N X) (Y (configRep d N X))
        ∂(volume : Measure (Configuration d N))
      = ∫ X, ∑ k, fderiv ℝ f (configRep d N X) (e k) *
          (ρ (configRep d N X) * Y (configRep d N X) k) ∂(volume : Measure _) := by
        congr 1; funext X
        rw [clm_apply_eq_sum (fderiv ℝ f _) (Y _), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, ∫ X, fderiv ℝ f (configRep d N X) (e k) *
          (ρ (configRep d N X) * Y (configRep d N X) k) ∂(volume : Measure _) :=
        integral_finsetSum _ fun k _ => hint k
    _ = ∑ k, -∫ X, f (configRep d N X) * (fderiv ℝ ρ (configRep d N X) (e k) *
          Y (configRep d N X) k + ρ (configRep d N X) * (fderiv ℝ Y (configRep d N X) (e k)) k)
          ∂(volume : Measure _) :=
        Finset.sum_congr rfl fun k _ => hk k
    _ = -∫ X, ∑ k, f (configRep d N X) * (fderiv ℝ ρ (configRep d N X) (e k) *
          Y (configRep d N X) k + ρ (configRep d N X) * (fderiv ℝ Y (configRep d N X) (e k)) k)
          ∂(volume : Measure _) := by
        rw [integral_finsetSum _ fun k _ => hint' k, Finset.sum_neg_distrib]
    _ = _ := by
        congr 2; funext X
        rw [clm_apply_eq_sum (fderiv ℝ ρ _) (Y _), Finset.mul_sum, ← Finset.sum_add_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by simp only [he]; ring

end RieszPoincare.Providers.TorusIBP
