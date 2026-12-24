module

public import RieszPoincare.Providers.TorusIBP.FirstOrder
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Second-order integration by parts on the torus (`eq:general-second` on `𝕋^d`)

Route (as in the Euclidean provider): the density is `σ²` with `σ = √(flatWeight)` realised as
`flatWeight g √q (β/2)`, whose lift is `C²` across collisions.  Two applications of the torus
weighted IBP give the generic identity; off collisions `Dσ = -(σ/2) DU`, which turns it into
eq:general-second; collisions are Haar-null.

Integrals over the torus are transported to the pushforward `repMeasure` of Haar measure by the
`[0,1)`-representative; it is finite and supported in a compact cube, so every continuous
function is integrable for it.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace RieszPoincare.Providers.TorusIBP

variable {d N : ℕ}

/-- Pushforward of Haar measure on the torus by the `[0,1)`-representative. -/
noncomputable def repMeasure (d N : ℕ) : Measure (LiftSpace d N) :=
  Measure.map (configRep d N) (volume : Measure (Configuration d N))

instance : IsFiniteMeasure (repMeasure d N) := by
  unfold repMeasure; infer_instance

lemma integral_repMeasure {F : LiftSpace d N → ℝ} (hF : Continuous F) :
    ∫ y, F y ∂repMeasure d N = ∫ X, F (configRep d N X) ∂(volume : Measure _) :=
  integral_map measurable_configRep.aemeasurable hF.aestronglyMeasurable

lemma integrable_repMeasure {F : LiftSpace d N → ℝ} (hF : Continuous F) :
    Integrable F (repMeasure d N) := by
  set K := (WithLp.toLp 2 '' Icc (0 : Fin N × Fin d → ℝ) 1 : Set (LiftSpace d N))
  have hK : IsCompact K := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  have hae : ∀ᵐ y ∂repMeasure d N, y ∈ K := by
    unfold repMeasure
    exact (ae_map_iff measurable_configRep.aemeasurable hK.isClosed.measurableSet).mpr
      (Eventually.of_forall fun X => configRep_mem_cube X)
  exact Integrable.mono' (integrable_const C) hF.aestronglyMeasurable
    (hae.mono fun y hy => hC y hy)

lemma integrable_comp_rep {F : LiftSpace d N → ℝ} (hF : Continuous F) :
    Integrable (fun X => F (configRep d N X)) (volume : Measure (Configuration d N)) :=
  (integrable_map_measure hF.aestronglyMeasurable measurable_configRep.aemeasurable).mp
    (integrable_repMeasure hF)

/-- Directional derivative `D_Y f`. -/
noncomputable def dD (f : LiftSpace d N → ℝ) (Y : LiftSpace d N → LiftSpace d N)
    (y : LiftSpace d N) : ℝ :=
  fderiv ℝ f y (Y y)

lemma contDiff_dD {f : LiftSpace d N → ℝ} {Y : LiftSpace d N → LiftSpace d N}
    (hf : ContDiff ℝ 2 f) (hY : ContDiff ℝ 1 Y) : ContDiff ℝ 1 (dD f Y) :=
  (hf.fderiv_right (m := 1) le_rfl).clm_apply hY

lemma contDiff_cdiv {Y : LiftSpace d N → LiftSpace d N} (hY : ContDiff ℝ 2 Y) :
    ContDiff ℝ 1 (cdiv Y) := by
  unfold cdiv
  refine ContDiff.sum fun k _ => ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
    ((hY.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)

lemma LiftInv.dD {f : LiftSpace d N → ℝ} {Y : LiftSpace d N → LiftSpace d N}
    (hf : LiftInv f) (hY : LiftInv Y) : LiftInv (TorusIBP.dD f Y) := fun y v hv => by
  simp only [TorusIBP.dD, hf.fderivInv y v hv, hY y v hv]

lemma LiftInv.cdiv {Y : LiftSpace d N → LiftSpace d N} (hY : LiftInv Y) :
    LiftInv (TorusIBP.cdiv Y) := fun y v hv => by
  simp only [TorusIBP.cdiv, hY.fderivInv' y v hv]

/-- `torus_weighted_ibp` against `repMeasure`. -/
theorem torus_weighted_ibp' {ρ f : LiftSpace d N → ℝ} {Y : LiftSpace d N → LiftSpace d N}
    (hρ : ContDiff ℝ 1 ρ) (hρi : LiftInv ρ) (hf : ContDiff ℝ 1 f) (hfi : LiftInv f)
    (hY : ContDiff ℝ 1 Y) (hYi : LiftInv Y) :
    ∫ y, ρ y * fderiv ℝ f y (Y y) ∂repMeasure d N =
      -∫ y, f y * (ρ y * cdiv Y y + fderiv ℝ ρ y (Y y)) ∂repMeasure d N := by
  have hcf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hcρ : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv one_ne_zero
  have hcY : Continuous (fderiv ℝ Y) := hY.continuous_fderiv one_ne_zero
  have hcdiv : Continuous (cdiv Y) := continuous_finsetSum _ fun k _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (hcY.clm_apply continuous_const)
  rw [integral_repMeasure (F := fun y => ρ y * fderiv ℝ f y (Y y))
      (hρ.continuous.mul (hcf.clm_apply hY.continuous)),
    integral_repMeasure (F := fun y => f y * (ρ y * cdiv Y y + fderiv ℝ ρ y (Y y)))
      (hf.continuous.mul ((hρ.continuous.mul hcdiv).add (hcρ.clm_apply hY.continuous)))]
  exact torus_weighted_ibp hρ hρi hf hfi hY hYi

lemma second_order_algebra {σ n Dn h Dh dv Ddv : LiftSpace d N → ℝ} (hσ : Continuous σ)
    (hn : Continuous n) (hDn : Continuous Dn) (hhC : Continuous h) (hDh : Continuous Dh)
    (hdv : Continuous dv) (hDdv : Continuous Ddv)
    (hI : ∫ X, σ X ^ 2 * (2 * h X * Dh X * dv X + h X ^ 2 * Ddv X) ∂repMeasure d N =
      -∫ X, h X ^ 2 * dv X * (σ X ^ 2 * dv X + 2 * σ X * n X) ∂repMeasure d N)
    (hII : ∫ X, 2 * σ X * n X * (2 * h X * Dh X) ∂repMeasure d N =
      -∫ X, h X ^ 2 * (2 * σ X * n X * dv X + (2 * n X * n X + 2 * σ X * Dn X))
        ∂repMeasure d N) :
    ∫ X, (σ X ^ 2 * h X ^ 2 * Ddv X - h X ^ 2 * (2 * n X ^ 2 - 2 * σ X * Dn X))
        ∂repMeasure d N =
      ∫ X, σ X ^ 2 * Dh X ^ 2 ∂repMeasure d N -
        ∫ X, (σ X * Dh X + h X * (σ X * dv X + 2 * n X)) ^ 2 ∂repMeasure d N := by
  have I : ∀ F : LiftSpace d N → ℝ, Continuous F → Integrable F (repMeasure d N) :=
    fun F hF => integrable_repMeasure hF
  have iR1 : Integrable (fun X => σ X ^ 2 * Dh X ^ 2) (repMeasure d N) := I _ (by fun_prop)
  have iR2 : Integrable (fun X => (σ X * Dh X + h X * (σ X * dv X + 2 * n X)) ^ 2)
    (repMeasure d N) := I _ (by fun_prop)
  have ia1 : Integrable (fun X => σ X ^ 2 * (2 * h X * Dh X * dv X + h X ^ 2 * Ddv X))
    (repMeasure d N) := I _ (by fun_prop)
  have ib1 : Integrable (fun X => h X ^ 2 * dv X * (σ X ^ 2 * dv X + 2 * σ X * n X))
    (repMeasure d N) := I _ (by fun_prop)
  have ia2 : Integrable (fun X => 2 * σ X * n X * (2 * h X * Dh X)) (repMeasure d N) :=
    I _ (by fun_prop)
  have ib2 : Integrable (fun X => h X ^ 2 * (2 * σ X * n X * dv X +
      (2 * n X * n X + 2 * σ X * Dn X))) (repMeasure d N) := I _ (by fun_prop)
  have iS : Integrable (fun X => σ X ^ 2 * Dh X ^ 2 -
      (σ X * Dh X + h X * (σ X * dv X + 2 * n X)) ^ 2) (repMeasure d N) := iR1.sub iR2
  have i1 : Integrable (fun X => σ X ^ 2 * (2 * h X * Dh X * dv X + h X ^ 2 * Ddv X) +
      h X ^ 2 * dv X * (σ X ^ 2 * dv X + 2 * σ X * n X)) (repMeasure d N) := ia1.add ib1
  have i2 : Integrable (fun X => 2 * σ X * n X * (2 * h X * Dh X) +
      h X ^ 2 * (2 * σ X * n X * dv X + (2 * n X * n X + 2 * σ X * Dn X)))
      (repMeasure d N) := ia2.add ib2
  have i12 : Integrable (fun X => (σ X ^ 2 * (2 * h X * Dh X * dv X + h X ^ 2 * Ddv X) +
      h X ^ 2 * dv X * (σ X ^ 2 * dv X + 2 * σ X * n X)) +
      (2 * σ X * n X * (2 * h X * Dh X) +
      h X ^ 2 * (2 * σ X * n X * dv X + (2 * n X * n X + 2 * σ X * Dn X)))) (repMeasure d N) :=
    i1.add i2
  have key : ∫ X, (σ X ^ 2 * h X ^ 2 * Ddv X - h X ^ 2 * (2 * n X ^ 2 - 2 * σ X * Dn X))
      ∂repMeasure d N =
      ∫ X, ((σ X ^ 2 * Dh X ^ 2 - (σ X * Dh X + h X * (σ X * dv X + 2 * n X)) ^ 2) +
        ((σ X ^ 2 * (2 * h X * Dh X * dv X + h X ^ 2 * Ddv X) +
          h X ^ 2 * dv X * (σ X ^ 2 * dv X + 2 * σ X * n X)) +
        (2 * σ X * n X * (2 * h X * Dh X) +
          h X ^ 2 * (2 * σ X * n X * dv X + (2 * n X * n X + 2 * σ X * Dn X)))))
        ∂repMeasure d N := by
    congr 1; funext X; ring
  rw [integral_add iS i12, integral_sub iR1 iR2, integral_add i1 i2, integral_add ia1 ib1,
    integral_add ia2 ib2, hI, hII] at key
  linarith

/-- Generic second-order torus IBP (weight `σ²`). -/
theorem torus_weighted_second_order {σ h : LiftSpace d N → ℝ} {Y : LiftSpace d N → LiftSpace d N}
    (hσ : ContDiff ℝ 2 σ) (hσi : LiftInv σ) (hh : ContDiff ℝ 1 h) (hhi : LiftInv h)
    (hY : ContDiff ℝ 2 Y) (hYi : LiftInv Y) :
    ∫ X, (σ X ^ 2 * h X ^ 2 * dD (cdiv Y) Y X -
      h X ^ 2 * (2 * dD σ Y X ^ 2 - 2 * σ X * dD (dD σ Y) Y X)) ∂repMeasure d N =
      ∫ X, σ X ^ 2 * dD h Y X ^ 2 ∂repMeasure d N -
        ∫ X, (σ X * dD h Y X + h X * (σ X * cdiv Y X + 2 * dD σ Y X)) ^ 2 ∂repMeasure d N := by
  have hY1 : ContDiff ℝ 1 Y := hY.of_le one_le_two
  have hσ1 : ContDiff ℝ 1 σ := hσ.of_le one_le_two
  have hn : ContDiff ℝ 1 (dD σ Y) := contDiff_dD hσ hY1
  have hdv : ContDiff ℝ 1 (cdiv Y) := contDiff_cdiv hY
  have cD : ∀ {f : LiftSpace d N → ℝ}, ContDiff ℝ 1 f → Continuous (dD f Y) := fun hf =>
    (hf.continuous_fderiv one_ne_zero).clm_apply hY1.continuous
  have dA : ∀ {f : LiftSpace d N → ℝ}, ContDiff ℝ 1 f → ∀ X, HasFDerivAt f (fderiv ℝ f X) X :=
    fun hf X => (hf.differentiable one_ne_zero X).hasFDerivAt
  have hD1 : ∀ X, fderiv ℝ (fun X => h X ^ 2 * cdiv Y X) X (Y X) =
      2 * h X * dD h Y X * cdiv Y X + h X ^ 2 * dD (cdiv Y) Y X := by
    intro X
    have hm : HasFDerivAt (fun X => h X ^ 2 * cdiv Y X) _ X := ((dA hh X).pow 2).mul (dA hdv X)
    rw [hm.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dD]
    push_cast; ring
  have hD2 : ∀ X, fderiv ℝ (fun X => σ X ^ 2) X (Y X) = 2 * σ X * dD σ Y X := by
    intro X
    rw [((dA hσ1 X).pow 2).fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, dD]
    push_cast; ring
  have hD3 : ∀ X, fderiv ℝ (fun X => h X ^ 2) X (Y X) = 2 * h X * dD h Y X := by
    intro X
    rw [((dA hh X).pow 2).fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, dD]
    push_cast; ring
  have hD4 : ∀ X, fderiv ℝ (fun X => 2 * σ X * dD σ Y X) X (Y X) =
      2 * dD σ Y X * dD σ Y X + 2 * σ X * dD (dD σ Y) Y X := by
    intro X
    have hm : HasFDerivAt (fun X => 2 * σ X * dD σ Y X) _ X :=
      (((dA hσ1 X).const_mul 2)).mul (dA hn X)
    rw [hm.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dD]
    ring
  have hni : LiftInv (dD σ Y) := hσi.dD hYi
  have hdvi : LiftInv (cdiv Y) := hYi.cdiv
  have h1 := torus_weighted_ibp' (ρ := fun X => σ X ^ 2) (f := fun X => h X ^ 2 * cdiv Y X)
    (hσ1.pow 2) (fun y v hv => by simp only [hσi y v hv]) ((hh.pow 2).mul hdv)
    (fun y v hv => by simp only [hhi y v hv, hdvi y v hv]) hY1 hYi
  have h2 := torus_weighted_ibp' (ρ := fun X => 2 * σ X * dD σ Y X) (f := fun X => h X ^ 2)
    ((contDiff_const.mul hσ1).mul hn) (fun y v hv => by simp only [hσi y v hv, hni y v hv])
    (hh.pow 2) (fun y v hv => by simp only [hhi y v hv]) hY1 hYi
  simp only [hD1, hD2, hD3, hD4] at h1 h2
  exact second_order_algebra hσ.continuous hn.continuous (cD hn) hh.continuous (cD hh)
    hdv.continuous (cD hdv) h1 h2

/-- Local version: if `Dσ = -(σ/2) DU` near `y` and `σ y ≠ 0`, then
`σ² D_Y² U = 2 n² - 2 σ D_Y n` at `y` (`n = D_Y σ`). -/
lemma sigma_sq_dD_dD_U_local {σ U : LiftSpace d N → ℝ} {Y : LiftSpace d N → LiftSpace d N}
    (hσ : ContDiff ℝ 2 σ) (hY : ContDiff ℝ 1 Y) {y : LiftSpace d N}
    (hrel : ∀ᶠ y' in 𝓝 y, fderiv ℝ σ y' = -(σ y' / 2) • fderiv ℝ U y') (h0 : σ y ≠ 0) :
    σ y ^ 2 * dD (dD U Y) Y y = 2 * dD σ Y y ^ 2 - 2 * σ y * dD (dD σ Y) Y y := by
  have hσ1 : ContDiff ℝ 1 σ := hσ.of_le one_le_two
  have hn : ContDiff ℝ 1 (dD σ Y) := contDiff_dD hσ hY
  have hσd : DifferentiableAt ℝ σ y := hσ1.differentiable one_ne_zero y
  have hnd : DifferentiableAt ℝ (dD σ Y) y := hn.differentiable one_ne_zero y
  have hrel' : ∀ᶠ y' in 𝓝 y, σ y' * dD U Y y' = -2 * dD σ Y y' := by
    filter_upwards [hrel] with y' hy'
    simp only [dD, hy', _root_.smul_apply, smul_eq_mul]
    ring
  have hev : dD U Y =ᶠ[𝓝 y] fun y' => (-2 * dD σ Y y') * σ⁻¹ y' := by
    filter_upwards [hσ1.continuous.continuousAt.eventually_ne h0, hrel'] with y' hy' h'
    simp only [Pi.inv_apply]
    field_simp
    linarith
  have hgd : DifferentiableAt ℝ (dD U Y) y :=
    (((hnd.const_mul (-2)).mul (hσd.inv h0))).congr_of_eventuallyEq hev
  have hder : fderiv ℝ (fun y' => σ y' * dD U Y y') y =
      fderiv ℝ (fun y' => -2 * dD σ Y y') y := Filter.EventuallyEq.fderiv_eq hrel'
  have hm1 : HasFDerivAt (fun y' => σ y' * dD U Y y') _ y :=
    hσd.hasFDerivAt.mul hgd.hasFDerivAt
  have hm2 : HasFDerivAt (fun y' => -2 * dD σ Y y') _ y :=
    (hnd.hasFDerivAt).const_mul (-2)
  rw [hm1.fderiv, hm2.fderiv] at hder
  have hder' := congrArg (fun L => L (Y y)) hder
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at hder'
  have h3 : σ y * dD (dD U Y) Y y + dD U Y y * dD σ Y y = -2 * dD (dD σ Y) Y y := by
    simpa [dD] using hder'
  have h4 : σ y * dD U Y y = -2 * dD σ Y y := hrel'.self_of_nhds
  have : σ y ^ 2 * dD (dD U Y) Y y =
      σ y * (σ y * dD (dD U Y) Y y + dD U Y y * dD σ Y y) -
        (σ y * dD U Y y) * dD σ Y y := by ring
  rw [this, h3, h4]; ring

/-! ### The half weight `σ̃ = √W̃` -/

lemma contDiff_halfWeight_lift (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) {q : UnitAddTorus (Fin d) → ℝ}
    (hq : ContDiff ℝ 2 (fun z => q (TorusLift d z))) (hq0 : ∀ x, 0 < q x) :
    ContDiff ℝ 2 (fun y : LiftSpace d N =>
      flatWeight (RieszKernel d s a 0) (fun x => √(q x)) (β / 2) (ConfigurationLift d N y)) :=
  contDiff_flatWeight_lift hd hs hsd ha (by positivity)
    (hq.sqrt fun z => (hq0 _).ne')

/-- Off collisions, `D σ̃ = -(σ̃/2) D Ũ`. -/
lemma halfWeight_fderiv_rel (g q : UnitAddTorus (Fin d) → ℝ) (hq0 : ∀ x, 0 < q x) (β : ℝ)
    {y : LiftSpace d N} (hy : ConfigurationLift d N y ∉ CollisionSet d N)
    (hσ : DifferentiableAt ℝ
      (fun y => flatWeight g (fun x => √(q x)) (β / 2) (ConfigurationLift d N y)) y) :
    fderiv ℝ (fun y => flatWeight g (fun x => √(q x)) (β / 2) (ConfigurationLift d N y)) y =
      -(flatWeight g (fun x => √(q x)) (β / 2) (ConfigurationLift d N y) / 2) •
        fderiv ℝ (fun y => torusPotential g q β (ConfigurationLift d N y)) y := by
  set σ := fun y : LiftSpace d N =>
    flatWeight g (fun x => √(q x)) (β / 2) (ConfigurationLift d N y) with hσdef
  have hopen : IsOpen {y : LiftSpace d N | ConfigurationLift d N y ∉ CollisionSet d N} :=
    isClosed_collisionSet.isOpen_compl.preimage continuous_configLift
  have hsq : ∀ y', σ y' ^ 2 = flatWeight g q β (ConfigurationLift d N y') := fun y' =>
    flatWeight_half_sq g q (fun x => (hq0 x).le) β _
  have hpos : ∀ y' : LiftSpace d N, ConfigurationLift d N y' ∉ CollisionSet d N →
      0 < σ y' := fun y' hy' => by
    have h1 : 0 < σ y' ^ 2 := by
      rw [hsq, flatWeight_eq_gibbsWeight g q β hy', gibbsWeight_eq_exp g q hq0]
      exact Real.exp_pos _
    have h2 : 0 ≤ σ y' := flatWeight_nonneg _ _ (fun x => Real.sqrt_nonneg _) _ _
    rcases h2.eq_or_lt with h | h
    · rw [← h] at h1; simp at h1
    · exact h
  have hU : HasFDerivAt (fun y => torusPotential g q β (ConfigurationLift d N y))
      ((-2 : ℝ) • ((σ y)⁻¹ • fderiv ℝ σ y)) y := by
    refine ((hσ.hasFDerivAt.log (hpos y hy).ne').const_smul (-2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hy] with y' hy'
    have h1 : flatWeight g q β (ConfigurationLift d N y') =
        Real.exp (-torusPotential g q β (ConfigurationLift d N y')) := by
      rw [flatWeight_eq_gibbsWeight g q β hy', gibbsWeight_eq_exp g q hq0]
    have h2 : Real.log (σ y') = -torusPotential g q β (ConfigurationLift d N y') / 2 := by
      have := congrArg Real.log ((hsq y').trans h1)
      rw [Real.log_pow, Real.log_exp] at this
      push_cast at this
      linarith
    simp only [Pi.smul_apply, smul_eq_mul, h2]
    ring
  show fderiv ℝ σ y = -(σ y / 2) •
    fderiv ℝ (fun y => torusPotential g q β (ConfigurationLift d N y)) y
  rw [hU.fderiv]
  have hne := (hpos y hy).ne'
  ext v
  simp only [_root_.smul_apply, smul_eq_mul]
  field_simp

/-- **eq:general-second on the torus** (general `C²` field): second-order IBP for the canonical
law of the periodic Riesz kernel, all integrands proved integrable. -/
theorem torus_general_second (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) (q : UnitAddTorus (Fin d) → ℝ)
    (hq : ContDiff ℝ 2 (fun z => q (TorusLift d z))) (hq0 : ∀ x, 0 < q x)
    (h : Configuration d N → ℝ) (hh : ContDiff ℝ 1 (fun y => h (ConfigurationLift d N y)))
    (Y : Configuration d N → EuclideanSpace ℝ (Fin N × Fin d))
    (hY : ContDiff ℝ 2 (fun y => Y (ConfigurationLift d N y))) :
    let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
    let U : Configuration d N → ℝ := fun X =>
      -∑ i, Real.log (q (X i)) + β * PairEnergy (RieszKernel d s a 0) X
    let divY : Configuration d N → ℝ := fun X => ∑ k, CoordinateGradient (fun X => Y X k) X k
    let DYU : Configuration d N → ℝ := fun X => inner ℝ (CoordinateGradient U X) (Y X)
    let Dh : Configuration d N → ℝ := fun X => inner ℝ (CoordinateGradient h X) (Y X)
    Integrable (fun X => h X ^ 2 * (inner ℝ (CoordinateGradient divY X) (Y X) -
      inner ℝ (CoordinateGradient DYU X) (Y X))) P ∧
    Integrable (fun X => Dh X ^ 2) P ∧
    Integrable (fun X => (Dh X + h X * (divY X - DYU X)) ^ 2) P ∧
    ∫ X, h X ^ 2 * (inner ℝ (CoordinateGradient divY X) (Y X) -
      inner ℝ (CoordinateGradient DYU X) (Y X)) ∂P =
      ∫ X, Dh X ^ 2 ∂P - ∫ X, (Dh X + h X * (divY X - DYU X)) ^ 2 ∂P ∧
    ∫ X, h X ^ 2 * (inner ℝ (CoordinateGradient divY X) (Y X) -
      inner ℝ (CoordinateGradient DYU X) (Y X)) ∂P ≤ ∫ X, Dh X ^ 2 ∂P := by
  intro P U divY DYU Dh
  have hd1 : 1 ≤ d := by omega
  set g := RieszKernel d s a 0
  set ht : LiftSpace d N → ℝ := fun y => h (ConfigurationLift d N y) with hht
  set Yt : LiftSpace d N → LiftSpace d N := fun y => Y (ConfigurationLift d N y) with hYt
  set Ut : LiftSpace d N → ℝ := fun y => U (ConfigurationLift d N y) with hUt
  set Wt : LiftSpace d N → ℝ := fun y => flatWeight g q β (ConfigurationLift d N y) with hWt
  set σ : LiftSpace d N → ℝ :=
    fun y => flatWeight g (fun x => √(q x)) (β / 2) (ConfigurationLift d N y) with hσdef
  have hσ : ContDiff ℝ 2 σ := contDiff_halfWeight_lift hd hs hsd ha hβ hq hq0
  have hW : ContDiff ℝ 1 Wt := contDiff_flatWeight_lift hd hs hsd ha hβ (hq.of_le one_le_two)
  have hσW : ∀ y, Wt y = σ y ^ 2 := fun y =>
    (flatWeight_half_sq g q (fun x => (hq0 x).le) β _).symm
  have hσi : LiftInv σ := liftInv_comp_lift _
  have hhi : LiftInv ht := liftInv_comp_lift _
  have hYi : LiftInv Yt := liftInv_comp_lift _
  have hUi : LiftInv Ut := liftInv_comp_lift _
  have hY1 : ContDiff ℝ 1 Yt := hY.of_le one_le_two
  have hW0 : ∀ X : Configuration d N, 0 ≤ flatWeight g q β X :=
    flatWeight_nonneg g q (fun x => (hq0 x).le) β
  set Z := ∫ X, flatWeight g q β X ∂(volume : Measure (Configuration d N)) with hZ
  have hZ0 : 0 ≤ Z⁻¹ := inv_nonneg.mpr (integral_nonneg hW0)
  set ρ : Configuration d N → ℝ := fun X => Z⁻¹ * flatWeight g q β X with hρ
  have hρrep : ∀ X, ρ X = Z⁻¹ * Wt (configRep d N X) := fun X => by
    simp only [hρ, hWt, lift_configRep]
  have hρm : Measurable ρ := by
    have : ρ = fun X => Z⁻¹ * Wt (configRep d N X) := funext hρrep
    rw [this]
    exact measurable_const.mul (hW.continuous.measurable.comp measurable_configRep)
  have hρ0 : ∀ X, 0 ≤ ρ X := fun X => mul_nonneg hZ0 (hW0 X)
  have hP : P = (volume : Measure (Configuration d N)).withDensity
      (fun X => ENNReal.ofReal (ρ X)) := canonicalLaw_eq_withDensity hd1 g q β
  -- transfer: lifted functions
  have hdivL : ∀ y, divY (ConfigurationLift d N y) = cdiv Yt y := fun y => by
    rw [show divY (ConfigurationLift d N y) = cdiv Yt (configRep d N (ConfigurationLift d N y))
      from divergence_eq_cdiv Y (hY1.differentiable one_ne_zero) _]
    exact (hYi.cdiv.eq_rep y).symm
  have hDYUL : ∀ y, DYU (ConfigurationLift d N y) = dD Ut Yt y := fun y => by
    show inner ℝ _ _ = _
    rw [inner_coordinateGradient]
    rw [show Y (ConfigurationLift d N y) = Yt (configRep d N (ConfigurationLift d N y)) by
      simp only [hYt, lift_configRep]]
    exact ((hUi.dD hYi).eq_rep y).symm
  have edivL : (fun y => divY (ConfigurationLift d N y)) = cdiv Yt := funext hdivL
  have eDYUL : (fun y => DYU (ConfigurationLift d N y)) = dD Ut Yt := funext hDYUL
  have eY : ∀ X, Y X = Yt (configRep d N X) := fun X => by simp only [hYt, lift_configRep]
  have eh : ∀ X, h X = ht (configRep d N X) := fun X => by simp only [hht, lift_configRep]
  have e1 : ∀ X, inner ℝ (CoordinateGradient divY X) (Y X) =
      dD (cdiv Yt) Yt (configRep d N X) := fun X => by
    rw [inner_coordinateGradient, edivL, eY]; rfl
  have e2 : ∀ X, inner ℝ (CoordinateGradient DYU X) (Y X) =
      dD (dD Ut Yt) Yt (configRep d N X) := fun X => by
    rw [inner_coordinateGradient, eDYUL, eY]; rfl
  have e3 : ∀ X, Dh X = dD ht Yt (configRep d N X) := fun X => by
    show inner ℝ _ _ = _
    rw [inner_coordinateGradient, eY]; rfl
  have e4 : ∀ X, divY X = cdiv Yt (configRep d N X) := fun X => by
    rw [← hdivL, lift_configRep]
  have e5 : ∀ X, DYU X = dD Ut Yt (configRep d N X) := fun X => by
    rw [← hDYUL, lift_configRep]
  -- pointwise relations off collisions
  have hrelAt : ∀ y : LiftSpace d N, ConfigurationLift d N y ∉ CollisionSet d N →
      fderiv ℝ σ y = -(σ y / 2) • fderiv ℝ Ut y := fun y hy =>
    halfWeight_fderiv_rel g q hq0 β hy (hσ.differentiable two_ne_zero y)
  have hopen : IsOpen {y : LiftSpace d N | ConfigurationLift d N y ∉ CollisionSet d N} :=
    isClosed_collisionSet.isOpen_compl.preimage continuous_configLift
  have hσpos : ∀ y : LiftSpace d N, ConfigurationLift d N y ∉ CollisionSet d N → σ y ≠ 0 :=
    fun y hy h0 => by
      have : Wt y = 0 := by rw [hσW, h0]; ring
      rw [hWt] at this
      simp only at this
      rw [flatWeight_eq_gibbsWeight g q β hy, gibbsWeight_eq_exp g q hq0] at this
      exact (Real.exp_pos _).ne' this
  have hA : ∀ y : LiftSpace d N, ConfigurationLift d N y ∉ CollisionSet d N →
      σ y ^ 2 * dD (dD Ut Yt) Yt y = 2 * dD σ Yt y ^ 2 - 2 * σ y * dD (dD σ Yt) Yt y :=
    fun y hy => sigma_sq_dD_dD_U_local hσ hY1
      (by filter_upwards [hopen.mem_nhds hy] with y' hy' using hrelAt y' hy') (hσpos y hy)
  have hB : ∀ y : LiftSpace d N, ConfigurationLift d N y ∉ CollisionSet d N →
      σ y * dD Ut Yt y = -2 * dD σ Yt y := fun y hy => by
    simp only [dD, hrelAt y hy, _root_.smul_apply, smul_eq_mul]; ring
  have aeNC := ae_not_collision (N := N) hd1
  -- the three weighted integrands, a.e. in lift form
  set A1 : LiftSpace d N → ℝ := fun y => σ y ^ 2 * ht y ^ 2 * dD (cdiv Yt) Yt y -
      ht y ^ 2 * (2 * dD σ Yt y ^ 2 - 2 * σ y * dD (dD σ Yt) Yt y) with hA1
  set A2 : LiftSpace d N → ℝ := fun y => σ y ^ 2 * dD ht Yt y ^ 2 with hA2
  set A3 : LiftSpace d N → ℝ :=
    fun y => (σ y * dD ht Yt y + ht y * (σ y * cdiv Yt y + 2 * dD σ Yt y)) ^ 2 with hA3
  have hn : ContDiff ℝ 1 (dD σ Yt) := contDiff_dD hσ hY1
  have cD : ∀ {f : LiftSpace d N → ℝ}, ContDiff ℝ 1 f → Continuous (dD f Yt) := fun hf =>
    (hf.continuous_fderiv one_ne_zero).clm_apply hY1.continuous
  have hcdiv : ContDiff ℝ 1 (cdiv Yt) := contDiff_cdiv hY
  have cA1 : Continuous A1 := by
    have := cD hcdiv; have := cD hn; have := hσ.continuous; have := hh.continuous
    have := hn.continuous
    fun_prop
  have cA2 : Continuous A2 := by
    have := cD hh; have := hσ.continuous; fun_prop
  have cA3 : Continuous A3 := by
    have := cD hh; have := hσ.continuous; have := hh.continuous; have := hcdiv.continuous
    have := hn.continuous; fun_prop
  have w1 : (fun X => Z⁻¹ * Wt (configRep d N X) * (ht (configRep d N X) ^ 2 *
      (dD (cdiv Yt) Yt (configRep d N X) - dD (dD Ut Yt) Yt (configRep d N X)))) =ᵐ[volume]
      fun X => Z⁻¹ * A1 (configRep d N X) := by
    filter_upwards [aeNC] with X hX
    have hX' : ConfigurationLift d N (configRep d N X) ∉ CollisionSet d N := by
      rwa [lift_configRep]
    rw [hσW]; simp only [hA1]
    linear_combination (-(Z⁻¹ * ht (configRep d N X) ^ 2)) * hA _ hX'
  have w2 : (fun X => Z⁻¹ * Wt (configRep d N X) * dD ht Yt (configRep d N X) ^ 2) =
      fun X => Z⁻¹ * A2 (configRep d N X) := by
    funext X; rw [hσW]; simp only [hA2]; ring
  have w3 : (fun X => Z⁻¹ * Wt (configRep d N X) * (dD ht Yt (configRep d N X) +
      ht (configRep d N X) * (cdiv Yt (configRep d N X) - dD Ut Yt (configRep d N X))) ^ 2)
      =ᵐ[volume] fun X => Z⁻¹ * A3 (configRep d N X) := by
    filter_upwards [aeNC] with X hX
    have hX' : ConfigurationLift d N (configRep d N X) ∉ CollisionSet d N := by
      rwa [lift_configRep]
    rw [hσW]; simp only [hA3]
    set y := configRep d N X
    linear_combination (-(Z⁻¹ * ht y * (σ y * (dD ht Yt y + ht y * (cdiv Yt y - dD Ut Yt y)) +
      (σ y * dD ht Yt y + ht y * (σ y * cdiv Yt y + 2 * dD σ Yt y))))) * hB _ hX'
  have hgen : ∫ y, A1 y ∂repMeasure d N = ∫ y, A2 y ∂repMeasure d N -
      ∫ y, A3 y ∂repMeasure d N := torus_weighted_second_order hσ hσi hh hhi hY hYi
  have key : Integrable (fun X => h X ^ 2 * (inner ℝ (CoordinateGradient divY X) (Y X) -
      inner ℝ (CoordinateGradient DYU X) (Y X))) P ∧
    Integrable (fun X => Dh X ^ 2) P ∧
    Integrable (fun X => (Dh X + h X * (divY X - DYU X)) ^ 2) P ∧
    ∫ X, h X ^ 2 * (inner ℝ (CoordinateGradient divY X) (Y X) -
      inner ℝ (CoordinateGradient DYU X) (Y X)) ∂P =
      ∫ X, Dh X ^ 2 ∂P - ∫ X, (Dh X + h X * (divY X - DYU X)) ^ 2 ∂P := by
    simp only [e1, e2, e3, e4, e5, eh]
    rw [hP, integrable_withDensity_ofReal hρm hρ0, integrable_withDensity_ofReal hρm hρ0,
      integrable_withDensity_ofReal hρm hρ0, integral_withDensity_ofReal hρm hρ0,
      integral_withDensity_ofReal hρm hρ0, integral_withDensity_ofReal hρm hρ0]
    simp only [hρrep]
    refine ⟨((integrable_comp_rep cA1).const_mul Z⁻¹).congr w1.symm,
      w2 ▸ (integrable_comp_rep cA2).const_mul Z⁻¹,
      ((integrable_comp_rep cA3).const_mul Z⁻¹).congr w3.symm, ?_⟩
    rw [integral_congr_ae w1, w2, integral_congr_ae w3, integral_const_mul, integral_const_mul,
      integral_const_mul, ← integral_repMeasure cA1, ← integral_repMeasure cA2,
      ← integral_repMeasure cA3, hgen]
    ring
  refine ⟨key.1, key.2.1, key.2.2.1, key.2.2.2, ?_⟩
  rw [key.2.2.2]
  have : 0 ≤ ∫ X, (Dh X + h X * (divY X - DYU X)) ^ 2 ∂P :=
    integral_nonneg fun X => sq_nonneg _
  linarith

end RieszPoincare.Providers.TorusIBP
