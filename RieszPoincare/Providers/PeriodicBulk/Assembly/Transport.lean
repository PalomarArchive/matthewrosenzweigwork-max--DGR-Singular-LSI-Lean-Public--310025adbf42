module

public import RieszPoincare.Providers.PeriodicBulk.Assembly.KernelBridge
public import RieszPoincare.Providers.Misc.BallPoincare.Euclidean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Tablet.CoordinateGradient
public import Tablet.SmoothCore

@[expose] public section

/-!
# Transport bridge: torus integrals over lifted boxes (App. A, L4743–L4766, L4835–L4855)

The consumer `lem:periodic-bulk-cube` (`BulkCube.periodic_bulk_cube_rect`) is stated for Lebesgue
integrals over `boxConfig b L = Q^n ⊆ (ℝ^d)^n` and the Euclidean gradient of a `C¹` function.
This file transports torus objects to that form.

* `measurePreserving_curry_pi`: currying `(ι × κ → X) ≃ (ι → κ → X)` preserves product measures.
* `configurationLift_measurePreserving`: `ConfigurationLift` maps Lebesgue measure on a half-open
  unit box `∏_p (t_p, t_p + 1]` onto Haar measure of `(𝕋^d)^N`.
* `setIntegral_lift_box`, `volume_liftImage`: for a product box `pBox b L` (`boxConfig b L` is
  the case of a common box, `boxConfig_eq_pBox`) with all sides `< 1`, the lift is injective on it, and `∫_{Q^n} F ∘ lift = ∫_{lift(Q^n)} F` (and the volumes agree).
* `coordinateGradient_lift_sq`: `‖CoordinateGradient f (lift X)‖² = ‖∇(f ∘ lift)(X)‖²` for every
  `f` (periodicity of `f ∘ lift`).
* `smoothCore_lift`: for `f ∈ SmoothCore d N`, `f ∘ lift` is `C¹` on the whole space (so on every
  box), and `f`, `‖CoordinateGradient f‖²` are measurable and bounded on the torus.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ContDiff

namespace RieszPoincare.Providers.PeriodicBulk.Assembly

open RieszPoincare.Providers.BulkCube

/-! ### Currying product measures -/

section Curry

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ]

theorem measurePreserving_curry_pi :
    MeasurePreserving (MeasurableEquiv.curry ι κ X) (Measure.pi fun _ : ι × κ => μ)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  refine ⟨(MeasurableEquiv.curry ι κ X).measurable, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom
    (C := fun _ : ι => pi univ '' pi univ fun _ : κ => {s : Set X | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => μ.toFiniteSpanningSetsIn) ?_
  intro s hs
  choose t ht hst using hs
  have hs' : s = fun i => univ.pi (t i) := funext fun i => (hst i).symm
  subst hs'
  have htm : ∀ i j, MeasurableSet (t i j) := fun i j => ht i j (mem_univ j)
  have hmeas : MeasurableSet (univ.pi fun i => univ.pi (t i)) :=
    MeasurableSet.univ_pi fun i => MeasurableSet.univ_pi fun j => htm i j
  rw [Measure.map_apply (MeasurableEquiv.curry ι κ X).measurable hmeas]
  have hpre : (MeasurableEquiv.curry ι κ X) ⁻¹' (univ.pi fun i => univ.pi (t i)) =
      univ.pi fun p : ι × κ => t p.1 p.2 := by
    ext x
    simp [MeasurableEquiv.coe_curry, Function.curry, Prod.forall]
  rw [hpre, Measure.pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.pi_pi]

end Curry

/-! ### The configuration lift on half-open unit boxes -/

variable {d N : ℕ}

/-- The half-open unit box `∏_p (t_p, t_p + 1]` in `ℝ^{N×d}`. -/
def iocBox (t : Fin N × Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin N × Fin d)) :=
  {X | ∀ p, X p ∈ Ioc (t p) (t p + 1)}

lemma measurableSet_iocBox (t : Fin N × Fin d → ℝ) : MeasurableSet (iocBox t) := by
  have : iocBox t = (WithLp.ofLp : EuclideanSpace ℝ (Fin N × Fin d) → _) ⁻¹'
      univ.pi fun p => Ioc (t p) (t p + 1) := by
    ext X; simp [iocBox]
  rw [this]
  exact (PiLp.continuous_ofLp 2 _).measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

theorem configurationLift_measurePreserving (t : Fin N × Fin d → ℝ) :
    MeasurePreserving (ConfigurationLift d N) (volume.restrict (iocBox t)) volume := by
  have h1 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin N × Fin d) → _)
      (volume.restrict (iocBox t)) (volume.restrict (univ.pi fun p => Ioc (t p) (t p + 1))) := by
    have := (PiLp.volume_preserving_ofLp (Fin N × Fin d)).restrict_preimage
      (s := univ.pi fun p => Ioc (t p) (t p + 1)) (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
    have hset : iocBox t = (WithLp.ofLp : EuclideanSpace ℝ (Fin N × Fin d) → _) ⁻¹'
        univ.pi fun p => Ioc (t p) (t p + 1) := by
      ext X; simp [iocBox]
    rw [hset]; exact this
  have h2 : MeasurePreserving
      (fun (x : Fin N × Fin d → ℝ) (p : Fin N × Fin d) => ((x p : ℝ) : AddCircle (1 : ℝ)))
      (volume.restrict (univ.pi fun p => Ioc (t p) (t p + 1)))
      (Measure.pi fun _ : Fin N × Fin d => (volume : Measure (AddCircle (1 : ℝ)))) := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact measurePreserving_pi _ _ fun p => AddCircle.measurePreserving_mk (1 : ℝ) (t p)
  have h3 := measurePreserving_curry_pi (ι := Fin N) (κ := Fin d)
    (volume : Measure (AddCircle (1 : ℝ)))
  exact h3.comp (h2.comp h1)

lemma injOn_configurationLift (t : Fin N × Fin d → ℝ) :
    InjOn (ConfigurationLift d N) (iocBox t) := by
  intro X hX Y hY hXY
  refine WithLp.ofLp_injective 2 (funext fun p => ?_)
  have h := congrFun (congrFun hXY p.1) p.2
  simp only [ConfigurationLift] at h
  have hx := AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (hX p)
  have hy := AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (hY p)
  rw [h] at hx
  rw [hx] at hy
  exact congrArg Subtype.val hy

lemma continuous_configurationLift : Continuous (ConfigurationLift d N) :=
  continuous_pi fun i => continuous_pi fun j =>
    (AddCircle.continuous_mk' (p := (1 : ℝ))).comp
      ((continuous_apply (A := fun _ : Fin N × Fin d => ℝ) (i, j)).comp (PiLp.continuous_ofLp 2 _))

/-- The product box `∏_{(i,a)} [b_{ia}, b_{ia} + L_{ia}] ⊆ ℝ^{N×d}`; `boxConfig b L` is the case
`b_{ia} = b_a`, `L_{ia} = L_a` (`boxConfig_eq_pBox`). -/
def pBox (b L : Fin N × Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin N × Fin d)) :=
  {X | ∀ p, X p ∈ Icc (b p) (b p + L p)}

lemma boxConfig_eq_pBox (b L : Fin d → ℝ) :
    (boxConfig b L : Set (EuclideanSpace ℝ (Fin N × Fin d))) =
      pBox (fun p => b p.2) (fun p => L p.2) := rfl

lemma pBox_eq_image (b L : Fin N × Fin d → ℝ) :
    pBox b L = WithLp.toLp 2 '' univ.pi fun p : Fin N × Fin d => Icc (b p) (b p + L p) := by
  ext X
  constructor
  · intro h; exact ⟨WithLp.ofLp X, fun p _ => h p, rfl⟩
  · rintro ⟨x, hx, rfl⟩ p; exact hx p (mem_univ _)

lemma isCompact_pBox (b L : Fin N × Fin d → ℝ) : IsCompact (pBox b L) := by
  rw [pBox_eq_image]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

lemma measurableSet_pBox (b L : Fin N × Fin d → ℝ) : MeasurableSet (pBox b L) :=
  (isCompact_pBox b L).isClosed.measurableSet

/-- The torus image `lift(B)` of a product box. -/
def liftImage (b L : Fin N × Fin d → ℝ) : Set (Configuration d N) :=
  ConfigurationLift d N '' pBox b L

lemma measurableSet_liftImage (b L : Fin N × Fin d → ℝ) : MeasurableSet (liftImage b L) :=
  ((isCompact_pBox b L).image continuous_configurationLift).isClosed.measurableSet

/-- Shift making `B ⊆ ∏ (t_p, t_p + 1]`. -/
def boxShift (b L : Fin N × Fin d → ℝ) : Fin N × Fin d → ℝ := fun p => b p + L p - 1

lemma pBox_subset_iocBox {b L : Fin N × Fin d → ℝ} (hL : ∀ p, L p < 1) :
    pBox b L ⊆ iocBox (boxShift b L) := by
  intro X hX p
  have := hL p
  simp only [boxShift]
  constructor <;> linarith [(hX p).1, (hX p).2]

lemma pBox_eq_inter {b L : Fin N × Fin d → ℝ} (hL : ∀ p, L p < 1) :
    pBox b L = ConfigurationLift d N ⁻¹' liftImage b L ∩ iocBox (boxShift b L) := by
  ext X
  constructor
  · intro hX; exact ⟨⟨X, hX, rfl⟩, pBox_subset_iocBox hL hX⟩
  · rintro ⟨⟨Y, hY, hYX⟩, hX⟩
    rwa [← injOn_configurationLift (boxShift b L) (pBox_subset_iocBox hL hY) hX hYX]

/-- **Transport of integrals** (L4752–L4754): for a product box with all sides `< 1`,
`∫_B F(lift X) dX = ∫_{lift(B)} F dHaar`. -/
theorem setIntegral_lift_box {b L : Fin N × Fin d → ℝ} (hL : ∀ p, L p < 1)
    (F : Configuration d N → ℝ) (hF : AEStronglyMeasurable F volume) :
    ∫ X in pBox b L, F (ConfigurationLift d N X) = ∫ Z in liftImage b L, F Z := by
  have hmp := configurationLift_measurePreserving (boxShift b L)
  have hS := measurableSet_liftImage b L
  have hpre : MeasurableSet (ConfigurationLift d N ⁻¹' liftImage b L) := hS.preimage hmp.measurable
  rw [pBox_eq_inter hL, ← Measure.restrict_restrict hpre, ← integral_indicator hpre,
    ← integral_indicator hS]
  have hcomp : (ConfigurationLift d N ⁻¹' liftImage b L).indicator
      (fun X => F (ConfigurationLift d N X)) =
      fun X => (liftImage b L).indicator F (ConfigurationLift d N X) := by
    funext X
    rfl
  rw [hcomp, ← integral_map hmp.measurable.aemeasurable, hmp.map_eq]
  rw [hmp.map_eq]
  exact hF.indicator hS

theorem volume_liftImage {b L : Fin N × Fin d → ℝ} (hL : ∀ p, L p < 1) :
    (volume : Measure (Configuration d N)) (liftImage b L) = volume (pBox b L) := by
  have hmp := configurationLift_measurePreserving (boxShift b L)
  have hS := measurableSet_liftImage b L
  rw [← hmp.measure_preimage hS.nullMeasurableSet, Measure.restrict_apply (hS.preimage hmp.measurable),
    ← pBox_eq_inter hL]

lemma volume_pBox (b L : Fin N × Fin d → ℝ) :
    volume (pBox b L) = ∏ p : Fin N × Fin d, ENNReal.ofReal (L p) := by
  have : pBox b L = (WithLp.ofLp : EuclideanSpace ℝ (Fin N × Fin d) → _) ⁻¹'
        univ.pi fun p => Icc (b p) (b p + L p) := by
    ext X; exact ⟨fun h p _ => h p, fun h p => h p (mem_univ _)⟩
  rw [this, (PiLp.volume_preserving_ofLp (Fin N × Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp

/-! ### Gradients of lifted functions -/

lemma configurationLift_add_int (X v : EuclideanSpace ℝ (Fin N × Fin d))
    (hv : ∀ p, ∃ n : ℤ, v p = n) :
    ConfigurationLift d N (X + v) = ConfigurationLift d N X := by
  funext i j
  obtain ⟨n, hn⟩ := hv (i, j)
  simp only [ConfigurationLift, PiLp.add_apply, AddCircle.coe_add, hn]
  have : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨n, by simp⟩
  rw [this, add_zero]

/-- The representative `(equivIco 1 0 Z_p)_p ∈ [0,1)^{N×d}` used by `CoordinateGradient`. -/
noncomputable def liftSection (Z : Configuration d N) : EuclideanSpace ℝ (Fin N × Fin d) :=
  WithLp.toLp 2 (fun ij => (AddCircle.equivIco (1 : ℝ) 0 (Z ij.1 ij.2) : ℝ))

lemma configurationLift_liftSection (Z : Configuration d N) :
    ConfigurationLift d N (liftSection Z) = Z := by
  funext i j
  simp [ConfigurationLift, liftSection]

lemma liftSection_mem (Z : Configuration d N) (p : Fin N × Fin d) :
    liftSection Z p ∈ Icc (0 : ℝ) 1 := by
  have := (AddCircle.equivIco (1 : ℝ) 0 (Z p.1 p.2)).2
  simp only [liftSection, zero_add] at this ⊢
  exact ⟨this.1, this.2.le⟩

lemma measurable_liftSection : Measurable (liftSection (d := d) (N := N)) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun ij => ?_)
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp
    ((measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)))

lemma liftSection_sub_int (X : EuclideanSpace ℝ (Fin N × Fin d)) (p : Fin N × Fin d) :
    ∃ n : ℤ, (liftSection (ConfigurationLift d N X) - X) p = n := by
  refine ⟨-⌊X p⌋, ?_⟩
  simp only [liftSection, ConfigurationLift, PiLp.sub_apply]
  have h := AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) (X p)
  simp only [div_one, mul_one] at h
  rw [h, Int.fract]
  push_cast
  ring

lemma fderiv_lift_periodic (f : Configuration d N → ℝ) (X : EuclideanSpace ℝ (Fin N × Fin d)) :
    fderiv ℝ (fun z => f (ConfigurationLift d N z)) (liftSection (ConfigurationLift d N X)) =
      fderiv ℝ (fun z => f (ConfigurationLift d N z)) X := by
  set v := liftSection (ConfigurationLift d N X) - X
  have hv : ∀ p, ∃ n : ℤ, v p = n := liftSection_sub_int X
  have hper : (fun z => f (ConfigurationLift d N (z + v))) = fun z => f (ConfigurationLift d N z) := by
    funext z; rw [configurationLift_add_int z v hv]
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => f (ConfigurationLift d N z)) (x := X) v
  rw [hper] at h
  rw [h, add_sub_cancel]

/-- **Gradient transport**: `‖CoordinateGradient f (lift X)‖² = ‖∇(f ∘ lift)(X)‖²`. -/
theorem coordinateGradient_lift_sq (f : Configuration d N → ℝ)
    (X : EuclideanSpace ℝ (Fin N × Fin d)) :
    ‖CoordinateGradient f (ConfigurationLift d N X)‖ ^ 2 =
      ‖gradient (fun z => f (ConfigurationLift d N z)) X‖ ^ 2 := by
  rw [RieszPoincare.Providers.CubePoincare.norm_gradient_sq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := fderiv_lift_periodic f X
  simp only [CoordinateGradient]
  change (fderiv ℝ (fun z => f (ConfigurationLift d N z)) (liftSection (ConfigurationLift d N X))
    (EuclideanSpace.single p 1)) ^ 2 = _
  rw [h]

/-- `CoordinateGradient f Z` evaluated through the section. -/
lemma coordinateGradient_sq_eq (f : Configuration d N → ℝ) (Z : Configuration d N) :
    ‖CoordinateGradient f Z‖ ^ 2 =
      ‖gradient (fun z => f (ConfigurationLift d N z)) (liftSection Z)‖ ^ 2 := by
  conv_lhs => rw [← configurationLift_liftSection Z]
  exact coordinateGradient_lift_sq f _

/-- **Smooth-core lifts** (L4875): for `f ∈ SmoothCore d N`, `f ∘ lift` is `C¹` on the whole
space, and `f` and `‖CoordinateGradient f‖²` are measurable and bounded on the torus. -/
theorem smoothCore_lift {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) :
    ContDiff ℝ 1 (fun z => f (ConfigurationLift d N z)) ∧ Measurable f ∧
      (∃ M, ∀ Z, |f Z| ≤ M) ∧ Measurable (fun Z => ‖CoordinateGradient f Z‖ ^ 2) ∧
      (∃ M, ∀ Z, ‖CoordinateGradient f Z‖ ^ 2 ≤ M) := by
  have hf' : ContDiff ℝ ∞ (fun z => f (ConfigurationLift d N z)) := hf
  have hF : ContDiff ℝ 1 (fun z => f (ConfigurationLift d N z)) :=
    hf'.of_le (by exact_mod_cast RieszPoincare.Providers.TorusCrs.nat_le_inf 1)
  set F := fun z => f (ConfigurationLift d N z)
  have hfeq : f = F ∘ liftSection := by
    funext Z; simp only [F, Function.comp, configurationLift_liftSection]
  have hgc : Continuous fun z => ‖gradient F z‖ ^ 2 := by
    have : Continuous (gradient F) := by
      have hd := hF.continuous_fderiv (by norm_num)
      exact (LinearIsometryEquiv.continuous _).comp hd
    exact (continuous_norm.comp this).pow 2
  have hgeq : (fun Z => ‖CoordinateGradient f Z‖ ^ 2) = (fun z => ‖gradient F z‖ ^ 2) ∘ liftSection := by
    funext Z; exact coordinateGradient_sq_eq f Z
  have hK : IsCompact (pBox (N := N) (d := d) (fun _ => (0 : ℝ)) fun _ => 1) :=
    isCompact_pBox _ _
  have hmem : ∀ Z : Configuration d N, liftSection Z ∈ pBox (fun _ => (0 : ℝ)) fun _ => 1 :=
    fun Z p => by simpa using liftSection_mem Z p
  refine ⟨hF, ?_, ?_, ?_, ?_⟩
  · rw [hfeq]; exact hF.continuous.measurable.comp measurable_liftSection
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
    refine ⟨M, fun Z => ?_⟩
    rw [hfeq]
    simpa [Real.norm_eq_abs] using hM _ (hmem Z)
  · rw [hgeq]; exact hgc.measurable.comp measurable_liftSection
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hgc.continuousOn
    refine ⟨M, fun Z => ?_⟩
    rw [coordinateGradient_sq_eq f Z]
    have := hM _ (hmem Z)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at this
    exact this

end RieszPoincare.Providers.PeriodicBulk.Assembly
