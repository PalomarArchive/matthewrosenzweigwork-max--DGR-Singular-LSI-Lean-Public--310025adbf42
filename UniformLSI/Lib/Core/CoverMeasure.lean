module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.CoverProj
public import UniformLSI.Frozen.CoverRep
public import UniformLSI.Lib.Calculus.CoverProj

/-!
# The covering map is measure preserving from the unit cube

`coverProj : (ℝ^d)^N → (𝕋^d)^N` maps Lebesgue measure on the cube `(0,1]^{Nd}` to
`configHaar d N = m^{⊗N}`; consequences for integrals and null sets, and the change of variables
`∫ F(X) g(rep X) dm^{⊗N} = ∫ F(π y) g(y) dy` for `g` supported in the open cube.
-/

@[expose] public section

open MeasureTheory

namespace UniformLSI.Lib.Core

open UniformLSI

variable {d N : ℕ}

/-- The half-open unit cube `(0,1]^{Nd}` in cover coordinates. -/
def cubeIoc (d N : ℕ) : Set (Cover d N) := {y | ∀ c, y c ∈ Set.Ioc (0 : ℝ) 1}

/-- The open unit cube `(0,1)^{Nd}` in cover coordinates. -/
def cubeIoo (d N : ℕ) : Set (Cover d N) := {y | ∀ c, y c ∈ Set.Ioo (0 : ℝ) 1}

theorem cubeIoc_eq : cubeIoc d N =
    (WithLp.ofLp : Cover d N → (Fin N × Fin d → ℝ)) ⁻¹' Set.univ.pi fun _ => Set.Ioc 0 1 := by
  ext y; simp [cubeIoc]

theorem measurableSet_cubeIoc : MeasurableSet (cubeIoc d N) := by
  rw [cubeIoc_eq]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).preimage
    (PiLp.volume_preserving_ofLp (Fin N × Fin d)).measurable

theorem isOpen_cubeIoo : IsOpen (cubeIoo d N) := by
  have : cubeIoo d N = ⋂ c : Fin N × Fin d, (fun y : Cover d N => y c) ⁻¹' Set.Ioo 0 1 := by
    ext y; simp [cubeIoo]
  rw [this]
  exact isOpen_iInter_of_finite fun c => isOpen_Ioo.preimage (by fun_prop)

theorem cubeIoo_subset_cubeIoc : cubeIoo d N ⊆ cubeIoc d N :=
  fun _ hy c => ⟨(hy c).1, (hy c).2.le⟩

theorem volume_unitAddCircle : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]; simp

theorem measurePreserving_curry :
    MeasurePreserving (MeasurableEquiv.curry (Fin N) (Fin d) UnitAddCircle)
      (Measure.pi fun _ : Fin N × Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (configHaar d N) := by
  refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
  have h := Measure.infinitePi_map_curry
    (fun (_ : Fin N) (_ : Fin d) => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  simp only [Measure.infinitePi_eq_pi] at h
  rw [h]
  rfl

theorem measurePreserving_mk_pi :
    MeasurePreserving (fun x : Fin N × Fin d → ℝ => fun c => ((x c : ℝ) : UnitAddCircle))
      ((volume : Measure (Fin N × Fin d → ℝ)).restrict (Set.univ.pi fun _ => Set.Ioc (0 : ℝ) 1))
      (Measure.pi fun _ : Fin N × Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  have h := measurePreserving_pi (fun _ : Fin N × Fin d => (volume : Measure ℝ).restrict
      (Set.Ioc 0 (0 + 1))) (fun _ => (volume : Measure UnitAddCircle))
    (fun _ => UnitAddCircle.measurePreserving_mk 0)
  rw [volume_pi, Measure.restrict_pi_pi]
  simp only [zero_add, volume_unitAddCircle] at h
  exact h

/-- **The covering map is measure preserving** from `(0,1]^{Nd}` to `m^{⊗N}`. -/
theorem measurePreserving_coverProj :
    MeasurePreserving (coverProj : Cover d N → Config d N)
      ((volume : Measure (Cover d N)).restrict (cubeIoc d N)) (configHaar d N) := by
  have h1 := (PiLp.volume_preserving_ofLp (Fin N × Fin d)).restrict_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
  rw [← cubeIoc_eq] at h1
  exact (measurePreserving_curry.comp measurePreserving_mk_pi).comp h1

theorem integral_configHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Config d N → E} (hF : AEStronglyMeasurable F (configHaar d N)) :
    ∫ X, F X ∂configHaar d N = ∫ y in cubeIoc d N, F (coverProj y) := by
  rw [← measurePreserving_coverProj.map_eq] at hF ⊢
  exact integral_map measurePreserving_coverProj.measurable.aemeasurable hF

theorem ae_configHaar_iff {p : Config d N → Prop} (hp : MeasurableSet {X | p X}) :
    (∀ᵐ X ∂configHaar d N, p X) ↔ ∀ᵐ y ∂(volume.restrict (cubeIoc d N)), p (coverProj y) := by
  rw [← measurePreserving_coverProj.map_eq]
  exact ae_map_iff measurePreserving_coverProj.measurable.aemeasurable hp

/-- On the open cube, `coverRep ∘ coverProj = id`. -/
theorem coverRep_coverProj_of_mem {y : Cover d N} (hy : y ∈ cubeIoo d N) :
    coverRep (coverProj y) = y := by
  ext c
  simp only [coverRep, coverProj]
  have h : y c ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨(hy c).1.le, by simpa using (hy c).2⟩
  exact AddCircle.equivIco_coe_of_mem h

/-- For `g` vanishing off the open cube, `g ∘ coverRep ∘ coverProj = g` on `(0,1]^{Nd}`. -/
theorem comp_coverRep_coverProj {E : Type*} [Zero E] {g : Cover d N → E}
    (hg : Function.support g ⊆ cubeIoo d N) {y : Cover d N} (hy : y ∈ cubeIoc d N) :
    g (coverRep (coverProj y)) = g y := by
  by_cases hy' : y ∈ cubeIoo d N
  · rw [coverRep_coverProj_of_mem hy']
  · have hgy : g y = 0 := Function.notMem_support.mp fun h => hy' (hg h)
    rw [hgy]
    by_contra hne
    have hmem := hg (Function.mem_support.mpr hne)
    apply hy'
    intro c
    refine ⟨(hy c).1, lt_of_le_of_ne (hy c).2 fun h1 => ?_⟩
    -- the coordinate `c` of `y` equals `1`, so the representative coordinate is `0`
    have h0 := (hmem c).1
    have : (coverRep (coverProj y)) c = 0 := by
      simp only [coverRep, coverProj]
      rw [h1]
      have h01 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
        rw [AddCircle.coe_zero (p := (1 : ℝ))]; exact AddCircle.coe_period (p := (1 : ℝ))
      rw [h01]
      exact AddCircle.equivIco_coe_of_mem (by simp)
    linarith

/-- **Change of variables** against a cover function supported in the open cube. -/
theorem integral_mul_comp_coverRep {F : Config d N → ℝ} {g : Cover d N → ℝ}
    (hFg : AEStronglyMeasurable (fun X => F X * g (coverRep X)) (configHaar d N))
    (hg : Function.support g ⊆ cubeIoo d N) :
    ∫ X, F X * g (coverRep X) ∂configHaar d N = ∫ y, F (coverProj y) * g y := by
  rw [integral_configHaar hFg]
  rw [setIntegral_congr_fun measurableSet_cubeIoc fun y hy => by
    rw [comp_coverRep_coverProj hg hy]]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  have : g y = 0 := Function.notMem_support.mp fun h => hy (cubeIoo_subset_cubeIoc (hg h))
  rw [this, mul_zero]

end UniformLSI.Lib.Core
