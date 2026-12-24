module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

@[expose] public section

/-!
# Lines in one coordinate of the torus (used by `th:planar#directional-smoothing`)

`(y, θ) ↦ Function.update y j θ` pushes `vol_{𝕋^d} ⊗ vol_𝕋` to `vol_{𝕋^d}` (`measurePreserving_update`).
Consequences: a.e. statements on `𝕋^d` restrict to a.e. line, and conversely for measurable
sets; a.e. statements on `𝕋` transfer to `ℝ` along the covering map and back.
-/

set_option autoImplicit false

open MeasureTheory Set Filter

namespace RieszPoincare.Providers.PlanarMain

variable {d : ℕ}

theorem measurable_update_line (j : Fin d) :
    Measurable fun p : UnitAddTorus (Fin d) × UnitAddCircle => Function.update p.1 j p.2 :=
  measurable_pi_lambda _ fun i => by
    by_cases hij : i = j
    · subst hij; simpa using measurable_snd
    · simp only [Function.update_of_ne hij]
      exact measurable_fst.eval

/-- The line map `(y, θ) ↦ y[j ↦ θ]` is measure preserving. -/
theorem measurePreserving_update (j : Fin d) :
    MeasurePreserving (fun p : UnitAddTorus (Fin d) × UnitAddCircle => Function.update p.1 j p.2)
      ((volume : Measure (UnitAddTorus (Fin d))).prod (volume : Measure UnitAddCircle))
      (volume : Measure (UnitAddTorus (Fin d))) := by
  classical
  refine ⟨measurable_update_line j, ?_⟩
  symm
  rw [volume_pi]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_update_line j) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : UnitAddTorus (Fin d) × UnitAddCircle => Function.update p.1 j p.2) ⁻¹'
      (Set.pi univ s) = (Set.pi univ (Function.update s j univ)) ×ˢ s j := by
    ext ⟨y, θ⟩
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h j⟩
      by_cases hij : i = j
      · subst hij; simp
      · have := h i; rwa [Function.update_of_ne hij] at this ⊢
    · rintro ⟨h1, h2⟩ i
      by_cases hij : i = j
      · subst hij; simpa using h2
      · have := h1 i; rwa [Function.update_of_ne hij] at this ⊢
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hu : ∀ i, (volume : Measure UnitAddCircle) (Function.update s j univ i) =
      Function.update (fun i => (volume : Measure UnitAddCircle) (s i)) j 1 i := by
    intro i
    by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne hij]
  simp_rw [hu]
  rw [Finset.prod_update_of_mem (Finset.mem_univ j), one_mul,
    ← Finset.mul_prod_erase Finset.univ (fun i => (volume : Measure UnitAddCircle) (s i))
      (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase, mul_comm]

/-- An a.e. property on `𝕋^d` holds on a.e. line in direction `j`, for a.e. point. -/
theorem ae_line_of_ae (j : Fin d) {P : UnitAddTorus (Fin d) → Prop} (h : ∀ᵐ x, P x) :
    ∀ᵐ y : UnitAddTorus (Fin d), ∀ᵐ θ : UnitAddCircle, P (Function.update y j θ) := by
  have h2 := (measurePreserving_update j).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h2

/-- Conversely, a measurable property holding on a.e. line holds a.e. -/
theorem ae_of_ae_line (j : Fin d) {P : UnitAddTorus (Fin d) → Prop}
    (hP : MeasurableSet {x | P x})
    (h : ∀ᵐ y : UnitAddTorus (Fin d), ∀ᵐ θ : UnitAddCircle, P (Function.update y j θ)) :
    ∀ᵐ x, P x := by
  have hm := measurePreserving_update (d := d) j
  rw [← hm.map_eq, ae_map_iff hm.measurable.aemeasurable hP]
  exact (Measure.ae_prod_iff_ae_ae (hm.measurable hP)).2 h

/-- A.e. on the circle implies a.e. on `ℝ` along the covering map. -/
theorem ae_real_of_ae_circle {P : UnitAddCircle → Prop} (h : ∀ᵐ θ : UnitAddCircle, P θ) :
    ∀ᵐ v : ℝ, P (v : UnitAddCircle) := by
  have hk : ∀ k : ℤ, ∀ᵐ v : ℝ ∂(volume.restrict (Ioc (k : ℝ) (k + 1))), P (v : UnitAddCircle) := by
    intro k
    have hmk : MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ioc (k : ℝ) (k + 1)))
        (volume : Measure UnitAddCircle) := UnitAddCircle.measurePreserving_mk (k : ℝ)
    exact hmk.quasiMeasurePreserving.ae h
  have hcov : (⋃ k : ℤ, Ioc (k : ℝ) (k + 1)) = univ := by
    ext v; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    refine ⟨⌈v⌉ - 1, ?_, ?_⟩
    · push_cast; linarith [Int.ceil_lt_add_one v]
    · push_cast; linarith [Int.le_ceil v]
  rw [← Measure.restrict_univ (μ := volume), ← hcov, ae_restrict_iUnion_iff]
  exact hk

/-- A measurable property holding a.e. on `ℝ` (along the covering map) holds a.e. on `𝕋`. -/
theorem ae_circle_of_ae_real {P : UnitAddCircle → Prop} (hP : MeasurableSet {θ | P θ})
    (h : ∀ᵐ v : ℝ, P (v : UnitAddCircle)) : ∀ᵐ θ : UnitAddCircle, P θ := by
  have hm : MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ioc (0 : ℝ) (0 + 1)))
      (volume : Measure UnitAddCircle) := UnitAddCircle.measurePreserving_mk 0
  rw [← hm.map_eq, ae_map_iff hm.measurable.aemeasurable hP]
  exact ae_restrict_of_ae h

end RieszPoincare.Providers.PlanarMain
