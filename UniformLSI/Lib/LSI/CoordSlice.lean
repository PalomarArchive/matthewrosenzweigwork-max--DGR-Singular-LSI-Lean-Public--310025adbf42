module

public import Mathlib
public import UniformLSI.Lib.LSI.Entropy

/-!
# Coordinate slices of product measures

For `μ = Measure.pi (fun _ : ι => ν)`: the operator `condExp ν c φ x = ∫ t, φ (update x c t) ∂ν`
(integrating out coordinate `c`), its measurability, bounds, invariance under `update x c`, and
the Fubini identity `∫ condExp ν c φ ∂μ = ∫ φ ∂μ`.  Namespace `UniformLSI.Lib.LSI`.
-/

@[expose] public section

open MeasureTheory Function

namespace UniformLSI.Lib.LSI

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integrate out the coordinate `c`. -/
noncomputable def condExp (ν : Measure X) (c : ι) (φ : (ι → X) → ℝ) : (ι → X) → ℝ :=
  fun x => ∫ t, φ (update x c t) ∂ν

theorem measurePreserving_update (ν : Measure X) [IsProbabilityMeasure ν] (c : ι) :
    MeasurePreserving (fun p : (ι → X) × X => update p.1 c p.2)
      ((Measure.pi fun _ : ι => ν).prod ν) (Measure.pi fun _ : ι => ν) := by
  refine ⟨measurable_update', ?_⟩
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (ι → X) × X => update p.1 c p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun i => if i = c then Set.univ else s i)) ×ˢ s c := by
    ext ⟨x, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h c⟩
      by_cases hi : i = c
      · simp [hi]
      · simpa [hi, update_of_ne hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = c
      · subst hi; simpa using h2
      · simpa [hi, update_of_ne hi] using h1 i
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hq : ∀ i, ν (if i = c then Set.univ else s i) = if i = c then 1 else ν (s i) := by
    intro i; split_ifs <;> simp
  simp only [hq]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ν (s i)) (Finset.mem_univ c),
    ← Finset.mul_prod_erase Finset.univ (fun i => if i = c then (1 : ENNReal) else ν (s i))
      (Finset.mem_univ c)]
  simp only [ite_true]
  rw [one_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]

variable (ν : Measure X) [IsProbabilityMeasure ν] (c : ι)

omit [Fintype ι] in
theorem measurable_condExp {φ : (ι → X) → ℝ} (hφ : Measurable φ) :
    Measurable (condExp ν c φ) :=
  (hφ.comp measurable_update').stronglyMeasurable.integral_prod_right'.measurable

omit [Fintype ι] in
theorem condExp_bounds {φ : (ι → X) → ℝ} (hφ : Measurable φ) {a b : ℝ}
    (hab : ∀ x, a ≤ φ x ∧ φ x ≤ b) (x : ι → X) :
    a ≤ condExp ν c φ x ∧ condExp ν c φ x ≤ b := by
  have hm : Measurable fun t => φ (update x c t) := hφ.comp (measurable_update x)
  have hi : Integrable (fun t => φ (update x c t)) ν :=
    integrable_of_bdd_meas hm (C := |a| + |b|) fun t => by
      have := hab (update x c t)
      rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a,
        abs_nonneg b, this.1, this.2, le_abs_self a, neg_abs_le b]
  constructor
  · have := integral_mono (integrable_const a) hi fun t => (hab (update x c t)).1
    simpa [condExp] using this
  · have := integral_mono hi (integrable_const b) fun t => (hab (update x c t)).2
    simpa [condExp] using this

omit [Fintype ι] [IsProbabilityMeasure ν] in
theorem condExp_update (φ : (ι → X) → ℝ) (x : ι → X) (s : X) :
    condExp ν c φ (update x c s) = condExp ν c φ x := by
  simp [condExp]

theorem integral_condExp {φ : (ι → X) → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    ∫ x, condExp ν c φ x ∂(Measure.pi fun _ : ι => ν) = ∫ x, φ x ∂(Measure.pi fun _ : ι => ν) := by
  have hmp := measurePreserving_update ν c (ι := ι)
  have h1 := integral_map (μ := (Measure.pi fun _ : ι => ν).prod ν)
    (φ := fun p : (ι → X) × X => update p.1 c p.2) measurable_update'.aemeasurable
    (f := φ) (by rw [hmp.map_eq]; exact hφ.aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  rw [h1, integral_prod]
  · rfl
  · exact integrable_of_bdd_meas (hφ.comp measurable_update') (C := B) fun p => hB _

end UniformLSI.Lib.LSI
