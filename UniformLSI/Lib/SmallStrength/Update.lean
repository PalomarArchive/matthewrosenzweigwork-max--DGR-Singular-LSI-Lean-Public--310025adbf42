module

public import Mathlib

/-!
# Replacing one coordinate of a product measure

`(Z, u) ↦ update Z i u` pushes `μ^{⊗ι} ⊗ μ` to `μ^{⊗ι}` (for a probability `μ`).  Consequently
`∫ f dμ^ι = ∫_Z ∫_u f (update Z i u)`.
-/

@[expose] public section

open MeasureTheory

namespace UniformLSI.Lib.SmallStrength

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [MeasurableSpace α]

theorem measurePreserving_update (μ : Measure α) [IsProbabilityMeasure μ] (i : ι) :
    MeasurePreserving (fun p : (ι → α) × α => Function.update p.1 i p.2)
      ((Measure.pi fun _ : ι => μ).prod μ) (Measure.pi fun _ : ι => μ) := by
  have hmeas : Measurable (fun p : (ι → α) × α => Function.update p.1 i p.2) := by
    refine measurable_pi_iff.mpr fun a => ?_
    by_cases h : a = i
    · subst h; simpa using measurable_snd
    · have : Measurable (fun p : (ι → α) × α => p.1 a) := (measurable_pi_apply a).comp measurable_fst
      simpa [Function.update_of_ne h] using this
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (ι → α) × α => Function.update p.1 i p.2) ⁻¹' (Set.pi Set.univ s) =
      Set.pi Set.univ (Function.update s i Set.univ) ×ˢ s i := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun a => ?_, by simpa using h i⟩
      by_cases ha : a = i
      · subst ha; simp
      · have := h a
        simpa [Function.update_of_ne ha] using this
    · rintro ⟨h2, h1⟩ a
      by_cases ha : a = i
      · subst ha; simpa using h1
      · have := h2 a
        simpa [Function.update_of_ne ha] using this
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have : ∏ a ∈ Finset.univ.erase i, μ (Function.update s i Set.univ a) =
      ∏ a ∈ Finset.univ.erase i, μ (s a) :=
    Finset.prod_congr rfl fun a ha => by simp [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
  rw [this]
  simp

theorem integral_eq_integral_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) [IsProbabilityMeasure μ] (i : ι) (f : (ι → α) → E)
    (hf : Integrable f (Measure.pi fun _ : ι => μ)) :
    ∫ Z, f Z ∂(Measure.pi fun _ : ι => μ) =
      ∫ Z, ∫ u, f (Function.update Z i u) ∂μ ∂(Measure.pi fun _ : ι => μ) := by
  have hmp := measurePreserving_update μ i
  have hint : Integrable (fun p : (ι → α) × α => f (Function.update p.1 i p.2))
      ((Measure.pi fun _ : ι => μ).prod μ) := hmp.integrable_comp_of_integrable hf
  calc ∫ Z, f Z ∂(Measure.pi fun _ : ι => μ)
      = ∫ Z, f Z ∂(Measure.map (fun p : (ι → α) × α => Function.update p.1 i p.2)
          ((Measure.pi fun _ : ι => μ).prod μ)) := by rw [hmp.map_eq]
    _ = ∫ p, f (Function.update p.1 i p.2) ∂((Measure.pi fun _ : ι => μ).prod μ) :=
        integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
    _ = _ := integral_prod _ hint

end UniformLSI.Lib.SmallStrength
