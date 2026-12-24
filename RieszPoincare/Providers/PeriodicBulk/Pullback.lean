module

/-
Pullback `f ↦ f ∘ g` as a contraction `L²(P) → L²(W)` when `map g W ≤ P`.
Infrastructure for the operator form of the replacement process (App. A, L4403–L4419).
-/
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {P : Measure α} {W : Measure β}
  {g : β → α}

lemma qmp_of_map_le (hg : Measurable g) (hle : W.map g ≤ P) :
    QuasiMeasurePreserving g W P :=
  ⟨hg, Measure.absolutelyContinuous_of_le hle⟩

lemma memLp_comp_of_map_le (hg : Measurable g) (hle : W.map g ≤ P) (f : Lp ℝ 2 P) :
    MemLp ((f : α → ℝ) ∘ g) 2 W := by
  have hf := Lp.aestronglyMeasurable f
  -- In Mathlib 4.35 MemLp is the finite eLpNorm predicate.
  change eLpNorm ((f : α → ℝ) ∘ g) 2 W < ∞
  rw [← eLpNorm_map_measure (hf.mono_measure hle) hg.aemeasurable]
  exact (eLpNorm_mono_measure _ hle).trans_lt (Lp.eLpNorm_lt_top f)

lemma eLpNorm_comp_le_of_map_le (hg : Measurable g) (hle : W.map g ≤ P) (f : Lp ℝ 2 P) :
    eLpNorm ((f : α → ℝ) ∘ g) 2 W ≤ eLpNorm f 2 P := by
  have hf := Lp.aestronglyMeasurable f
  rw [← eLpNorm_map_measure (hf.mono_measure hle) hg.aemeasurable]
  exact eLpNorm_mono_measure _ hle

/-- `f ↦ f ∘ g` as a linear map `L²(P) → L²(W)`. -/
noncomputable def pullbackₗ (hg : Measurable g) (hle : W.map g ≤ P) :
    Lp ℝ 2 P →ₗ[ℝ] Lp ℝ 2 W where
  toFun f := (memLp_comp_of_map_le hg hle f).toLp _
  map_add' f h := by
    have q := qmp_of_map_le hg hle
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_comp_of_map_le hg hle (f + h)),
      Lp.coeFn_add ((memLp_comp_of_map_le hg hle f).toLp _)
        ((memLp_comp_of_map_le hg hle h).toLp _),
      MemLp.coeFn_toLp (memLp_comp_of_map_le hg hle f),
      MemLp.coeFn_toLp (memLp_comp_of_map_le hg hle h),
      QuasiMeasurePreserving.ae_eq_comp q (Lp.coeFn_add f h)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    simpa using h5
  map_smul' c f := by
    have q := qmp_of_map_le hg hle
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_comp_of_map_le hg hle (c • f)),
      Lp.coeFn_smul c ((memLp_comp_of_map_le hg hle f).toLp _),
      MemLp.coeFn_toLp (memLp_comp_of_map_le hg hle f),
      QuasiMeasurePreserving.ae_eq_comp q (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
    simpa using h4

/-- `f ↦ f ∘ g` as a contraction `L²(P) →L L²(W)`. -/
noncomputable def pullback (hg : Measurable g) (hle : W.map g ≤ P) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 W :=
  (pullbackₗ hg hle).mkContinuous 1 fun f => by
    rw [one_mul]
    change ‖(memLp_comp_of_map_le hg hle f).toLp _‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_comp_le_of_map_le hg hle f)

lemma coeFn_pullback (hg : Measurable g) (hle : W.map g ≤ P) (f : Lp ℝ 2 P) :
    (pullback hg hle f : β → ℝ) =ᵐ[W] (f : α → ℝ) ∘ g :=
  MemLp.coeFn_toLp (memLp_comp_of_map_le hg hle f)

end RieszPoincare.Providers.PeriodicBulk
