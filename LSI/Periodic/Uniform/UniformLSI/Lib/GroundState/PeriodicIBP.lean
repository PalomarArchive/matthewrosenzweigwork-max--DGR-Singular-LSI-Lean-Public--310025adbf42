module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.CoverProj
public import UniformLSI.Frozen.CoverRep
public import UniformLSI.Lib.Calculus.CoverProj
public import UniformLSI.Lib.Poincare.Plumbing
public import UniformLSI.Lib.Poincare.TorusFourier
public import UniformLSI.Lib.Poincare.Config

/-!
# Periodic integration by parts on `(𝕋^d)^N`

For a labeled function `H` with `H ∘ coverProj` of class `C¹`, the integral over `m^{⊗N}` of a
coordinate derivative of `H ∘ coverProj`, read at the representative, vanishes. This is the
zeroth Fourier coefficient of `Lib.Poincare.mFourierCoeff_deriv`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace UniformLSI.Lib.GroundState

open UniformLSI UniformLSI.Lib.Poincare

variable {d N : ℕ}

theorem integral_fderiv_comp_coverProj_eq_zero (H : Config d N → ℝ)
    (hH : ContDiff ℝ 1 (H ∘ coverProj)) (c : Fin N × Fin d) :
    ∫ X, fderiv ℝ (H ∘ coverProj) (coverRep X) (EuclideanSpace.single c 1) ∂configHaar d N =
      0 := by
  set g : Cover d N → ℝ := H ∘ coverProj with hg
  set e : Cover d N := EuclideanSpace.single c 1 with he
  have hgd : Differentiable ℝ g := hH.differentiable one_ne_zero
  have hgc : Continuous fun z => fderiv ℝ g z e :=
    (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let u : (Fin N × Fin d → UnitAddCircle) → ℝ := fun x => g (coverRep ((configEquiv d N).symm x))
  let v : (Fin N × Fin d → UnitAddCircle) → ℝ := fun x =>
    fderiv ℝ g (coverRep ((configEquiv d N).symm x)) e
  have hrm : Measurable fun x => coverRep ((configEquiv d N).symm x) :=
    Calculus.measurable_coverRep.comp (configEquiv d N).symm.measurable
  have hum : Measurable u := hH.continuous.measurable.comp hrm
  have hvm : Measurable v := hgc.measurable.comp hrm
  have hub : ∃ B, ∀ x, |u x| ≤ B := by
    obtain ⟨C, hC⟩ := exists_bound_comp_coverRep g hH.continuous
    exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC ((configEquiv d N).symm x)⟩
  have hvb : ∃ B, ∀ x, |v x| ≤ B := by
    obtain ⟨C, hC⟩ := exists_bound_comp_coverRep _ hgc
    exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC ((configEquiv d N).symm x)⟩
  have hgper : ∀ z, g (coverRep (coverProj z)) = g z := fun z => by
    simp [hg, Calculus.coverProj_coverRep]
  have hper : ∀ z, fderiv ℝ g (coverRep (coverProj z)) e = fderiv ℝ g z e := fun z => by
    rw [he, ← Poincare.gradient_apply, ← Poincare.gradient_apply,
      Calculus.gradient_comp_coverProj_eq H (y := z) (y' := coverRep (coverProj z))
        (by rw [Calculus.coverProj_coverRep])]
  have hd : ∀ x t, HasDerivAt (fun τ : ℝ => u (x + shift c τ)) (v (x + shift c t)) t := by
    intro x t
    obtain ⟨y, hy⟩ : ∃ y : Cover d N, x = configEquiv d N (coverProj y) :=
      ⟨coverRep ((configEquiv d N).symm x), by
        rw [Calculus.coverProj_coverRep, MeasurableEquiv.apply_symm_apply]⟩
    have hu : ∀ τ : ℝ, u (x + shift c τ) = g (y + τ • e) := by
      intro τ
      rw [hy, ← configEquiv_coverProj_add_single]
      simp only [u, MeasurableEquiv.symm_apply_apply]
      exact hgper _
    have hv : v (x + shift c t) = fderiv ℝ g (y + t • e) e := by
      rw [hy, ← configEquiv_coverProj_add_single]
      simp only [v, MeasurableEquiv.symm_apply_apply]
      exact hper _
    rw [hv]
    simp_rw [hu]
    have h1 : HasDerivAt (fun τ : ℝ => y + τ • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add y
    exact (hgd _).hasFDerivAt.comp_hasDerivAt t h1
  have key := mFourierCoeff_deriv u v c hum hvm hub hvb hd 0
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul] at key
  rw [mFourierCoeff_eq] at key
  simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul] at key
  rw [integral_complex_ofReal] at key
  have hv0 : ∫ x, v x ∂torusMeasure (Fin N × Fin d) = 0 := by exact_mod_cast key
  rw [← integral_configEquiv v] at hv0
  simpa [v] using hv0

end UniformLSI.Lib.GroundState

end
