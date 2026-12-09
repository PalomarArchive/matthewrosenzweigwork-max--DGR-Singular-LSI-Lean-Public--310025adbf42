module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.CoverProj
public import UniformLSI.Frozen.CoverRep
public import UniformLSI.Frozen.IsSmoothTest
public import UniformLSI.Frozen.LabeledGradient
public import UniformLSI.Lib.Calculus.CoverProj
public import UniformLSI.Lib.Poincare.Plumbing
public import UniformLSI.Lib.Poincare.TorusFourier
public import UniformLSI.Lib.Poincare.TorusPoincare

/-!
# Poincaré inequality for `configHaar d N` with the frozen labeled gradient

`poincare_configHaar`: `Var_{m^{⊗N}}(f) ≤ (1/(4π²)) ∫ ‖labeledGradient f‖²`, deduced from
`poincare_torus` on `Fin N × Fin d → 𝕋` through `configEquiv`.
-/

@[expose] public section

open MeasureTheory
open scoped Real ContDiff

namespace UniformLSI.Lib.Poincare

open UniformLSI

variable {d N : ℕ}

theorem exists_bound_comp_coverRep {E : Type*} [NormedAddCommGroup E] (h : Cover d N → E)
    (hc : Continuous h) : ∃ C, ∀ X : Config d N, ‖h (coverRep X)‖ ≤ C := by
  have hK : IsCompact ((WithLp.toLp 2 : (Fin N × Fin d → ℝ) → Cover d N) ''
      Set.Icc (0 : Fin N × Fin d → ℝ) 1) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin d => ℝ))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun X => hC _ (UniformLSI.Lib.Calculus.coverRep_mem_Icc X)⟩

theorem gradient_apply (g : Cover d N → ℝ) (z : Cover d N) (c : Fin N × Fin d) :
    (gradient g z) c = fderiv ℝ g z (EuclideanSpace.single c 1) := by
  have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := EuclideanSpace.single c (1 : ℝ))
    (y := fderiv ℝ g z)
  rw [EuclideanSpace.inner_single_right] at h1
  simpa [gradient] using h1

/-- The coordinate shift in cover coordinates. -/
theorem configEquiv_coverProj_add_single (y : Cover d N) (c : Fin N × Fin d) (τ : ℝ) :
    configEquiv d N (coverProj (y + τ • EuclideanSpace.single c (1 : ℝ))) =
      configEquiv d N (coverProj y) + shift c τ := by
  funext j
  simp only [configEquiv_coverProj, Pi.add_apply, shift]
  by_cases h : j = c
  · subst h; simp
  · simp [h]

theorem poincare_configHaar {d N : ℕ} (f : Config d N → ℝ) (hf : IsSmoothTest f) :
    ∫ X, (f X - ∫ Y, f Y ∂configHaar d N) ^ 2 ∂configHaar d N ≤
      (1 / (4 * Real.pi ^ 2)) * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d N := by
  set g : Cover d N → ℝ := f ∘ coverProj with hg
  have hgs : ContDiff ℝ ∞ g := hf
  have hgd : Differentiable ℝ g := hgs.differentiable (by simp)
  have hgc : Continuous (gradient g) :=
    (LinearIsometryEquiv.continuous _).comp
      ((hgs.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv one_ne_zero)
  have hcc : ∀ c : Fin N × Fin d, Continuous fun z : Cover d N => (gradient g z) c := fun c =>
    (EuclideanSpace.proj c : Cover d N →L[ℝ] ℝ).continuous.comp hgc
  let u : (Fin N × Fin d → UnitAddCircle) → ℝ := fun x => f ((configEquiv d N).symm x)
  let v : Fin N × Fin d → (Fin N × Fin d → UnitAddCircle) → ℝ := fun c x =>
    (labeledGradient f hf ((configEquiv d N).symm x)) c
  have hfe : f = g ∘ coverRep := by
    funext X; simp [hg, Function.comp_apply, Calculus.coverProj_coverRep]
  have hlg : ∀ X c, (labeledGradient f hf X) c = (gradient g (coverRep X)) c := fun X c => rfl
  -- measurability and boundedness
  have hfm : Measurable f := by
    rw [hfe]; exact hgs.continuous.measurable.comp Calculus.measurable_coverRep
  have hum : Measurable u := hfm.comp (configEquiv d N).symm.measurable
  have hvm : ∀ c, Measurable (v c) := fun c =>
    (hcc c).measurable.comp
      (Calculus.measurable_coverRep.comp (configEquiv d N).symm.measurable)
  have hub : ∃ B, ∀ x, |u x| ≤ B := by
    obtain ⟨C, hC⟩ := exists_bound_comp_coverRep g hgs.continuous
    refine ⟨C, fun x => ?_⟩
    have := hC ((configEquiv d N).symm x)
    rw [Real.norm_eq_abs] at this
    have h2 : u x = g (coverRep ((configEquiv d N).symm x)) := congrFun hfe _
    rw [h2]; exact this
  have hvb : ∀ c, ∃ B, ∀ x, |v c x| ≤ B := fun c => by
    obtain ⟨C, hC⟩ := exists_bound_comp_coverRep _ (hcc c)
    exact ⟨C, fun x => by
      have := hC ((configEquiv d N).symm x)
      rw [Real.norm_eq_abs] at this
      exact this⟩
  have hd : ∀ c x t, HasDerivAt (fun τ : ℝ => u (x + shift c τ)) (v c (x + shift c t)) t := by
    intro c x t
    obtain ⟨y, hy⟩ : ∃ y : Cover d N, x = configEquiv d N (coverProj y) :=
      ⟨coverRep ((configEquiv d N).symm x), by
        rw [Calculus.coverProj_coverRep, MeasurableEquiv.apply_symm_apply]⟩
    have hu : ∀ τ : ℝ, u (x + shift c τ) = g (y + τ • EuclideanSpace.single c (1 : ℝ)) := by
      intro τ
      rw [hy, ← configEquiv_coverProj_add_single]
      simp [u, hg]
    have hv : v c (x + shift c t) =
        fderiv ℝ g (y + t • EuclideanSpace.single c (1 : ℝ)) (EuclideanSpace.single c 1) := by
      rw [hy, ← configEquiv_coverProj_add_single]
      simp only [v, MeasurableEquiv.symm_apply_apply]
      rw [Calculus.labeledGradient_coverProj', gradient_apply]
    rw [hv]
    simp_rw [hu]
    have h1 : HasDerivAt (fun τ : ℝ => y + τ • EuclideanSpace.single c (1 : ℝ))
        (EuclideanSpace.single c (1 : ℝ)) t := by
      simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single c (1 : ℝ))).const_add y
    exact (hgd _).hasFDerivAt.comp_hasDerivAt t h1
  have key := poincare_torus u v hum hvm hub hvb hd
  have hfu : ∀ X, f X = u (configEquiv d N X) := fun X => by simp [u]
  have hM : ∫ Y, f Y ∂configHaar d N = ∫ y, u y ∂torusMeasure (Fin N × Fin d) := by
    rw [← integral_configEquiv u]
    exact integral_congr_ae (Filter.Eventually.of_forall fun X => hfu X)
  have hL : ∫ X, (f X - ∫ Y, f Y ∂configHaar d N) ^ 2 ∂configHaar d N =
      ∫ x, (u x - ∫ y, u y ∂torusMeasure (Fin N × Fin d)) ^ 2
        ∂torusMeasure (Fin N × Fin d) := by
    rw [← integral_configEquiv (fun x => (u x - ∫ y, u y ∂torusMeasure (Fin N × Fin d)) ^ 2), hM]
    exact integral_congr_ae (Filter.Eventually.of_forall fun X => by simp only [hfu X])
  have hR : ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d N =
      ∑ c, ∫ x, v c x ^ 2 ∂torusMeasure (Fin N × Fin d) := by
    rw [← integral_finsetSum _ (fun c _ => integrable_sq_of_bdd (hvm c) (hvb c)),
      ← integral_configEquiv (fun x => ∑ c, v c x ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp only [v, MeasurableEquiv.symm_apply_apply]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hL, hR]
  exact key

end UniformLSI.Lib.Poincare
