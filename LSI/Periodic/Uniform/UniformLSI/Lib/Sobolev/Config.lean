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
public import UniformLSI.Lib.Poincare.Config
public import UniformLSI.Lib.Sobolev.Torus

/-!
# Sobolev inequality `H¹ ↪ L^p` for `configHaar d N`

`sobolev_configHaar`: for each `d, N` there are `p > 2` and `C ≥ 0` with
`(∫ |f|^p)^{2/p} ≤ C (∫ f² + ∫ ‖labeledGradient f‖²)` for all smooth test functions `f`.
(Here `p = 2m/(m-1)`, `C = 1 + m` for `m = N d ≥ 2`, and `p = 4`, `C = 1 + m` for `m ≤ 1`.)
-/

@[expose] public section

open MeasureTheory
open scoped Real ContDiff

namespace UniformLSI.Lib.Sobolev

open UniformLSI UniformLSI.Lib.Poincare

theorem sobolev_configHaar (d N : ℕ) :
    ∃ p : ℝ, 2 < p ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Config d N → ℝ) (hf : IsSmoothTest f),
      (∫ X, |f X| ^ p ∂configHaar d N) ^ (2 / p) ≤
        C * (∫ X, f X ^ 2 ∂configHaar d N +
          ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d N) := by
  obtain ⟨p, hp, C, hC, H⟩ := sobolev_torus (Fin N × Fin d)
  refine ⟨p, hp, C, hC, fun f hf => ?_⟩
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
  have key := H u v hum hvm hub hvb hd
  have hfu : ∀ X, f X = u (configEquiv d N X) := fun X => by simp [u]
  have hI : ∫ X, |f X| ^ p ∂configHaar d N = ∫ x, |u x| ^ p ∂torusMeasure (Fin N × Fin d) := by
    rw [← integral_configEquiv (fun x => |u x| ^ p)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun X => by simp only [hfu X])
  have hM : ∫ X, f X ^ 2 ∂configHaar d N = ∫ x, u x ^ 2 ∂torusMeasure (Fin N × Fin d) := by
    rw [← integral_configEquiv (fun x => u x ^ 2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun X => by simp only [hfu X])
  have hR : ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d N =
      ∑ c, ∫ x, v c x ^ 2 ∂torusMeasure (Fin N × Fin d) := by
    rw [← integral_finsetSum _ (fun c _ => integrable_sq_of_bdd (hvm c) (hvb c)),
      ← integral_configEquiv (fun x => ∑ c, v c x ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp only [v, MeasurableEquiv.symm_apply_apply]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hI, hM, hR]
  exact key

end UniformLSI.Lib.Sobolev
