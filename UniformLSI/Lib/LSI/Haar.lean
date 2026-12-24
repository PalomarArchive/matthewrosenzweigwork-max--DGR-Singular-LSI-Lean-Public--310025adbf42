module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.CoverProj
public import UniformLSI.Frozen.CoverRep
public import UniformLSI.Frozen.IsSmoothTest
public import UniformLSI.Frozen.LabeledGradient
public import UniformLSI.Frozen.EntropyExt
public import UniformLSI.Lib.Calculus.CoverProj
public import UniformLSI.Lib.Poincare.Plumbing
public import UniformLSI.Lib.Poincare.TorusFourier
public import UniformLSI.Lib.Poincare.TorusPoincare
public import UniformLSI.Lib.Poincare.Config
public import UniformLSI.Lib.Port.Collision
public import UniformLSI.Lib.LSI.Entropy
public import UniformLSI.Lib.LSI.TorusLSI

/-!
# Dimension-free logarithmic Sobolev inequality for `configHaar d N`

`lsi_configHaar`: there is a constant `C` (independent of `d` and `N`; here `C = 10`) with
`Ent_{m^{⊗N}}(f²) ≤ C ∫ ‖labeledGradient f‖²` for every smooth test function `f`.
-/

@[expose] public section

open MeasureTheory
open scoped Real ContDiff

namespace UniformLSI.Lib.LSI

open UniformLSI UniformLSI.Lib.Poincare

/-- The a.e.-measurability proof used in the statement of `lsi_configHaar`. -/
theorem hAEM {d N : ℕ} (f : Config d N → ℝ) (hf : IsSmoothTest f) :
    AEMeasurable (fun X => (f X ^ 2).toNNReal) (configHaar d N) := by
  have hgs : ContDiff ℝ ∞ (f ∘ coverProj) := hf
  have hfe : f = (f ∘ coverProj) ∘ coverRep := by
    funext X; simp [Function.comp_apply, Calculus.coverProj_coverRep]
  have hfm : Measurable f := by
    rw [hfe]; exact hgs.continuous.measurable.comp Calculus.measurable_coverRep
  exact ((hfm.pow_const 2).real_toNNReal).aemeasurable

theorem lsi_configHaar :
    ∃ C : ℝ, 0 < C ∧ ∀ {d N : ℕ} (f : Config d N → ℝ) (hf : IsSmoothTest f),
      entropyExt (configHaar d N) (fun X => (f X ^ 2).toNNReal) (hAEM f hf) ≤
        ENNReal.ofReal (C * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d N) := by
  refine ⟨10, by norm_num, ?_⟩
  intro d N f hf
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
  have key := lsi_torus u v hum hvm hub hvb hd
  have hfu : ∀ X, f X = u (configEquiv d N X) := fun X => by simp [u]
  -- bounds for F = f²
  obtain ⟨K, hK⟩ := hub
  have hFK : ∀ X, f X ^ 2 ≤ K ^ 2 := fun X => by
    have := hK (configEquiv d N X)
    rw [← hfu X] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hF0 : ∀ X, 0 ≤ f X ^ 2 := fun X => sq_nonneg _
  have hEnt : entR (configHaar d N) (fun X => f X ^ 2) =
      entR (torusMeasure (Fin N × Fin d)) (fun x => u x ^ 2) := by
    unfold entR
    have e1 : ∫ X, f X ^ 2 * Real.log (f X ^ 2) ∂configHaar d N =
        ∫ x, u x ^ 2 * Real.log (u x ^ 2) ∂torusMeasure (Fin N × Fin d) := by
      rw [← integral_configEquiv (fun x => u x ^ 2 * Real.log (u x ^ 2))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun X => by simp only [hfu X])
    have e2 : ∫ X, f X ^ 2 ∂configHaar d N = ∫ x, u x ^ 2 ∂torusMeasure (Fin N × Fin d) := by
      rw [← integral_configEquiv (fun x => u x ^ 2)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun X => by simp only [hfu X])
    rw [e1, e2]
  have hR : ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d N =
      ∑ c, ∫ x, v c x ^ 2 ∂torusMeasure (Fin N × Fin d) := by
    rw [← integral_finsetSum _ (fun c _ => integrable_sq_of_bdd (hvm c) (hvb c)),
      ← integral_configEquiv (fun x => ∑ c, v c x ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp only [v, MeasurableEquiv.symm_apply_apply]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [entropyExt_eq_ofReal_entR (configHaar d N) (fun X => f X ^ 2) (hfm.pow_const 2) hF0 hFK _,
    hR]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hEnt]
  exact key

end UniformLSI.Lib.LSI
