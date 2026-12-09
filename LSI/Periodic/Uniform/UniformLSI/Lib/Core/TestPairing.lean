module

public import Mathlib
public import UniformLSI.Frozen.Config
public import UniformLSI.Frozen.ConfigHaar
public import UniformLSI.Frozen.Cover
public import UniformLSI.Frozen.CoverProj
public import UniformLSI.Frozen.CoverRep
public import UniformLSI.Frozen.CollisionSet
public import UniformLSI.Frozen.IsSmoothTest
public import UniformLSI.Frozen.LabeledGradient
public import UniformLSI.Lib.Calculus.CoverProj
public import UniformLSI.Lib.Core.CoverMeasure

/-!
# Pairing smooth tests against cube-supported test functions

For a smooth cover test function `g` supported in `Ũ = (0,1)^{Nd} ∩ π⁻¹(collision-free set)` and
a density `ρ` bounded below on compact subsets of the collision-free set, the weighted pairings
`ψ₁ = (g ∘ rep)/ρ`, `ψ₀ = (∂_c g ∘ rep)/ρ` satisfy, for every smooth labeled test `h`,
`∫ ψ₁ ∂_c h dP = -∫ ψ₀ h dP` with `P = ρ m^{⊗N}` (unweighted integration by parts on the cover).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace UniformLSI.Lib.Core

open UniformLSI UniformLSI.Lib.Calculus

variable {d N : ℕ}

/-- The open set `Ũ = (0,1)^{Nd} ∩ π⁻¹(collision-free set)` of the cover. -/
def goodSet (d N : ℕ) : Set (Cover d N) := cubeIoo d N ∩ coverProj ⁻¹' (collisionSet d N)ᶜ

theorem continuous_coverProj : Continuous (coverProj : Cover d N → Config d N) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp (PiLp.continuous_apply 2 _ (i, j))

theorem isClosed_collisionSet : IsClosed (collisionSet d N) := by
  have : collisionSet d N = ⋃ i : Fin N, ⋃ j : Fin N,
      if i ≠ j then {X : Config d N | X i = X j} else ∅ := by
    ext X; simp [collisionSet]
  rw [this]
  refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
  split_ifs
  · exact isClosed_eq (continuous_apply i) (continuous_apply j)
  · exact isClosed_empty

theorem isOpen_goodSet : IsOpen (goodSet d N) :=
  isOpen_cubeIoo.inter (isClosed_collisionSet.isOpen_compl.preimage continuous_coverProj)

/-- Coordinates of the gradient on the cover are directional derivatives. -/
theorem gradient_apply (F : Cover d N → ℝ) (y : Cover d N) (c : Fin N × Fin d) :
    (gradient F y) c = fderiv ℝ F y (EuclideanSpace.single c 1) := by
  have h1 : inner ℝ (gradient F y) (EuclideanSpace.single c (1 : ℝ)) =
      fderiv ℝ F y (EuclideanSpace.single c 1) := by
    unfold gradient
    exact InnerProductSpace.toDual_symm_apply
  rw [EuclideanSpace.inner_single_right] at h1
  simpa using h1

/-- Integrals against `P = ρ m^{⊗N}`. -/
theorem integral_withDensity_ofReal {ρ : Config d N → ℝ} (hρm : Measurable ρ)
    (F : Config d N → ℝ) :
    ∫ X, F X ∂(configHaar d N).withDensity (fun X => ENNReal.ofReal (ρ X)) =
      ∫ X, max (ρ X) 0 * F X ∂configHaar d N := by
  have hm : Measurable fun X => ENNReal.ofReal (ρ X) := ENNReal.measurable_ofReal.comp hρm
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

/-- The local lower bound hypothesis on the density. -/
def LocLowerBound (ρ : Config d N → ℝ) : Prop :=
  ∀ K : Set (Config d N), IsCompact K → K ⊆ (collisionSet d N)ᶜ →
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ X ∂configHaar d N, X ∈ K → c ≤ ρ X

/-- A test function on the cover: smooth, compactly supported in `goodSet`. -/
structure IsCoverTest (g : Cover d N → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g
  subset : tsupport g ⊆ goodSet d N

theorem IsCoverTest.continuous {g : Cover d N → ℝ} (hg : IsCoverTest g) : Continuous g :=
  hg.smooth.continuous

theorem IsCoverTest.image_compact {g : Cover d N → ℝ} (hg : IsCoverTest g) :
    IsCompact (coverProj '' tsupport g) := hg.compact.image continuous_coverProj

theorem IsCoverTest.image_subset {g : Cover d N → ℝ} (hg : IsCoverTest g) :
    coverProj '' tsupport g ⊆ (collisionSet d N)ᶜ := by
  rintro _ ⟨y, hy, rfl⟩
  exact (hg.subset hy).2

theorem IsCoverTest.support_subset {g : Cover d N → ℝ} (hg : IsCoverTest g) :
    Function.support g ⊆ cubeIoo d N :=
  (subset_tsupport g).trans (hg.subset.trans Set.inter_subset_left)

/-- The partial derivative `∂_c g`. -/
noncomputable def pdir (g : Cover d N → ℝ) (c : Fin N × Fin d) (y : Cover d N) : ℝ :=
  fderiv ℝ g y (EuclideanSpace.single c 1)

theorem tsupport_pdir_subset (g : Cover d N → ℝ) (c : Fin N × Fin d) :
    tsupport (pdir g c) ⊆ tsupport g :=
  tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single c 1)

theorem IsCoverTest.pdir_support_subset {g : Cover d N → ℝ} (hg : IsCoverTest g)
    (c : Fin N × Fin d) : Function.support (pdir g c) ⊆ cubeIoo d N :=
  (subset_tsupport _).trans ((tsupport_pdir_subset g c).trans
    (hg.subset.trans Set.inter_subset_left))

theorem IsCoverTest.continuous_pdir {g : Cover d N → ℝ} (hg : IsCoverTest g)
    (c : Fin N × Fin d) : Continuous (pdir g c) :=
  (hg.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

/-- If `G` vanishes off `tsupport g` and `ρ ≥ c > 0` a.e. on `π(tsupport g)`, then
`max ρ 0 * (G ∘ rep / ρ) = G ∘ rep` a.e. -/
theorem max_mul_div_ae {ρ : Config d N → ℝ} {g G : Cover d N → ℝ}
    (hG : Function.support G ⊆ tsupport g) {c : ℝ} (hc : 0 < c)
    (hρ : ∀ᵐ X ∂configHaar d N, X ∈ coverProj '' tsupport g → c ≤ ρ X) :
    ∀ᵐ X ∂configHaar d N, max (ρ X) 0 * (G (coverRep X) / ρ X) = G (coverRep X) := by
  filter_upwards [hρ] with X hX
  by_cases hGX : G (coverRep X) = 0
  · simp [hGX]
  · have hmem : X ∈ coverProj '' tsupport g :=
      ⟨coverRep X, hG (Function.mem_support.mpr hGX), coverProj_coverRep X⟩
    have hpos : 0 < ρ X := hc.trans_le (hX hmem)
    rw [max_eq_left hpos.le]
    field_simp

end UniformLSI.Lib.Core
