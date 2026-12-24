module

public import Mathlib

@[expose] public section

/-!
# Rotating `ℓ` onto the first axis of `ℝ × ℝ^{n+1}`

An isometry `U : ℝ^{n+2} ≃ₗᵢ WithLp 2 (ℝ × ℝ^{n+1})` with `U ℓ = (|ℓ|, 0)` transports Lebesgue
integrals on `ℝ^{n+2}` to `ℝ × ℝ^{n+1}`; in these coordinates `k ↦ (x, y)` one has
`|k|² = x² + |y|²`, `k·ℓ = x|ℓ|`, `|ℓ ± k|² = (|ℓ| ± x)² + |y|²`.
-/

open Real MeasureTheory Set Function WithLp
open scoped RealInnerProductSpace

namespace RieszPoincare.EuclidLimReg

/-- `F_n = ℝ × ℝ^{n+1}` with the Euclidean (`L²`) norm. -/
abbrev Cyl (n : ℕ) := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n + 1)))

lemma finrank_cyl (n : ℕ) : Module.finrank ℝ (Cyl n) = n + 2 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (n + 1)))).finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  ring

lemma norm_sq_cyl {n : ℕ} (x : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖(toLp 2 (x, y) : Cyl n)‖ ^ 2 = x ^ 2 + ‖y‖ ^ 2 := by
  rw [prod_norm_sq_eq_of_L2]; simp

lemma exists_rotation {n : ℕ} (ℓ : EuclideanSpace ℝ (Fin (n + 2))) :
    ∃ U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] Cyl n, U ℓ = toLp 2 (‖ℓ‖, 0) := by
  let J : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] Cyl n :=
    ((stdOrthonormalBasis ℝ (Cyl n)).reindex (finCongr (finrank_cyl n))).repr.symm
  have hn : ‖J ℓ‖ = ‖(toLp 2 (‖ℓ‖, 0) : Cyl n)‖ := by
    rw [LinearIsometryEquiv.norm_map, norm_toLp_fst]; simp
  refine ⟨J.trans (Submodule.reflection (ℝ ∙ (J ℓ - toLp 2 (‖ℓ‖, 0)))ᗮ), ?_⟩
  simp only [LinearIsometryEquiv.trans_apply]
  exact Submodule.reflection_sub hn

lemma integral_rotation {n : ℕ} (U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] Cyl n)
    (G : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) :
    ∫ k, G k = ∫ q : ℝ × EuclideanSpace ℝ (Fin (n + 1)), G (U.symm (toLp 2 q)) := by
  rw [← (U.symm.measurePreserving).integral_comp U.symm.toHomeomorph.measurableEmbedding G]
  exact ((WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin (n + 1)))).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin (n + 1)))).measurableEmbedding
    (fun z => G (U.symm z))).symm

section Coordinates

variable {n : ℕ} {ℓ : EuclideanSpace ℝ (Fin (n + 2))} {U : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] Cyl n}

omit ℓ in
lemma rot_norm_sq (x : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖U.symm (toLp 2 (x, y))‖ ^ 2 = x ^ 2 + ‖y‖ ^ 2 := by
  rw [LinearIsometryEquiv.norm_map, norm_sq_cyl]

lemma rot_inner (hU : U ℓ = toLp 2 (‖ℓ‖, 0)) (x : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪U.symm (toLp 2 (x, y)), ℓ⟫ = x * ‖ℓ‖ := by
  rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply, hU, prod_inner_apply]
  simp [mul_comm]

lemma rot_add_norm_sq (hU : U ℓ = toLp 2 (‖ℓ‖, 0)) (x : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖ℓ + U.symm (toLp 2 (x, y))‖ ^ 2 = (‖ℓ‖ + x) ^ 2 + ‖y‖ ^ 2 := by
  rw [← U.norm_map, map_add, LinearIsometryEquiv.apply_symm_apply, hU, ← toLp_add,
    Prod.mk_add_mk, zero_add, norm_sq_cyl]

lemma rot_sub_norm_sq (hU : U ℓ = toLp 2 (‖ℓ‖, 0)) (x : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖ℓ - U.symm (toLp 2 (x, y))‖ ^ 2 = (‖ℓ‖ - x) ^ 2 + ‖y‖ ^ 2 := by
  rw [← U.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply, hU, ← toLp_sub,
    Prod.mk_sub_mk, zero_sub, norm_sq_cyl, norm_neg]

end Coordinates

end RieszPoincare.EuclidLimReg
