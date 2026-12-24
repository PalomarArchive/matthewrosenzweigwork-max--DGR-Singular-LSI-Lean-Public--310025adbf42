module

public import Tablet.ProbabilityMapCompat

public import RieszPoincare.Providers.Chamber.Law

@[expose] public section

/-!
# Poincaré inequality for the ordered-chamber uniform law (`lem:dilute#chamber-poincare`)

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, proof of
`lem:dilute`, L1340–L1361. For `n` particles in the unit cube `[0,1]^d` (flat coordinates
`x (i, j)`, first coordinate `j = 0`), let `λ` be the normalized uniform law on the chamber
`t_1 < ⋯ < t_n` of first coordinates. Then `Var_λ f ≤ ∫ |∇f|² dλ`, i.e. `C_P(λ) ≤ 1`, the
product-cube Poincaré coefficient established for `lem:dilute#cube-poincare`
(`CubePoincare.unitCube_poincare`, constant `1`, independent of `n` and `d`).

Route (source L1343–L1356): pull `f` back by the scalar sorting map `sortMap`
(`Law.lean`: its image law from the uniform cube law is `λ`); `f ∘ sortMap` is only piecewise
`C¹`, so instead of invoking the `C¹` cube inequality we redo its Efron–Stein tensorization with a
one-dimensional Poincaré inequality for functions differentiable off a countable set
(`Line.lean`); along coordinate lines off ties the derivative of `f ∘ sortMap` is a partial of `f`
at the sorted point in a rank-permuted direction, so the energies agree (`sum_lineDeriv_sq`).
Proof-route deviation: the rearrangement inequality (`lem:dilute#rearrangement`) is used for
continuity of `sortMap`, the 1-Lipschitz pullback step is replaced by the exact line-derivative
identity.
-/

set_option autoImplicit false

open MeasureTheory Function Set
open RieszPoincare.Providers.CubePoincare

namespace RieszPoincare.Providers.Chamber

/-- The ordered chamber `{x ∈ [0,1]^(Fin n × Fin d) : x (1,0) < ⋯ < x (n,0)}`:
`n` particles in the unit cube of `ℝ^d` with increasing first coordinates. -/
def chamber (n d : ℕ) (hd : 0 < d) : Set (Fin n × Fin d → ℝ) :=
  {x | (∀ p, x p ∈ Icc (0 : ℝ) 1) ∧ StrictMono fun i : Fin n => x (i, ⟨0, hd⟩)}

/-- The normalized uniform law `λ` on the chamber. -/
noncomputable def chamberLaw (n d : ℕ) (hd : 0 < d) : Measure (Fin n × Fin d → ℝ) :=
  (volume (chamber n d hd))⁻¹ • volume.restrict (chamber n d hd)

variable {n d : ℕ}

lemma chamber_eq (hd : 0 < d) : chamber n d hd = chamberJ ⟨0, hd⟩ := rfl

/-- The law of the sorted uniform cube point is `λ` (source L1344–L1346). -/
theorem map_sortMap_cubeIncl (hd : 0 < d) :
    (Measure.pi fun _ : Fin n × Fin d => ν01).map (fun x => sortMap ⟨0, hd⟩ (cubeIncl x)) =
      chamberLaw n d hd := by
  rw [show (fun x => sortMap ⟨0, hd⟩ (cubeIncl x)) = sortMap ⟨0, hd⟩ ∘ cubeIncl from rfl,
    ← Measure.map_map (continuous_sortMap _).measurable continuous_cubeIncl.measurable,
    map_cubeIncl, map_sortMap_cube, chamberLaw, chamber_eq]

/-- The chamber has volume `1 / n!`. -/
theorem volume_chamber (hd : 0 < d) :
    volume (chamber n d hd) = ((Nat.factorial n : ℕ) : ENNReal)⁻¹ :=
  volume_chamberJ _

instance isProbabilityMeasure_chamberLaw (hd : 0 < d) : IsProbabilityMeasure (chamberLaw n d hd) := by
  rw [← map_sortMap_cubeIncl hd]
  exact Measure.isProbabilityMeasure_map
    ((continuous_sortMap _).measurable.comp continuous_cubeIncl.measurable).aemeasurable

/-- Chamber Poincaré inequality with the cube constant `1`, for every `n`. -/
theorem chamber_poincare_all (hd : 0 < d) (f : (Fin n × Fin d → ℝ) → ℝ) (hf : ContDiff ℝ 1 f) :
    ∫ x, (f x - ∫ y, f y ∂chamberLaw n d hd) ^ 2 ∂chamberLaw n d hd ≤
      ∫ x, ∑ p, (fderiv ℝ f x (Pi.single p 1)) ^ 2 ∂chamberLaw n d hd := by
  set j0 : Fin d := ⟨0, hd⟩
  set P := Measure.pi fun _ : Fin n × Fin d => ν01
  set Φ := fun x => sortMap j0 (cubeIncl x)
  have hΦ : AEMeasurable Φ P :=
    ((continuous_sortMap j0).measurable.comp continuous_cubeIncl.measurable).aemeasurable
  have hmap : P.map Φ = chamberLaw n d hd := map_sortMap_cubeIncl hd
  have hfc : Continuous f := hf.continuous
  have hgc : Continuous fun x => ∑ p, (fderiv ℝ f x (Pi.single p 1)) ^ 2 :=
    continuous_finsetSum _ fun p _ =>
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
  have e1 : ∫ y, f y ∂chamberLaw n d hd = ∫ x, f (Φ x) ∂P := by
    rw [← hmap, integral_map hΦ hfc.aestronglyMeasurable]
  have e2 : ∫ x, (f x - ∫ y, f y ∂chamberLaw n d hd) ^ 2 ∂chamberLaw n d hd =
      cvar P (fun x => f (Φ x)) := by
    rw [e1, ← hmap, integral_map (f := fun x => (f x - ∫ x, f (Φ x) ∂P) ^ 2) hΦ
      ((hfc.sub continuous_const).pow 2).aestronglyMeasurable]
    rfl
  have e3 : ∫ x, ∑ p, (fderiv ℝ f x (Pi.single p 1)) ^ 2 ∂chamberLaw n d hd =
      ∫ x, ∑ p, (fderiv ℝ f (Φ x) (Pi.single p 1)) ^ 2 ∂P := by
    rw [← hmap, integral_map hΦ hgc.aestronglyMeasurable]
  rw [e2, e3]
  exact cvar_cube_sortMap_le j0 hf

/-- **`lem:dilute#chamber-poincare`** (source L1340–L1361). For `n ≥ 2` particles in the unit
cube of `ℝ^d`, the normalized uniform law `λ` on the chamber `t_1 < ⋯ < t_n` of first coordinates
satisfies the Poincaré inequality `Var_λ f ≤ ∫ |∇f|² dλ` for `C¹` tests, with the product-cube
Poincaré coefficient `1` (`CubePoincare.unitCube_poincare`), independent of `n` and `d`. -/
theorem chamber_poincare (hn : 2 ≤ n) (hd : 0 < d) (f : (Fin n × Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 1 f) :
    ∫ x, (f x - ∫ y, f y ∂chamberLaw n d hd) ^ 2 ∂chamberLaw n d hd ≤
      ∫ x, ∑ p, (fderiv ℝ f x (Pi.single p 1)) ^ 2 ∂chamberLaw n d hd :=
  have _ := hn
  chamber_poincare_all hd f hf

end RieszPoincare.Providers.Chamber
