module

public import Mathlib
public import UniformLSI.Lib.Poincare.Plumbing
public import UniformLSI.Lib.Poincare.TorusFourier
public import UniformLSI.Lib.LSI.Entropy
public import UniformLSI.Lib.LSI.CoordSlice
public import UniformLSI.Lib.LSI.Subadditivity
public import UniformLSI.Lib.LSI.SqEntropy
public import UniformLSI.Lib.LSI.CircleSup

/-!
# Dimension-free LSI on the torus `(ι → 𝕋, torusMeasure ι)`

* `circle_lsi`: one-coordinate LSI `Ent(a²) ≤ 10 ∫ a'²` on the circle.
* `lsi_torus`: `Ent(u²) ≤ 10 ∑_c ∫ (∂_c u)²` for bounded measurable `u` with bounded measurable
  coordinate derivatives (the same hypotheses as `poincare_torus`), by sub-additivity of entropy.
Namespace `UniformLSI.Lib.LSI`.
-/

@[expose] public section

open MeasureTheory Function

namespace UniformLSI.Lib.LSI

open UniformLSI.Lib.Poincare

theorem circle_lsi (a a' : UnitAddCircle → ℝ) (ham : Measurable a) {K : ℝ}
    (haK : ∀ t, |a t| ≤ K) (ha'm : Measurable a') {B : ℝ} (ha'b : ∀ t, |a' t| ≤ B)
    (hd : ∀ τ : ℝ, HasDerivAt (fun s : ℝ => a (s : UnitAddCircle)) (a' (τ : UnitAddCircle)) τ) :
    entR (AddCircle.haarAddCircle : Measure UnitAddCircle) (fun t => a t ^ 2) ≤
      10 * ∫ t, a' t ^ 2 ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) :=
  entR_sq_le ham haK (integral_nonneg fun _ => sq_nonneg _) (circle_sup_bound a a' ha'm ha'b hd)

theorem update_eq_add_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → UnitAddCircle)
    (c : ι) (s : ℝ) : update x c (s : UnitAddCircle) = update x c 0 + shift c s := by
  funext i
  by_cases h : i = c
  · subst h; simp [shift]
  · simp [shift, h]

theorem lsi_torus {ι : Type*} [Fintype ι] [DecidableEq ι] (u : (ι → UnitAddCircle) → ℝ)
    (v : ι → (ι → UnitAddCircle) → ℝ) (hum : Measurable u) (hvm : ∀ c, Measurable (v c))
    (hub : ∃ B, ∀ x, |u x| ≤ B) (hvb : ∀ c, ∃ B, ∀ x, |v c x| ≤ B)
    (hd : ∀ c x t, HasDerivAt (fun τ : ℝ => u (x + shift c τ)) (v c (x + shift c t)) t) :
    entR (torusMeasure ι) (fun x => u x ^ 2) ≤ 10 * ∑ c, ∫ x, v c x ^ 2 ∂torusMeasure ι := by
  obtain ⟨K, hK⟩ := hub
  set ν : Measure UnitAddCircle := AddCircle.haarAddCircle with hν
  have hFm : Measurable fun x => u x ^ 2 := hum.pow_const 2
  have hF0 : ∀ x, 0 ≤ u x ^ 2 := fun x => sq_nonneg _
  have hFK : ∀ x, u x ^ 2 ≤ K ^ 2 := fun x => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK x) 2
  have hsub := entR_subadditive ν hFm hF0 hFK
  refine hsub.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  obtain ⟨Bc, hBc⟩ := hvb c
  have hv2m : Measurable fun y => v c y ^ 2 := (hvm c).pow_const 2
  have hv2b : ∀ y, |v c y ^ 2| ≤ Bc ^ 2 := fun y => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBc y) 2
  have hslice : ∀ x : ι → UnitAddCircle,
      entR ν (fun t => (fun y => u y ^ 2) (update x c t)) ≤
        10 * condExp ν c (fun y => v c y ^ 2) x := by
    intro x
    have h := circle_lsi (fun t => u (update x c t)) (fun t => v c (update x c t))
      (hum.comp (measurable_update x)) (K := K) (fun _ => hK _)
      ((hvm c).comp (measurable_update x)) (B := Bc) (fun _ => hBc _) (fun τ => by
        have e : (fun s : ℝ => u (update x c (s : UnitAddCircle))) =
            fun s => u (update x c 0 + shift c s) := funext fun s => by
          rw [update_eq_add_shift]
        have e2 : v c (update x c (τ : UnitAddCircle)) = v c (update x c 0 + shift c τ) := by
          rw [update_eq_add_shift]
        show HasDerivAt (fun s : ℝ => u (update x c (s : UnitAddCircle)))
          (v c (update x c (τ : UnitAddCircle))) τ
        rw [e, e2]
        exact hd c (update x c 0) τ)
    exact h
  obtain ⟨M, hM⟩ := bdd_entSlice ν c hFm hF0 hFK
  have hcb := condExp_bounds ν c hv2m (a := -(Bc ^ 2)) (b := Bc ^ 2)
    (fun y => abs_le.1 (hv2b y))
  calc ∫ x, entR ν (fun t => (fun y => u y ^ 2) (update x c t)) ∂(Measure.pi fun _ : ι => ν)
      ≤ ∫ x, 10 * condExp ν c (fun y => v c y ^ 2) x ∂(Measure.pi fun _ : ι => ν) :=
        integral_mono (integrable_of_bdd_meas (measurable_entSlice ν c hFm) hM)
          (integrable_of_bdd_meas ((measurable_condExp ν c hv2m).const_mul 10)
            (C := 10 * Bc ^ 2) fun x => by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
              exact mul_le_mul_of_nonneg_left (abs_le.2 (hcb x)) (by norm_num))
          hslice
    _ = 10 * ∫ x, v c x ^ 2 ∂(Measure.pi fun _ : ι => ν) := by
        rw [integral_const_mul, integral_condExp ν c hv2m hv2b]

end UniformLSI.Lib.LSI
