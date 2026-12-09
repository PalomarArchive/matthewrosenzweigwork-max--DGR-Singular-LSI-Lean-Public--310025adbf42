module

public import Mathlib
public import UniformLSI.Lib.Poincare.Plumbing
public import UniformLSI.Lib.Poincare.TorusFourier
public import UniformLSI.Lib.LSI.Entropy
public import UniformLSI.Lib.LSI.TorusLSI
public import UniformLSI.Lib.Sobolev.CircleOsc

/-!
# One-dimensional Sobolev bound along each coordinate of the torus

For bounded measurable `u` with bounded measurable coordinate derivatives `v c` on `ι → 𝕋`:
`u(x)² ≤ ∫ (u² + 2|u||v c|)(update x c t) dt`.
Namespace `UniformLSI.Lib.Sobolev`.
-/

@[expose] public section

open MeasureTheory Function

namespace UniformLSI.Lib.Sobolev

open UniformLSI.Lib.Poincare UniformLSI.Lib.LSI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sq_le_slice (u : (ι → UnitAddCircle) → ℝ) (v : ι → (ι → UnitAddCircle) → ℝ)
    (hum : Measurable u) (hvm : ∀ c, Measurable (v c))
    (hub : ∃ B, ∀ x, |u x| ≤ B) (hvb : ∀ c, ∃ B, ∀ x, |v c x| ≤ B)
    (hd : ∀ c x t, HasDerivAt (fun τ : ℝ => u (x + shift c τ)) (v c (x + shift c t)) t)
    (c : ι) (x : ι → UnitAddCircle) :
    u x ^ 2 ≤ ∫ t, (u (update x c t) ^ 2 + 2 * |u (update x c t)| * |v c (update x c t)|)
      ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  obtain ⟨K, hK⟩ := hub
  obtain ⟨Bc, hBc⟩ := hvb c
  set ν : Measure UnitAddCircle := AddCircle.haarAddCircle with hν
  have hum' : Measurable fun t => u (update x c t) := hum.comp (measurable_update x)
  have hvm' : Measurable fun t => v c (update x c t) := (hvm c).comp (measurable_update x)
  set a : UnitAddCircle → ℝ := fun t => u (update x c t) ^ 2 with ha
  set a' : UnitAddCircle → ℝ := fun t => 2 * u (update x c t) * v c (update x c t) with ha'
  have ha'm : Measurable a' := (measurable_const.mul hum').mul hvm'
  have ha'b : ∀ t, |a' t| ≤ 2 * K * Bc := fun t => by
    simp only [ha']
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hK _) (by norm_num)) (hBc _) (abs_nonneg _)
      (by have := (abs_nonneg (u x)).trans (hK x); positivity)
  have hd' : ∀ τ : ℝ, HasDerivAt (fun s : ℝ => a (s : UnitAddCircle)) (a' (τ : UnitAddCircle)) τ := by
    intro τ
    have h0 := (hd c (update x c 0) τ).pow 2
    have e : (fun s : ℝ => a (s : UnitAddCircle)) = fun s => u (update x c 0 + shift c s) ^ 2 :=
      funext fun s => by simp only [ha, update_eq_add_shift]
    rw [e]
    convert h0 using 1
    simp only [ha', update_eq_add_shift]
    norm_num
  have hosc := circle_osc_bound a a' ha'm ha'b hd' (x c)
  have hax : a (x c) = u x ^ 2 := by simp [ha]
  rw [hax] at hosc
  have hai : Integrable a ν :=
    integrable_of_bdd_meas (hum'.pow_const 2) (C := K ^ 2) fun t => by
      simp only [ha]
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK _) 2
  have hai' : Integrable (fun t => |a' t|) ν :=
    integrable_of_bdd_meas ha'm.abs (C := 2 * K * Bc) fun t => by
      rw [abs_abs]; exact ha'b t
  have habs : ∀ t, |a' t| = 2 * |u (update x c t)| * |v c (update x c t)| := fun t => by
    simp only [ha']
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have : ∫ t, (u (update x c t) ^ 2 + 2 * |u (update x c t)| * |v c (update x c t)|) ∂ν =
      ∫ t, a t ∂ν + ∫ t, |a' t| ∂ν := by
    rw [← integral_add hai hai']
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [ha, habs t]
  rw [this]
  have := (abs_le.1 hosc).2
  linarith

end UniformLSI.Lib.Sobolev
