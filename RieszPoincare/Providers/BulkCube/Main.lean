module

public import RieszPoincare.Providers.BulkCube.Scaling

@[expose] public section

/-!
# `lem:periodic-bulk-cube` and its rectangular extension

Source: `Uniform_Spectral_Gaps_Specialist_Revised_20261121_1513_EST(1).tex`, App. A,
Lemma `lem:periodic-bulk-cube` (L4651–L4657) and the rectangular extension proved with it
(L4659); standing data `d ≥ 2`, `0 < s < d` (L4337).

> On a Euclidean cube `Q` of side `l`, let at most `n₀` labeled particles have density
> proportional to `exp(-A ∑_{i<j} |x_i - x_j|^{-s})` times a positive measurable multiplier of
> ratio at most `D`. If `0 ≤ A l^{-s} ≤ D`, the Poincaré coefficient is at most `C(d,s,n₀,D) l²`.
> [L4659] … if every side of `Q` lies in `[l/2, l]`, the same conclusion holds with the same
> parameter dependence.

Encoding.
* Configurations of `n` particles: `EuclideanSpace ℝ (Fin n × Fin d)`, `particle X i = x_i`
  (as for the torus lift `ConfigurationLift`); the gradient is the full configuration gradient,
  `‖∇f‖² = ∑_i |∇_{x_i} f|²`.
* The box `Q = ∏_a [b_a, b_a + L_a]` and `Q^n = boxConfig b L`; the cube is `L_a = l`.
* Density `ρ = e^{-A ∑_{i<j} |x_i - x_j|^{-s}} · m` (unnormalised: the normalising constant
  cancels from both sides). "Poincaré coefficient at most `K`" is
  `Var_ρ f ≤ K E_ρ |∇f|²`, written with the weighted mean `∫ f ρ / ∫ ρ`:
  `∫_{Q^n} (f - ∫ f ρ / ∫ ρ)² ρ ≤ K ∫_{Q^n} |∇f|² ρ`.
* Multiplier of ratio at most `D`: `m` measurable, `m > 0` on `Q^n` and `m X ≤ D m Y` for
  `X, Y ∈ Q^n` (i.e. `sup m ≤ D inf m`).
* Test functions: `C¹` on the ambient space (as for `ball_poincare`/`convex_poincare`; lifts of
  the torus `SmoothCore` functions are `C^∞`).
* `C` depends only on `d, s, n₀, D` (it is chosen before `n ≤ n₀, l, b, L, A, m, f`).
  The hypothesis `s < d` of the standing data is not needed by this proof and is omitted
  (the statement is the stronger one).
-/

set_option autoImplicit false

open MeasureTheory Set

namespace RieszPoincare.Providers.BulkCube

/-- **`lem:periodic-bulk-cube#rectangular-extension`** (App. A, L4651–L4659): for `d ≥ 2`,
`s > 0`, every `n₀` and `D` there is `C = C(d, s, n₀, D)` such that, on every box with sides in
`[l/2, l]`, for every `n ≤ n₀`, coupling `0 ≤ A l^{-s} ≤ D`, multiplier of ratio at most `D` and
`C¹` test function, the Poincaré coefficient of `e^{-A∑_{i<j}|x_i-x_j|^{-s}} m` on `Q^n` is at
most `C l²`. -/
theorem periodic_bulk_cube_rect {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (n₀ : ℕ) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≤ n₀ → ∀ l : ℝ, 0 < l → ∀ b L : Fin d → ℝ,
      (∀ a, l / 2 ≤ L a ∧ L a ≤ l) → ∀ A : ℝ, 0 ≤ A → A * l ^ (-s) ≤ D →
      ∀ m : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, Measurable m →
      (∀ X ∈ boxConfig b L, 0 < m X) →
      (∀ X ∈ boxConfig b L, ∀ Y ∈ boxConfig b L, m X ≤ D * m Y) →
      ∀ f : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, ContDiff ℝ 1 f →
      ∫ X in boxConfig b L, (f X - (∫ Y in boxConfig b L,
          f Y * (Real.exp (-rieszInteraction A s Y) * m Y)) /
          ∫ Y in boxConfig b L, Real.exp (-rieszInteraction A s Y) * m Y) ^ 2 *
          (Real.exp (-rieszInteraction A s X) * m X) ≤
        C * l ^ 2 * ∫ X in boxConfig b L, ‖gradient f X‖ ^ 2 *
          (Real.exp (-rieszInteraction A s X) * m X) := by
  choose K hK0 hK using fun n : ℕ => rect_fixed_n (n := n) hd hs D
  refine ⟨∑ k ∈ Finset.range (n₀ + 1), K k, Finset.sum_nonneg fun k _ => hK0 k, ?_⟩
  intro n hn l hl b L hL A hA hAD m hm hmpos hmrat f hf
  refine (hK n l hl b L hL A hA hAD m hm hmpos hmrat f hf).trans ?_
  have hKn : K n ≤ ∑ k ∈ Finset.range (n₀ + 1), K k :=
    Finset.single_le_sum (fun k _ => hK0 k) (Finset.mem_range.2 (by omega))
  have hE : 0 ≤ ∫ X in boxConfig b L, ‖gradient f X‖ ^ 2 *
      (Real.exp (-rieszInteraction A s X) * m X) :=
    setIntegral_nonneg (measurableSet_boxConfig' b L) fun X hX =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (hmpos X hX).le)
  gcongr

/-- **`lem:periodic-bulk-cube`** (App. A, L4651–L4657): the cube `Q = ∏_a [b_a, b_a + l]`. -/
theorem periodic_bulk_cube {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (n₀ : ℕ) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≤ n₀ → ∀ l : ℝ, 0 < l → ∀ b : Fin d → ℝ,
      ∀ A : ℝ, 0 ≤ A → A * l ^ (-s) ≤ D →
      ∀ m : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, Measurable m →
      (∀ X ∈ boxConfig b (fun _ => l), 0 < m X) →
      (∀ X ∈ boxConfig b (fun _ => l), ∀ Y ∈ boxConfig b (fun _ => l), m X ≤ D * m Y) →
      ∀ f : EuclideanSpace ℝ (Fin n × Fin d) → ℝ, ContDiff ℝ 1 f →
      ∫ X in boxConfig b (fun _ => l), (f X - (∫ Y in boxConfig b (fun _ => l),
          f Y * (Real.exp (-rieszInteraction A s Y) * m Y)) /
          ∫ Y in boxConfig b (fun _ => l), Real.exp (-rieszInteraction A s Y) * m Y) ^ 2 *
          (Real.exp (-rieszInteraction A s X) * m X) ≤
        C * l ^ 2 * ∫ X in boxConfig b (fun _ => l), ‖gradient f X‖ ^ 2 *
          (Real.exp (-rieszInteraction A s X) * m X) := by
  obtain ⟨C, hC0, hC⟩ := periodic_bulk_cube_rect hd hs n₀ D
  refine ⟨C, hC0, fun n hn l hl b A hA hAD m hm hmpos hmrat f hf => ?_⟩
  exact hC n hn l hl b (fun _ => l) (fun _ => ⟨by linarith, le_rfl⟩) A hA hAD m hm hmpos hmrat f hf

end RieszPoincare.Providers.BulkCube
