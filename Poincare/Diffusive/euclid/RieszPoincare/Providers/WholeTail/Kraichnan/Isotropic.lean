import RieszPoincare.Providers.WholeTail.Kraichnan.Moments

/-!
# Isotropic second moments for radial weights

For an integrable radial weight `W(k) = f(|k|)` on `ℝ^d`, `d = n+1`:
`∫ W(k) k_i k_j/|k|² dk = δ_ij · (1/d) ∫ W`.
(Coordinate-flip and swap reflections, and the trace identity.)
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- Radial-weight moment integrand `f(|k|) k_i k_j/|k|²`. -/
noncomputable def radMom (n : ℕ) (f : ℝ → ℝ) (i j : Fin (n + 1)) (k : E n) : ℝ :=
  f ‖k‖ * (k i * k j / ‖k‖ ^ 2)

lemma integrable_radMom {f : ℝ → ℝ} (hf : Integrable (fun k : E n => f ‖k‖))
    (i j : Fin (n + 1)) : Integrable (radMom n f i j) := by
  refine hf.mono ?_ (Eventually.of_forall fun k => ?_)
  · unfold radMom
    have hki : Measurable fun k : E n => k i :=
      (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).measurable
    have hkj : Measurable fun k : E n => k j :=
      (EuclideanSpace.proj j : (E n) →L[ℝ] ℝ).measurable
    exact hf.aestronglyMeasurable.mul
      ((hki.mul hkj).div (measurable_norm.pow_const 2)).aestronglyMeasurable
  · unfold radMom
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul]
    rcases eq_or_ne ‖k‖ 0 with h | h
    · simp [h]
    · have hk : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖k‖ ^ 2), div_le_one (by positivity)]
      have := mul_le_mul (abs_coord_le k i) (abs_coord_le k j) (abs_nonneg _) (norm_nonneg _)
      nlinarith

theorem radMom_offdiag (f : ℝ → ℝ) {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∫ k, radMom n f i j k = 0 := by
  set R := (ℝ ∙ (EuclideanSpace.single j (1 : ℝ) : E n))ᗮ.reflection
  have h := integral_comp_isometry R (radMom n f i j)
  have hneg : ∀ k, radMom n f i j (R k) = -radMom n f i j k := by
    intro k
    unfold radMom
    rw [LinearIsometryEquiv.norm_map, flip_coord, flip_coord, if_neg hij, if_pos rfl]
    ring
  simp_rw [hneg, integral_neg] at h
  linarith

theorem radMom_diag_eq (f : ℝ → ℝ) (i j : Fin (n + 1)) :
    ∫ k, radMom n f i i k = ∫ k, radMom n f j j k := by
  rcases eq_or_ne i j with h | hij
  · rw [h]
  set ei : E n := EuclideanSpace.single i 1
  set ej : E n := EuclideanSpace.single j 1
  set S := (ℝ ∙ (ei - ej))ᗮ.reflection
  have hSi : S ei = ej := Submodule.reflection_sub (by simp [ei, ej])
  have h := integral_comp_isometry S (radMom n f i i)
  have hpt : ∀ k, radMom n f i i (S k) = radMom n f j j k := by
    intro k
    unfold radMom
    rw [LinearIsometryEquiv.norm_map, reflect_coord, hSi, ← coord_eq_inner]
  simp_rw [hpt] at h
  exact h.symm

lemma sum_radMom_diag (f : ℝ → ℝ) (hf0 : f 0 = 0) (k : E n) :
    ∑ i, radMom n f i i k = f ‖k‖ := by
  unfold radMom
  rw [← Finset.mul_sum]
  rcases eq_or_ne k 0 with h | h
  · subst h; simp [hf0]
  · have hk : 0 < ‖k‖ ^ 2 := by positivity
    rw [← Finset.sum_div]
    have : ∑ i, k i * k i = ‖k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [sq]
    rw [this, div_self hk.ne', mul_one]

/-- `∫ f(|k|) k_i k_j/|k|² = δ_ij (1/d) ∫ f(|k|)`. -/
theorem radMom_eq {f : ℝ → ℝ} (hf : Integrable (fun k : E n => f ‖k‖)) (hf0 : f 0 = 0)
    (i j : Fin (n + 1)) :
    ∫ k, radMom n f i j k = if i = j then (∫ k : E n, f ‖k‖) / (n + 1) else 0 := by
  split_ifs with h
  · subst h
    have htr := integral_finsetSum (μ := volume) (Finset.univ : Finset (Fin (n + 1)))
      fun l _ => integrable_radMom hf l l
    simp_rw [sum_radMom_diag f hf0] at htr
    simp_rw [radMom_diag_eq f _ i] at htr
    rw [htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    push_cast; ring
  · exact radMom_offdiag f h

end RieszPoincare.WholeTail.Kraichnan
