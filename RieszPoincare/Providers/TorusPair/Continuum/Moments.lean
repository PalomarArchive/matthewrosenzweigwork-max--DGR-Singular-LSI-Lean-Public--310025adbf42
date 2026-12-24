module

public import RieszPoincare.Providers.TorusPair.Continuum.IncrementScalar
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

/-!
# Second moments `M_ij = ∫ W(k) k_i k_j/|k|² dk`, `W(k) = (|k|²)^{-p}(1−cos k₀)`

Off-diagonal moments vanish (coordinate reflections), the diagonal moments `i, j ≥ 1` agree
(swap reflections), `M₀₀` is `scalarC`, and `∑ᵢ Mᵢᵢ = ∫ W`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

/-- The weight `W(k) = (|k|²)^{-p}(1 − cos k₀)`. -/
noncomputable def Wt (n : ℕ) (p : ℝ) (k : E n) : ℝ := (‖k‖ ^ 2) ^ (-p) * (1 - Real.cos (k 0))

/-- The moment integrand `W(k) k_i k_j / |k|²`. -/
noncomputable def momI (n : ℕ) (p : ℝ) (i j : Fin (n + 1)) (k : E n) : ℝ :=
  Wt n p k * (k i * k j / ‖k‖ ^ 2)

lemma Wt_nonneg (p : ℝ) (k : E n) : 0 ≤ Wt n p k :=
  mul_nonneg (by positivity) (by linarith [Real.cos_le_one (k 0)])

lemma measurable_Wt (p : ℝ) : Measurable (Wt n p) := by
  unfold Wt
  have hk0 : Measurable fun k : E n => k 0 :=
    (EuclideanSpace.proj (0 : Fin (n + 1)) : (E n) →L[ℝ] ℝ).measurable
  exact ((measurable_norm.pow_const 2).pow_const _).mul
    (measurable_const.sub (Real.measurable_cos.comp hk0))

lemma coord_eq_inner (k : E n) (i : Fin (n + 1)) :
    k i = ⟪EuclideanSpace.single i (1 : ℝ), k⟫ := by
  simp [EuclideanSpace.inner_single_left]

lemma abs_coord_le (k : E n) (i : Fin (n + 1)) : |k i| ≤ ‖k‖ := by
  rw [coord_eq_inner]
  calc |⟪EuclideanSpace.single i (1 : ℝ), k⟫| ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ * ‖k‖ :=
        abs_real_inner_le_norm _ _
    _ = ‖k‖ := by simp

lemma integrable_momI {p : ℝ} (hW : Integrable (Wt n p)) (i j : Fin (n + 1)) :
    Integrable (momI n p i j) := by
  refine hW.mono ?_ (Eventually.of_forall fun k => ?_)
  · unfold momI
    have hki : Measurable fun k : E n => k i :=
      (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).measurable
    have hkj : Measurable fun k : E n => k j :=
      (EuclideanSpace.proj j : (E n) →L[ℝ] ℝ).measurable
    exact ((measurable_Wt p).mul ((hki.mul hkj).div (measurable_norm.pow_const 2))).aestronglyMeasurable
  · unfold momI
    rw [norm_mul, Real.norm_of_nonneg (Wt_nonneg p k)]
    refine mul_le_of_le_one_right (Wt_nonneg p k) ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul]
    rcases eq_or_ne ‖k‖ 0 with h | h
    · simp [h]
    · have hk : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖k‖ ^ 2), div_le_one (by positivity)]
      have := mul_le_mul (abs_coord_le k i) (abs_coord_le k j) (abs_nonneg _) (norm_nonneg _)
      nlinarith

/-- Integrals are invariant under linear isometries. -/
lemma integral_comp_isometry (R : (E n) ≃ₗᵢ[ℝ] (E n)) (f : (E n) → ℝ) :
    ∫ k, f (R k) = ∫ k, f k :=
  R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding f

/-- A reflection is self-adjoint. -/
lemma inner_reflection_left (K : Submodule ℝ (E n)) [K.HasOrthogonalProjection] (x y : E n) :
    ⟪K.reflection x, y⟫ = ⟪x, K.reflection y⟫ := by
  conv_lhs => rw [← K.reflection_reflection y]
  exact K.reflection.inner_map_map x (K.reflection y)

lemma reflect_coord (K : Submodule ℝ (E n)) [K.HasOrthogonalProjection] (k : E n)
    (i : Fin (n + 1)) : (K.reflection k) i = ⟪K.reflection (EuclideanSpace.single i 1), k⟫ := by
  rw [coord_eq_inner, ← inner_reflection_left]

lemma single_orth {i j : Fin (n + 1)} (h : i ≠ j) :
    ⟪EuclideanSpace.single i (1 : ℝ), (EuclideanSpace.single j (1 : ℝ) : E n)⟫ = 0 := by
  simp [EuclideanSpace.inner_single_left, h.symm]

/-- Coordinate flip `k_j ↦ −k_j`. -/
lemma flip_coord {j : Fin (n + 1)} (k : E n) (i : Fin (n + 1)) :
    ((ℝ ∙ (EuclideanSpace.single j (1 : ℝ) : E n))ᗮ.reflection k) i
      = if i = j then -k i else k i := by
  rw [reflect_coord]
  split_ifs with h
  · subst h
    rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_left, ← coord_eq_inner]
  · rw [Submodule.reflection_mem_subspace_eq_self, ← coord_eq_inner]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact single_orth (Ne.symm h)

lemma Wt_flip {j : Fin (n + 1)} (hj : j ≠ 0) (p : ℝ) (k : E n) :
    Wt n p ((ℝ ∙ (EuclideanSpace.single j (1 : ℝ) : E n))ᗮ.reflection k) = Wt n p k := by
  unfold Wt
  rw [LinearIsometryEquiv.norm_map, flip_coord, if_neg (Ne.symm hj)]

/-- Off-diagonal moments vanish. -/
theorem momI_offdiag {p : ℝ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∫ k, momI n p i j k = 0 := by
  -- reflect a nonzero index among `i, j`
  have key : ∀ a b : Fin (n + 1), a ≠ b → b ≠ 0 → ∫ k, momI n p a b k = 0 := by
    intro a b hab hb
    set R := (ℝ ∙ (EuclideanSpace.single b (1 : ℝ) : E n))ᗮ.reflection
    have h := integral_comp_isometry R (momI n p a b)
    have hneg : ∀ k, momI n p a b (R k) = -momI n p a b k := by
      intro k
      unfold momI
      rw [Wt_flip hb, LinearIsometryEquiv.norm_map, flip_coord, flip_coord, if_neg hab,
        if_pos rfl]
      ring
    simp_rw [hneg, integral_neg] at h
    linarith
  rcases eq_or_ne j 0 with hj | hj
  · have hi : i ≠ 0 := hj ▸ hij
    have : momI n p i j = momI n p j i := by funext k; unfold momI; ring_nf
    rw [this]; exact key j i (Ne.symm hij) hi
  · exact key i j hij hj

/-- Diagonal moments with indices `≥ 1` agree. -/
theorem momI_diag_eq {p : ℝ} {i j : Fin (n + 1)} (hi : i ≠ 0) (hj : j ≠ 0) :
    ∫ k, momI n p i i k = ∫ k, momI n p j j k := by
  rcases eq_or_ne i j with h | hij
  · rw [h]
  set ei : E n := EuclideanSpace.single i 1
  set ej : E n := EuclideanSpace.single j 1
  set S := (ℝ ∙ (ei - ej))ᗮ.reflection
  have hSi : S ei = ej := Submodule.reflection_sub (by simp [ei, ej])
  have hSj : S ej = ei := by rw [← hSi, Submodule.reflection_reflection]
  have hS0 : S (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left]
    simp only [ei, ej]
    rw [single_orth hi, single_orth hj, sub_zero]
  have hc : ∀ (k : E n) (l : Fin (n + 1)) (w : E n), S (EuclideanSpace.single l 1) = w →
      (S k) l = ⟪w, k⟫ := by
    intro k l w hw; rw [reflect_coord, hw]
  have h := integral_comp_isometry S (momI n p i i)
  have hpt : ∀ k, momI n p i i (S k) = momI n p j j k := by
    intro k
    unfold momI Wt
    rw [LinearIsometryEquiv.norm_map, hc k 0 _ hS0, hc k i _ hSi, ← coord_eq_inner,
      ← coord_eq_inner]
  simp_rw [hpt] at h
  exact h.symm

/-- `M₀₀` is the integral of `scalarC`. -/
lemma momI_zero_zero (p : ℝ) (k : E n) :
    momI n p 0 0 k = (‖k‖ ^ 2) ^ (-(p + 1)) * (k 0 ^ 2 * (1 - Real.cos (k 0))) := by
  unfold momI Wt
  rcases eq_or_ne k 0 with h | h
  · subst h; simp
  · have hk : 0 < ‖k‖ ^ 2 := by positivity
    rw [show -(p + 1) = -p - 1 by ring, Real.rpow_sub_one hk.ne']
    field_simp

/-- Trace: `∑ᵢ momI i i = W`. -/
lemma sum_momI_diag (p : ℝ) (k : E n) : ∑ i, momI n p i i k = Wt n p k := by
  unfold momI
  rw [← Finset.mul_sum]
  rcases eq_or_ne k 0 with h | h
  · subst h; simp [Wt]
  · have hk : 0 < ‖k‖ ^ 2 := by positivity
    rw [← Finset.sum_div]
    have : ∑ i, k i * k i = ‖k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [sq]
    rw [this, div_self hk.ne', mul_one]

end RieszPoincare.WholeTail.Kraichnan
