module

public import RieszPoincare.Providers.TorusPair.CovarianceNorm
public import RieszPoincare.Providers.TorusPair.Continuum.IncrementTensorForm

@[expose] public section

/-!
# The continuum covariance `Q` (`lem:pair#Q-integral-formula`, `lem:pair#Q-structure`, L448–L466)

`Q(x) = 2 ∫_{ℝ^d} |p|^{-d-ξ} (1 - cos 2π p·x) P_p dp`, written as the bilinear form
`contQform d ξ x u v = ⟨u, Q(x) v⟩`.  Route deviation (recorded): instead of rotation covariance
and `div Q = 0`, the closed form is obtained from the copied continuum computation
`RieszPoincare.WholeTail.Kraichnan.incrementTensorForm` by the change of variables `k = 2π p`;
homogeneity `Q(x) = |x|^ξ Q(x̂)` is then a corollary of the closed form.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.TorusPair

variable {d : ℕ}

/-- The integrand `|p|^{-d-ξ}(1 - cos 2πp·x)⟨u, P_p v⟩`. -/
noncomputable def contIntegrand (d : ℕ) (ξ : ℝ) (x u v p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖p‖ ^ (-((d : ℝ) + ξ)) * (1 - Real.cos (2 * π * ⟪p, x⟫)) * (⟪u, v⟫ - ⟪p, u⟫ * ⟪p, v⟫ / ‖p‖ ^ 2)

/-- The continuum covariance as a bilinear form: `⟨u, Q(x) v⟩`. -/
noncomputable def contQform (d : ℕ) (ξ : ℝ) (x u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * ∫ p, contIntegrand d ξ x u v p

/-- The structure constant `c = 2 (2π)^ξ c_ξ`. -/
noncomputable def qConst (d : ℕ) (ξ : ℝ) : ℝ :=
  2 * (2 * π) ^ ξ * RieszPoincare.WholeTail.Kraichnan.cxi (d - 1) ξ

lemma contIntegrand_eq {n : ℕ} (ξ : ℝ) (x u v p : EuclideanSpace ℝ (Fin (n + 1))) :
    contIntegrand (n + 1) ξ x u v p = (2 * π) ^ (((n + 1 : ℕ) : ℝ) + ξ) *
      RieszPoincare.WholeTail.Kraichnan.incrIntegrand n ξ x u v ((2 * π) • p) := by
  unfold contIntegrand RieszPoincare.WholeTail.Kraichnan.incrIntegrand
  have h2π : (0 : ℝ) < 2 * π := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2π, Real.mul_rpow h2π.le (norm_nonneg _),
    inner_smul_left, inner_smul_left, inner_smul_left, mul_pow]
  simp only [conj_trivial]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hpn : ‖p‖ ^ 2 ≠ 0 := by positivity
  have hc : (2 * π) ^ (((n + 1 : ℕ) : ℝ) + ξ) * (2 * π) ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) = 1 := by
    rw [← Real.rpow_add h2π]; simp
  have h4 : (2 * π) ^ 2 ≠ 0 := by positivity
  field_simp
  rw [mul_assoc _ ((2 * π) ^ (((n + 1 : ℕ) : ℝ) + ξ)), hc, mul_one]

/-- Closed form, `d = n + 1`. -/
theorem contQform_closed {n : ℕ} (hn : 1 ≤ n) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (contIntegrand (n + 1) ξ x u v) ∧
    contQform (n + 1) ξ x u v = qConst (n + 1) ξ * ‖x‖ ^ ξ *
      (⟪u, v⟫ - ξ / (((n + 1 : ℕ) : ℝ) + ξ - 1) * (⟪x, u⟫ / ‖x‖) * (⟪x, v⟫ / ‖x‖)) := by
  obtain ⟨hi, hI⟩ := RieszPoincare.WholeTail.Kraichnan.incrementTensorForm hn hξ0 hξ2 hx u v
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hfun : contIntegrand (n + 1) ξ x u v = fun p => (2 * π) ^ (((n + 1 : ℕ) : ℝ) + ξ) *
      RieszPoincare.WholeTail.Kraichnan.incrIntegrand n ξ x u v ((2 * π) • p) :=
    funext (contIntegrand_eq ξ x u v)
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact (hi.comp_smul h2π.ne').const_mul _
  · unfold contQform
    rw [hfun, integral_const_mul, Measure.integral_comp_smul, hI, finrank_euclideanSpace,
      Fintype.card_fin, smul_eq_mul, qConst]
    simp only [Nat.add_sub_cancel]
    rw [abs_of_pos (by positivity)]
    have : (2 * π) ^ (((n + 1 : ℕ) : ℝ) + ξ) * ((2 * π) ^ (n + 1))⁻¹ = (2 * π) ^ ξ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg h2π.le, ← Real.rpow_add h2π]; congr 1; ring
    rw [← this]
    ring

lemma exists_succ_of_two_le (hd : 2 ≤ d) : ∃ n, 1 ≤ n ∧ d = n + 1 := ⟨d - 1, by omega, by omega⟩

/-- **lem:pair#Q-structure.**  For `d ≥ 2`, `0 < ξ < 2` there is `c > 0` (namely `qConst d ξ`,
depending only on `d, ξ`) with `Q(x) = c|x|^ξ (I - ξ/(d+ξ-1) x̂⊗x̂)` for `x ≠ 0`, as bilinear
forms. -/
theorem Q_structure (hd : 2 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    0 < qConst d ξ ∧ ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → ∀ u v,
      contQform d ξ x u v = qConst d ξ * ‖x‖ ^ ξ *
        (⟪u, v⟫ - ξ / ((d : ℝ) + ξ - 1) * (⟪x, u⟫ / ‖x‖) * (⟪x, v⟫ / ‖x‖)) := by
  obtain ⟨n, hn, rfl⟩ := exists_succ_of_two_le hd
  refine ⟨?_, fun x hx u v => (contQform_closed hn hξ0 hξ2 hx u v).2⟩
  unfold qConst
  have := RieszPoincare.WholeTail.Kraichnan.cxi_pos hn hξ0 hξ2
  simp only [Nat.add_sub_cancel]
  positivity

/-- **lem:pair#Q-integral-formula.**  For `d ≥ 2`, `0 < ξ < 2`: the integral defining `Q(x)`
converges for every `x` (every `u, v`); its homogeneous extension satisfies
`Q(x) = |x|^ξ Q(x̂)` (the same integral with phase `p·x`); and `P_p p = 0` for `p ≠ 0`. -/
theorem Q_integral_formula (hd : 2 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    (∀ x u v : EuclideanSpace ℝ (Fin d), Integrable (contIntegrand d ξ x u v)) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → ∀ u v,
      contQform d ξ x u v = ‖x‖ ^ ξ * contQform d ξ (‖x‖⁻¹ • x) u v) ∧
    (∀ p : EuclideanSpace ℝ (Fin d), p ≠ 0 → projPerp p p = 0) := by
  refine ⟨fun x u v => ?_, fun x hx u v => ?_, fun p hp => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · have : contIntegrand d ξ 0 u v = fun _ => 0 := funext fun p => by simp [contIntegrand]
      rw [this]; exact integrable_zero _ _ _
    · obtain ⟨n, hn, rfl⟩ := exists_succ_of_two_le hd
      exact (contQform_closed hn hξ0 hξ2 hx u v).1
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hx1 : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxn, inv_mul_cancel₀ hxn.ne']
    have hx0 : ‖x‖⁻¹ • x ≠ 0 := by rw [← norm_ne_zero_iff, hx1]; exact one_ne_zero
    obtain ⟨-, hQ⟩ := Q_structure hd hξ0 hξ2
    rw [hQ x hx, hQ _ hx0, hx1, Real.one_rpow, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, div_one]
    field_simp
  · rw [projPerp_apply, real_inner_self_eq_norm_sq]
    have : ‖p‖ ^ 2 ≠ 0 := by positivity
    rw [inv_mul_cancel₀ this, one_smul, sub_self]

end RieszPoincare.Providers.TorusPair
