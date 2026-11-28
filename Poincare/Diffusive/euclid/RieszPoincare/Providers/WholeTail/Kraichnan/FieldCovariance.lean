import RieszPoincare.Providers.WholeTail.Kraichnan.EnvelopeFields
import RieszPoincare.Providers.WholeTail.Kraichnan.TensorE0

/-!
# `prop:whole-tail#field-covariance-identities`: `A = ∑_w w ⊗ w = c_M φ I`

`∑_w (w(x)·u)(w(x)·v) = c_M h(x)² (u·v)` (source L2059–L2062), `φ = h²`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma inner_transv (k u : E n) (m : Fin (n + 1)) :
    ⟪transv k m, u⟫ = u m - k m / ‖k‖ ^ 2 * ⟪k, u⟫ := by
  unfold transv
  rw [inner_sub_left, inner_smul_left]
  simp only [conj_trivial]
  rw [← coord_eq_inner, real_inner_comm (EuclideanSpace.single m 1) k, ← coord_eq_inner]

lemma inner_eq_sum (a b : E n) : ⟪a, b⟫ = ∑ m, a m * b m := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- `∑_m (P_k e_m·u)(P_k e_m·v) = u·v − (k·u)(k·v)/|k|²` for `k ≠ 0`. -/
lemma sum_transv (k u v : E n) (hk : k ≠ 0) :
    ∑ m, ⟪transv k m, u⟫ * ⟪transv k m, v⟫ = ⟪u, v⟫ - ⟪k, u⟫ * ⟪k, v⟫ / ‖k‖ ^ 2 := by
  have hk2 : 0 < ‖k‖ ^ 2 := by have := norm_pos_iff.mpr hk; positivity
  simp_rw [inner_transv]
  have h1 : ∑ m, u m * v m = ⟪u, v⟫ := (inner_eq_sum u v).symm
  have h2 : ∑ m, k m * v m = ⟪k, v⟫ := (inner_eq_sum k v).symm
  have h3 : ∑ m, k m * u m = ⟪k, u⟫ := (inner_eq_sum k u).symm
  have h4 : ∑ m, k m * k m = ‖k‖ ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  have e : ∀ m, (u m - k m / ‖k‖ ^ 2 * ⟪k, u⟫) * (v m - k m / ‖k‖ ^ 2 * ⟪k, v⟫)
      = u m * v m - (⟪k, u⟫ / ‖k‖ ^ 2) * (k m * v m) - (⟪k, v⟫ / ‖k‖ ^ 2) * (k m * u m)
        + (⟪k, u⟫ * ⟪k, v⟫ / (‖k‖ ^ 2) ^ 2) * (k m * k m) := by intro m; ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3, h4]
  field_simp
  ring

lemma sum_trig_sq (t : ℝ) : ∑ c : Bool, trig c t * trig c t = 1 := by
  simp [trig, ← sq, Real.cos_sq_add_sin_sq]

lemma covA_pointwise {ξ M : ℝ} (h : (E n) → ℝ) (x u v k : E n) :
    annInd M ‖k‖ * ∑ m, ∑ c, ⟪envField n ξ h k m c x, u⟫ * ⟪envField n ξ h k m c x, v⟫
      = h x ^ 2 * (⟪u, v⟫ * annW n ξ M ‖k‖
          - ∑ i, ∑ j, (u i * v j) * radMom n (annW n ξ M) i j k) := by
  by_cases hk : ‖k‖ ∈ Icc 1 M
  · have hk0 : k ≠ 0 := fun h0 => by simp [h0] at hk; linarith [hk.1]
    have hkp : 0 < ‖k‖ := norm_pos_iff.mpr hk0
    simp only [annInd, annW, indicator_of_mem hk, one_mul, radMom]
    have hpt : ∀ m c, ⟪envField n ξ h k m c x, u⟫ * ⟪envField n ξ h k m c x, v⟫
        = (‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * h x ^ 2) * (trig c ⟪k, x⟫ * trig c ⟪k, x⟫)
          * (⟪transv k m, u⟫ * ⟪transv k m, v⟫) := by
      intro m c
      unfold envField
      rw [inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      have e : (‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ) / 2)) ^ 2 = ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hkp.le]; congr 1; push_cast; ring
      rw [← e]; ring
    set a := ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * h x ^ 2
    have hL : ∑ m, ∑ c, ⟪envField n ξ h k m c x, u⟫ * ⟪envField n ξ h k m c x, v⟫
        = a * (⟪u, v⟫ - ⟪k, u⟫ * ⟪k, v⟫ / ‖k‖ ^ 2) := by
      simp_rw [hpt, Fintype.sum_bool]
      have e : ∀ m, a * (trig true ⟪k, x⟫ * trig true ⟪k, x⟫) * (⟪transv k m, u⟫ * ⟪transv k m, v⟫)
          + a * (trig false ⟪k, x⟫ * trig false ⟪k, x⟫) * (⟪transv k m, u⟫ * ⟪transv k m, v⟫)
          = a * (⟪transv k m, u⟫ * ⟪transv k m, v⟫) := by
        intro m
        have := sum_trig_sq ⟪k, x⟫
        rw [Fintype.sum_bool] at this
        linear_combination (a * (⟪transv k m, u⟫ * ⟪transv k m, v⟫)) * this
      simp_rw [e, ← Finset.mul_sum, sum_transv k u v hk0]
    have hR : ∑ i, ∑ j, (u i * v j) *
          (‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * (k i * k j / ‖k‖ ^ 2))
        = ‖k‖ ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * (⟪k, u⟫ * ⟪k, v⟫ / ‖k‖ ^ 2) := by
      rw [inner_mul_inner_eq, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hL, hR]
    ring
  · simp [annInd, annW, indicator_of_notMem hk, radMom]

/-- **`prop:whole-tail#field-covariance-identities` (covariance part)**:
`∑_w (w(x)·u)(w(x)·v) = c_M h(x)² (u·v)`, i.e. `A(x) = c_M φ(x) I` with `φ = h²`. -/
theorem fieldCovarianceA {ξ : ℝ} (hξ : 0 ≤ ξ) (M : ℝ) (h : (E n) → ℝ) (x u v : E n) :
    wSum n M (fun k m c => ⟪envField n ξ h k m c x, u⟫ * ⟪envField n ξ h k m c x, v⟫)
      = cM n ξ M * h x ^ 2 * ⟪u, v⟫ := by
  unfold wSum
  simp_rw [covA_pointwise]
  have hI := integrable_annW (n := n) hξ M
  have hsumI : Integrable (fun k : E n => ∑ i, ∑ j, (u i * v j) * radMom n (annW n ξ M) i j k) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_radMom hI i j).const_mul _
  rw [integral_const_mul, integral_sub (hI.const_mul _) hsumI, integral_const_mul,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_radMom hI i j).const_mul _]
  have hdiag : ∀ i, ∫ k, ∑ j, (u i * v j) * radMom n (annW n ξ M) i j k
      = (u i * v i) * ((∫ k : E n, annW n ξ M ‖k‖) / (n + 1)) := by
    intro i
    rw [integral_finsetSum _ fun j _ => (integrable_radMom hI i j).const_mul _,
      Finset.sum_eq_single i]
    · rw [integral_const_mul, radMom_eq hI (annW_zero ξ M), if_pos rfl]
    · intro j _ hj; rw [integral_const_mul, radMom_eq hI (annW_zero ξ M), if_neg (Ne.symm hj),
        mul_zero]
    · intro h'; exact absurd (Finset.mem_univ i) h'
  simp_rw [hdiag]
  rw [← Finset.sum_mul, ← inner_eq_sum, cM]
  field_simp
  ring

end RieszPoincare.WholeTail.Kraichnan
