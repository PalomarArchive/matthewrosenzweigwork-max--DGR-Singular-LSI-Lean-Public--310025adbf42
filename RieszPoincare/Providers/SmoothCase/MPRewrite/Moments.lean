module

public import RieszPoincare.Providers.SmoothCase.MidFreq.Main

@[expose] public section

set_option autoImplicit false

/-!
# Isotropy of the high-frequency weights (source §2.5, `eq:plain-covariance`, L1041–L1058)

For `R ≥ 1` the frequency set `{k ∈ ℤ^d : |k| ≥ R}` and the weights `w_k = |k|^{-d-ξ}` are
invariant under coordinate sign flips and coordinate transpositions, so the second-moment
matrix is scalar:
`∑_{|k| ≥ R} w_k k_b k_c / |k|² = δ_{bc} W / d`, `W = ∑_{|k| ≥ R} w_k`
(the infinite-sum version of `TorusPair.moment_matrix`).  Consequently, for every bilinear map
`B`, `∑_{|k| ≥ R} w_k ∑_a B(P_k e_a, P_k e_a) = a_j ∑_a B(e_a, e_a)` with
`a_j = (1 - 1/d) W` (`aJ`), as a `HasSum`.
-/

open Real Finset
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MPRewrite

open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.SmoothCase.MidFreq

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Symmetries of the high-frequency set -/

lemma norm_freqVec_flipAt (i : Fin d) (k : Fin d → ℤ) :
    ‖freqVec (flipAt i k)‖ = ‖freqVec k‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (norm_sq_freqVec_flipAt i k)

lemma norm_freqVec_swap (i j : Fin d) (k : Fin d → ℤ) :
    ‖freqVec (k ∘ Equiv.swap i j)‖ = ‖freqVec k‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (norm_sq_freqVec_swap i j k)

/-- Coordinate sign flip as a permutation of the high frequencies. -/
def flipHF (R : ℝ) (i : Fin d) : HighFreq d R ≃ HighFreq d R where
  toFun k := ⟨flipAt i k.1, by rw [norm_freqVec_flipAt]; exact k.2⟩
  invFun k := ⟨flipAt i k.1, by rw [norm_freqVec_flipAt]; exact k.2⟩
  left_inv k := Subtype.ext (flipAt_flipAt i k.1)
  right_inv k := Subtype.ext (flipAt_flipAt i k.1)

/-- Coordinate transposition as a permutation of the high frequencies. -/
def swapHF (R : ℝ) (i j : Fin d) : HighFreq d R ≃ HighFreq d R where
  toFun k := ⟨k.1 ∘ Equiv.swap i j, by rw [norm_freqVec_swap]; exact k.2⟩
  invFun k := ⟨k.1 ∘ Equiv.swap i j, by rw [norm_freqVec_swap]; exact k.2⟩
  left_inv k := Subtype.ext (swap_swap i j k.1)
  right_inv k := Subtype.ext (swap_swap i j k.1)

lemma freqVec_apply (k : Fin d → ℤ) (b : Fin d) : freqVec k b = (k b : ℝ) := by
  simp [freqVec]

lemma abs_int_le_norm_freqVec (k : Fin d → ℤ) (b : Fin d) : |(k b : ℝ)| ≤ ‖freqVec k‖ := by
  have := PiLp.norm_apply_le (freqVec k) b
  rwa [freqVec_apply, Real.norm_eq_abs] at this

lemma norm_freqVec_pos {R : ℝ} (hR : 1 ≤ R) (k : HighFreq d R) : 0 < ‖freqVec k.1‖ :=
  lt_of_lt_of_le (by linarith) k.2

/-! ### The weighted second moments -/

/-- `w_k k_b k_c / |k|²`. -/
noncomputable def momW (ξ : ℝ) (b c : Fin d) (k : Fin d → ℤ) : ℝ :=
  rieszWeight d ξ k * ((k b : ℝ) * (k c : ℝ) / ‖freqVec k‖ ^ 2)

lemma abs_mom_le (k : Fin d → ℤ) (b c : Fin d) :
    |(k b : ℝ) * (k c : ℝ) / ‖freqVec k‖ ^ 2| ≤ 1 := by
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖freqVec k‖)]
  refine div_le_one_of_le₀ ?_ (sq_nonneg _)
  rw [sq]
  exact mul_le_mul (abs_int_le_norm_freqVec k b) (abs_int_le_norm_freqVec k c) (abs_nonneg _)
    (norm_nonneg _)

lemma summable_highWeight (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (R : ℝ) :
    Summable (fun k : HighFreq d R => rieszWeight d ξ k.1) := by
  obtain ⟨W, -, hW⟩ := rieszWeight_sum_le hd hξ
  exact (summable_of_sum_le (fun k => rieszWeight_nonneg ξ k) hW).subtype _

lemma summable_momW (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (R : ℝ) (b c : Fin d) :
    Summable (fun k : HighFreq d R => momW ξ b c k.1) :=
  Summable.of_norm_bounded (summable_highWeight hd hξ R) fun k => by
    rw [Real.norm_eq_abs, momW, abs_mul, abs_of_nonneg (rieszWeight_nonneg ξ _)]
    exact mul_le_of_le_one_right (rieszWeight_nonneg ξ _) (abs_mom_le _ b c)

lemma rieszWeight_flipAt (ξ : ℝ) (i : Fin d) (k : Fin d → ℤ) :
    rieszWeight d ξ (flipAt i k) = rieszWeight d ξ k := by
  unfold rieszWeight; rw [norm_freqVec_flipAt]

lemma rieszWeight_swap (ξ : ℝ) (i j : Fin d) (k : Fin d → ℤ) :
    rieszWeight d ξ (k ∘ Equiv.swap i j) = rieszWeight d ξ k := by
  unfold rieszWeight; rw [norm_freqVec_swap]

lemma tsum_momW_offdiag (ξ R : ℝ) {b c : Fin d} (hbc : b ≠ c) :
    ∑' k : HighFreq d R, momW ξ b c k.1 = 0 := by
  have h := (flipHF R b).tsum_eq (fun k => momW ξ b c k.1)
  have h2 : ∀ k : HighFreq d R, momW ξ b c (flipHF R b k).1 = -momW ξ b c k.1 := fun k => by
    have hcb : c ≠ b := Ne.symm hbc
    simp only [flipHF, Equiv.coe_fn_mk, momW, rieszWeight_flipAt, norm_freqVec_flipAt]
    simp only [flipAt, Function.update_self, Function.update_of_ne hcb]
    push_cast
    ring
  simp only [h2, tsum_neg] at h
  linarith

lemma tsum_momW_diag_eq (ξ R : ℝ) (a b : Fin d) :
    ∑' k : HighFreq d R, momW ξ a a k.1 = ∑' k : HighFreq d R, momW ξ b b k.1 := by
  rw [← (swapHF R a b).tsum_eq]
  congr 1
  funext k
  simp only [swapHF, Equiv.coe_fn_mk, momW, rieszWeight_swap, norm_freqVec_swap,
    Function.comp_apply, Equiv.swap_apply_left]

lemma tsum_momW_diag (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 1 ≤ R) (b : Fin d) :
    ∑' k : HighFreq d R, momW ξ b b k.1 = (∑' k : HighFreq d R, rieszWeight d ξ k.1) / d := by
  have htr : ∑ a : Fin d, ∑' k : HighFreq d R, momW ξ a a k.1 =
      ∑' k : HighFreq d R, rieszWeight d ξ k.1 := by
    rw [← Summable.tsum_finsetSum (fun a _ => summable_momW hd hξ R a a)]
    congr 1
    funext k
    have hk : ‖freqVec k.1‖ ^ 2 ≠ 0 := (pow_pos (norm_freqVec_pos hR k) 2).ne'
    simp only [momW, ← mul_sum, ← sum_div]
    rw [show ∑ a, (k.1 a : ℝ) * (k.1 a : ℝ) = ‖freqVec k.1‖ ^ 2 by
      rw [norm_sq_freqVec]; simp [sq], div_self hk, mul_one]
  rw [Finset.sum_congr rfl (fun a _ => tsum_momW_diag_eq ξ R a b), sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at htr
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [eq_div_iff hd', ← htr, mul_comm]

/-- **Scalar second moments** over `|k| ≥ R`. -/
theorem hasSum_momW (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 1 ≤ R) (b c : Fin d) :
    HasSum (fun k : HighFreq d R => momW ξ b c k.1)
      (if b = c then (∑' k : HighFreq d R, rieszWeight d ξ k.1) / d else 0) := by
  have h := (summable_momW hd hξ R b c).hasSum
  split_ifs with hbc
  · subst hbc; rwa [tsum_momW_diag hd hξ hR] at h
  · rwa [tsum_momW_offdiag ξ R hbc] at h

/-! ### Projected frames -/

lemma inner_freqVec_single (k : Fin d → ℤ) (a : Fin d) :
    ⟪freqVec k, EuclideanSpace.single a (1 : ℝ)⟫ = (k a : ℝ) := by
  simp [EuclideanSpace.inner_single_right, freqVec]

lemma sum_int_smul_single (k : Fin d → ℤ) :
    ∑ a, (k a : ℝ) • EuclideanSpace.single a (1 : ℝ) = freqVec k := by
  conv_rhs => rw [← sum_inner_single_smul (freqVec k)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_comm, inner_freqVec_single]

lemma projPerp_single (k : Fin d → ℤ) (a : Fin d) :
    projPerp (freqVec k) (EuclideanSpace.single a 1) =
      EuclideanSpace.single a 1 - ((‖freqVec k‖ ^ 2)⁻¹ * (k a : ℝ)) • freqVec k := by
  rw [projPerp_apply, inner_freqVec_single]

section Bilin

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma bilin_freqVec_left (B : (E d) →L[ℝ] (E d) →L[ℝ] F) (k : Fin d → ℤ) (u : E d) :
    B (freqVec k) u = ∑ a, (k a : ℝ) • B (EuclideanSpace.single a 1) u := by
  calc B (freqVec k) u = B (∑ a, (k a : ℝ) • EuclideanSpace.single a (1 : ℝ)) u := by
        rw [sum_int_smul_single]
    _ = _ := by simp [map_sum, map_smul]

lemma bilin_freqVec_right (B : (E d) →L[ℝ] (E d) →L[ℝ] F) (k : Fin d → ℤ) (u : E d) :
    B u (freqVec k) = ∑ a, (k a : ℝ) • B u (EuclideanSpace.single a 1) := by
  calc B u (freqVec k) = B u (∑ a, (k a : ℝ) • EuclideanSpace.single a (1 : ℝ)) := by
        rw [sum_int_smul_single]
    _ = _ := by simp [map_sum, map_smul]

/-- `∑_a B(P_k e_a, P_k e_a) = ∑_a B(e_a, e_a) - |k|^{-2} B(k, k)` for `k ≠ 0`. -/
lemma sum_bilin_projPerp (B : (E d) →L[ℝ] (E d) →L[ℝ] F) (k : Fin d → ℤ)
    (hk : ‖freqVec k‖ ^ 2 ≠ 0) :
    ∑ a, B (projPerp (freqVec k) (EuclideanSpace.single a 1))
        (projPerp (freqVec k) (EuclideanSpace.single a 1)) =
      ∑ a, B (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) -
        (‖freqVec k‖ ^ 2)⁻¹ • B (freqVec k) (freqVec k) := by
  set c : ℝ := (‖freqVec k‖ ^ 2)⁻¹
  set K := freqVec k
  have hexp : ∀ a, B (projPerp K (EuclideanSpace.single a 1))
      (projPerp K (EuclideanSpace.single a 1)) =
      B (EuclideanSpace.single a 1) (EuclideanSpace.single a 1) -
        c • ((k a : ℝ) • B (EuclideanSpace.single a 1) K) -
        c • ((k a : ℝ) • B K (EuclideanSpace.single a 1)) +
        (c * c * ((k a : ℝ) * (k a : ℝ))) • B K K := fun a => by
    rw [projPerp_single]
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      smul_sub, smul_smul]
    module
  have hsq : ∑ a, ((k a : ℝ) * (k a : ℝ)) = ‖K‖ ^ 2 := by
    rw [norm_sq_freqVec]; simp [sq]
  simp only [hexp, sum_add_distrib, sum_sub_distrib, ← smul_sum, ← sum_smul,
    ← bilin_freqVec_left, ← bilin_freqVec_right, ← mul_sum, hsq]
  have hc : c * c * ‖K‖ ^ 2 = c := by
    rw [mul_assoc, show c * ‖K‖ ^ 2 = 1 from inv_mul_cancel₀ hk, mul_one]
  rw [hc]
  module

/-- `|k|^{-2} B(k,k) = ∑_{b,c} (k_b k_c/|k|²) B(e_b, e_c)`. -/
lemma bilin_freqVec_freqVec (B : (E d) →L[ℝ] (E d) →L[ℝ] F) (k : Fin d → ℤ) :
    (‖freqVec k‖ ^ 2)⁻¹ • B (freqVec k) (freqVec k) =
      ∑ b, ∑ c, ((k b : ℝ) * (k c : ℝ) / ‖freqVec k‖ ^ 2) •
        B (EuclideanSpace.single b 1) (EuclideanSpace.single c 1) := by
  rw [bilin_freqVec_left, smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [bilin_freqVec_right, smul_sum, smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- **Master isotropy identity**: for every bilinear map `B`,
`∑_{|k| ≥ R} w_k ∑_a B(P_k e_a, P_k e_a) = a_j ∑_a B(e_a, e_a)`. -/
theorem hasSum_bilin_projPerp (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (hR : 1 ≤ R)
    (B : (E d) →L[ℝ] (E d) →L[ℝ] F) :
    HasSum (fun k : HighFreq d R => rieszWeight d ξ k.1 •
        ∑ a, B (projPerp (freqVec k.1) (EuclideanSpace.single a 1))
          (projPerp (freqVec k.1) (EuclideanSpace.single a 1)))
      (aJ d ξ R • ∑ a, B (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)) := by
  set T := ∑ a, B (EuclideanSpace.single a 1) (EuclideanSpace.single a 1)
  set W := ∑' k : HighFreq d R, rieszWeight d ξ k.1
  have e : ∀ k : HighFreq d R, rieszWeight d ξ k.1 •
      ∑ a, B (projPerp (freqVec k.1) (EuclideanSpace.single a 1))
        (projPerp (freqVec k.1) (EuclideanSpace.single a 1)) =
      rieszWeight d ξ k.1 • T - ∑ b, ∑ c, momW ξ b c k.1 •
        B (EuclideanSpace.single b 1) (EuclideanSpace.single c 1) := fun k => by
    have hk : ‖freqVec k.1‖ ^ 2 ≠ 0 := (pow_pos (norm_freqVec_pos hR k) 2).ne'
    have hsum : rieszWeight d ξ k.1 • ∑ b, ∑ c, ((k.1 b : ℝ) * (k.1 c : ℝ) / ‖freqVec k.1‖ ^ 2) •
        B (EuclideanSpace.single b 1) (EuclideanSpace.single c 1) =
        ∑ b, ∑ c, momW ξ b c k.1 • B (EuclideanSpace.single b 1) (EuclideanSpace.single c 1) := by
      rw [smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_smul]
      rfl
    rw [sum_bilin_projPerp B k.1 hk, bilin_freqVec_freqVec, smul_sub, hsum]
  have hs : HasSum (fun k : HighFreq d R => rieszWeight d ξ k.1 • T - ∑ b, ∑ c, momW ξ b c k.1 •
        B (EuclideanSpace.single b 1) (EuclideanSpace.single c 1))
      (W • T - ∑ b, ∑ c, (if b = c then W / d else 0) •
        B (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)) :=
    ((summable_highWeight hd hξ R).hasSum.smul_const T).sub
    (hasSum_sum fun b _ => hasSum_sum fun c _ =>
      (hasSum_momW hd hξ hR b c).smul_const (B (EuclideanSpace.single b 1)
        (EuclideanSpace.single c 1)))
  simp only [← e] at hs
  convert hs using 1
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← smul_sum, ← sub_smul]
  unfold aJ
  congr 1
  ring

end Bilin

end RieszPoincare.Providers.SmoothCase.MPRewrite
