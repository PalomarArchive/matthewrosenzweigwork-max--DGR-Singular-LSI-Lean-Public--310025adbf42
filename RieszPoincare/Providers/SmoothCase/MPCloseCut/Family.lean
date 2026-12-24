module

public import RieszPoincare.Providers.SmoothCase.MPCloseCut.Profile
public import RieszPoincare.Providers.SmoothCase.MidFreq.Main
public import RieszPoincare.Providers.TorusPair.TContraction
public import RieszPoincare.Providers.TorusPair.LatticeTools

@[expose] public section

set_option autoImplicit false

/-!
# Tools for `eq:close` (source §2.5, L1080–L1104)

* the linear algebra of `P_k`: `∑_a B(P_k e_a, P_k e_a) = S_{P_k} : B` (`sum_bilin_projPerp_eq`),
  and the interchange of `S ↦ S : B` with the covariance series (`hasSum_hessPair_covTerm`);
* the trigonometric pairing `(cos A - cos A')² + (sin A - sin A')² = 2(1 - cos(A - A'))`;
* lattice sums: `∑_{|k|<R} |k|^{2-d-ξ} ≤ C R^{2-ξ}` (`lowWeight_sum`) and
  `∑_{|k|≥R} |k|^{-d-ξ} ≤ C R^{-ξ}` (`highWeight_tsum_le`), both from the rescaled lattice
  bound `TorusPair.lattice_tail_bound` (and `rieszWeight_sum_le` for bounded `R`);
* fibrewise evaluation of sums over the localized index `LocIdx = HighFreq × Fin d × Bool`.
-/

open Real Finset
open scoped ContDiff RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MPCloseCut

open RieszPoincareDraft RieszPoincare.Providers.TorusPair
open RieszPoincare.Providers.SmoothCase.MiddleCore RieszPoincare.Providers.SmoothCase.MidFreq

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Linear algebra of `P_k` -/

lemma inner_projPerp_comm (k u v : E d) : ⟪projPerp k u, v⟫ = ⟪u, projPerp k v⟫ := by
  rw [projPerp_apply, projPerp_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm k u]
  ring

lemma inner_projPerp_self {k : E d} (hk : k ≠ 0) (v : E d) : ⟪k, projPerp k v⟫ = 0 := by
  have h : ‖k‖ ^ 2 ≠ 0 := by have := norm_pos_iff.mpr hk; positivity
  rw [projPerp_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    mul_comm ((‖k‖ ^ 2)⁻¹) _, mul_assoc, inv_mul_cancel₀ h, mul_one, sub_self]

lemma inner_projPerp_projPerp {k : E d} (hk : k ≠ 0) (u v : E d) :
    ⟪projPerp k u, projPerp k v⟫ = ⟪u, projPerp k v⟫ := by
  rw [projPerp_apply k u, inner_sub_left, real_inner_smul_left, inner_projPerp_self hk,
    mul_zero, sub_zero]

lemma sum_inner_mul_inner (u v : E d) :
    ∑ a, ⟪u, EuclideanSpace.single a (1 : ℝ)⟫ * ⟪v, EuclideanSpace.single a (1 : ℝ)⟫ =
      ⟪u, v⟫ := by
  conv_rhs => rw [← sum_inner_single_smul v]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_smul_right, real_inner_comm (EuclideanSpace.single a 1) v]
  ring

lemma bilin_sq_expand (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) (u : E d) :
    B u u = ∑ i, ∑ j, ⟪EuclideanSpace.single i (1 : ℝ), u⟫ *
      ⟪EuclideanSpace.single j (1 : ℝ), u⟫ *
        B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [bilin_expand_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bilin_expand_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `∑_a B(P_k e_a, P_k e_a) = S_{P_k} : B` for `k ≠ 0`. -/
lemma sum_bilin_projPerp_eq {k : E d} (hk : k ≠ 0) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) :
    ∑ a, B (projPerp k (EuclideanSpace.single a 1)) (projPerp k (EuclideanSpace.single a 1)) =
      hessPair (projPerp k) B := by
  have hexp : ∀ a : Fin d, B (projPerp k (EuclideanSpace.single a 1))
      (projPerp k (EuclideanSpace.single a 1)) =
      ∑ i, ∑ j, ⟪EuclideanSpace.single i (1 : ℝ), projPerp k (EuclideanSpace.single a 1)⟫ *
        ⟪EuclideanSpace.single j (1 : ℝ), projPerp k (EuclideanSpace.single a 1)⟫ *
          B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    fun a => bilin_sq_expand B _
  simp only [hexp]
  rw [Finset.sum_comm]
  unfold hessPair
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  calc ∑ a, ⟪EuclideanSpace.single i (1 : ℝ), projPerp k (EuclideanSpace.single a 1)⟫ *
        ⟪EuclideanSpace.single j (1 : ℝ), projPerp k (EuclideanSpace.single a 1)⟫ =
      ∑ a, ⟪projPerp k (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single a 1⟫ *
        ⟪projPerp k (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single a 1⟫ := by
        simp only [inner_projPerp_comm]
    _ = ⟪projPerp k (EuclideanSpace.single i (1 : ℝ)),
        projPerp k (EuclideanSpace.single j (1 : ℝ))⟫ := sum_inner_mul_inner _ _
    _ = _ := inner_projPerp_projPerp hk _ _

lemma hessPair_smul (c : ℝ) (S : (E d) →L[ℝ] (E d)) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) :
    hessPair (c • S) B = c * hessPair S B := by
  unfold hessPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (c • S) (EuclideanSpace.single j (1 : ℝ)) = c • S (EuclideanSpace.single j 1) from rfl,
    real_inner_smul_right]
  ring

/-- `S ↦ S : B` as an additive map. -/
noncomputable def hessPairHom (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) :
    ((E d) →L[ℝ] (E d)) →+ ℝ where
  toFun S := hessPair S B
  map_zero' := by simp [hessPair]
  map_add' S T := by
    simp only [hessPair, ContinuousLinearMap.add_apply, inner_add_right, add_mul,
      ← Finset.sum_add_distrib]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma hasSum_hessPair_covTerm (hd : 2 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) (z : E d)
    (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) :
    HasSum (fun k => hessPair (covTerm (rieszWeight d ξ) z k) B)
      (hessPair (covS (rieszWeight d ξ) z) B) := by
  obtain ⟨C, -, hC⟩ := covariance_norm hd hξ0 hξ2
  have hs : Summable (covTerm (rieszWeight d ξ) z) := (hC z).2.1.of_norm
  exact hs.hasSum.map (hessPairHom B) (continuous_hessPair B)

/-- `S_{w_k} : B = 2 w_k (1 - cos 2πk·z) ∑_a B(P_k e_a, P_k e_a)`. -/
lemma hessPair_covTerm {k : Fin d → ℤ} (hk : freqVec k ≠ 0) (w : (Fin d → ℤ) → ℝ) (z : E d)
    (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) :
    hessPair (covTerm w z k) B = 2 * w k * (1 - Real.cos (2 * π * ⟪freqVec k, z⟫)) *
      ∑ a, B (projPerp (freqVec k) (EuclideanSpace.single a 1))
        (projPerp (freqVec k) (EuclideanSpace.single a 1)) := by
  rw [covTerm, hessPair_smul, sum_bilin_projPerp_eq hk]

lemma hessPair_covTerm_zero (w : (Fin d → ℤ) → ℝ) (z : E d)
    (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) : hessPair (covTerm w z 0) B = 0 := by
  have h0 : freqVec (0 : Fin d → ℤ) = 0 := by ext; simp [freqVec]
  rw [covTerm, hessPair_smul, h0, inner_zero_left, mul_zero, Real.cos_zero, sub_self, mul_zero,
    zero_mul]

/-! ### Trigonometric pairing -/

lemma trig_pair (A A' : ℝ) :
    (trigF true A - trigF true A') ^ 2 + (trigF false A - trigF false A') ^ 2 =
      2 * (1 - Real.cos (A - A')) := by
  simp only [trigF, if_true, Bool.false_eq_true, if_false]
  rw [Real.cos_sub]
  linear_combination Real.cos_sq_add_sin_sq A + Real.cos_sq_add_sin_sq A'

lemma trig_sq_le (b : Bool) (A A' : ℝ) :
    (trigF b A - trigF b A') ^ 2 ≤ 2 * (1 - Real.cos (A - A')) := by
  have h := trig_pair A A'
  cases b
  · nlinarith [sq_nonneg (trigF true A - trigF true A')]
  · nlinarith [sq_nonneg (trigF false A - trigF false A')]

lemma trig_sq_add (A : ℝ) : trigF true A ^ 2 + trigF false A ^ 2 = 1 := by
  simp only [trigF, if_true, Bool.false_eq_true, if_false]
  exact Real.cos_sq_add_sin_sq A

lemma trigF_sq_le_one (b : Bool) (A : ℝ) : trigF b A ^ 2 ≤ 1 := by
  have h := abs_trigF_le b A
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) h

/-! ### Lattice sums -/

/-- **Low frequencies**: `∑_{k ∈ F} |k|^{-d-ξ} |k|² ≤ C R^{2-ξ}` if all `|k| < R`. -/
theorem lowWeight_sum (hd : 1 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ F : Finset (Fin d → ℤ),
      (∀ k ∈ F, ‖freqVec k‖ < R) →
      ∑ k ∈ F, rieszWeight d ξ k * ‖freqVec k‖ ^ 2 ≤ C * R ^ (2 - ξ) := by
  obtain ⟨K, hK0, hK⟩ := lattice_tail_bound hd hξ0 hξ2
  refine ⟨K * (2 ^ (2 - ξ) + (2 * √(d : ℝ)) ^ (-ξ)), by positivity, fun R hR F hF => ?_⟩
  have hR0 : 0 < R := by linarith
  set r : ℝ := R⁻¹ with hrdef
  have hr : 0 < r := inv_pos.2 hR0
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hR
  have hA : 2 * √(d : ℝ) * r ≤ 2 * √(d : ℝ) :=
    mul_le_of_le_one_right (by positivity) hr1
  have hb := hK 1 (2 * √(d : ℝ)) r one_pos hr hA F
  have hRr : R * r = 1 := mul_inv_cancel₀ hR0.ne'
  have hpow : R ^ (2 - ξ) * r ^ (-ξ) * r ^ 2 = 1 := by
    rw [hrdef, Real.inv_rpow hR0.le, Real.rpow_neg hR0.le, inv_inv, Real.rpow_sub hR0,
      Real.rpow_two, inv_pow]
    have : 0 < R ^ ξ := Real.rpow_pos_of_pos hR0 _
    field_simp
  have hterm : ∀ k ∈ F, rieszWeight d ξ k * ‖freqVec k‖ ^ 2 ≤
      R ^ (2 - ξ) * (r ^ d * majorant d ξ (r • freqVec k) *
        (if ‖r • freqVec k‖ < 1 ∨ 2 * √(d : ℝ) < ‖r • freqVec k‖ then 1 else 0)) := by
    intro k hk
    have hkR := hF k hk
    have hlt : ‖r • freqVec k‖ < 1 := by
      rw [norm_smul_freqVec hr]
      calc r * ‖freqVec k‖ < r * R := mul_lt_mul_of_pos_left hkR hr
        _ = 1 := by rw [mul_comm, hRr]
    rw [if_pos (Or.inl hlt), mul_one, rescaled_majorant hr]
    have hmin : min 1 (r ^ 2 * ‖freqVec k‖ ^ 2) = r ^ 2 * ‖freqVec k‖ ^ 2 := by
      refine min_eq_right ?_
      have h1 : r * ‖freqVec k‖ ≤ 1 := by
        rw [norm_smul_freqVec hr] at hlt; exact hlt.le
      have h0 : 0 ≤ r * ‖freqVec k‖ := by positivity
      nlinarith
    rw [hmin]
    apply le_of_eq
    unfold rieszWeight
    calc ‖freqVec k‖ ^ (-((d : ℝ) + ξ)) * ‖freqVec k‖ ^ 2 =
        (R ^ (2 - ξ) * r ^ (-ξ) * r ^ 2) * (‖freqVec k‖ ^ (-((d : ℝ) + ξ)) * ‖freqVec k‖ ^ 2) := by
          rw [hpow, one_mul]
      _ = _ := by ring
  have h2 : (1 + r) ^ (2 - ξ) ≤ 2 ^ (2 - ξ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  calc ∑ k ∈ F, rieszWeight d ξ k * ‖freqVec k‖ ^ 2 ≤
      ∑ k ∈ F, R ^ (2 - ξ) * (r ^ d * majorant d ξ (r • freqVec k) *
        (if ‖r • freqVec k‖ < 1 ∨ 2 * √(d : ℝ) < ‖r • freqVec k‖ then 1 else 0)) :=
        Finset.sum_le_sum hterm
    _ = R ^ (2 - ξ) * ∑ k ∈ F, r ^ d * majorant d ξ (r • freqVec k) *
        (if ‖r • freqVec k‖ < 1 ∨ 2 * √(d : ℝ) < ‖r • freqVec k‖ then 1 else 0) := by
        rw [Finset.mul_sum]
    _ ≤ R ^ (2 - ξ) * (K * ((1 + r) ^ (2 - ξ) + (2 * √(d : ℝ)) ^ (-ξ))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ R ^ (2 - ξ) * (K * (2 ^ (2 - ξ) + (2 * √(d : ℝ)) ^ (-ξ))) := by gcongr
    _ = _ := by ring

/-- **High frequencies**: `∑_{|k| ≥ R} |k|^{-d-ξ} ≤ C R^{-ξ}` for every `R ≥ 1`. -/
theorem highWeight_tsum_le (hd : 1 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ∑' k : HighFreq d R, rieszWeight d ξ k.1 ≤ C * R ^ (-ξ) := by
  obtain ⟨K, hK0, hK⟩ := lattice_tail_bound hd hξ0 hξ2
  obtain ⟨Wt, hW0, hW⟩ := rieszWeight_sum_le hd hξ0
  set R₀ : ℝ := 4 * √(d : ℝ)
  have hR₀ : 0 ≤ R₀ := by positivity
  refine ⟨K * (2 ^ (2 - ξ) + 2 ^ ξ) + Wt * R₀ ^ ξ, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hRξ : 0 < R ^ (-ξ) := Real.rpow_pos_of_pos hR0 _
  refine Real.tsum_le_of_sum_le (fun k => rieszWeight_nonneg ξ _) fun F => ?_
  set F' : Finset (Fin d → ℤ) := F.map (Function.Embedding.subtype _)
  have hFF : ∑ k ∈ F, rieszWeight d ξ k.1 = ∑ k ∈ F', rieszWeight d ξ k := by
    simp only [F', Finset.sum_map, Function.Embedding.subtype_apply]
  have hF' : ∀ k ∈ F', R ≤ ‖freqVec k‖ := by
    intro k hk
    simp only [F', Finset.mem_map, Function.Embedding.subtype_apply] at hk
    obtain ⟨k', -, rfl⟩ := hk
    exact k'.2
  rw [hFF]
  by_cases hRR : R₀ ≤ R
  · set r : ℝ := R⁻¹ with hrdef
    have hr : 0 < r := inv_pos.2 hR0
    have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hR
    have hRr : R * r = 1 := mul_inv_cancel₀ hR0.ne'
    have hA : 2 * √(d : ℝ) * r ≤ 1 / 2 := by
      have : 2 * √(d : ℝ) * r = (R₀ * r) / 2 := by simp only [R₀]; ring
      rw [this, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
      calc R₀ * r ≤ R * r := mul_le_mul_of_nonneg_right hRR hr.le
        _ = 1 := hRr
    have hb := hK r (1 / 2) r hr hr hA F'
    have hRrξ : R ^ (-ξ) * r ^ (-ξ) = 1 := by
      rw [hrdef, Real.inv_rpow hR0.le, mul_inv_cancel₀ hRξ.ne']
    have hterm : ∀ k ∈ F', rieszWeight d ξ k ≤ R ^ (-ξ) * (r ^ d * majorant d ξ (r • freqVec k) *
        (if ‖r • freqVec k‖ < r ∨ 1 / 2 < ‖r • freqVec k‖ then 1 else 0)) := by
      intro k hk
      have hkR := hF' k hk
      have hge : 1 ≤ r * ‖freqVec k‖ := by
        calc (1 : ℝ) = r * R := by rw [mul_comm, hRr]
          _ ≤ r * ‖freqVec k‖ := mul_le_mul_of_nonneg_left hkR hr.le
      have hgt : 1 / 2 < ‖r • freqVec k‖ := by rw [norm_smul_freqVec hr]; linarith
      rw [if_pos (Or.inr hgt), mul_one, rescaled_majorant hr]
      have hmin : min 1 (r ^ 2 * ‖freqVec k‖ ^ 2) = 1 := by
        refine min_eq_left ?_
        have : r ^ 2 * ‖freqVec k‖ ^ 2 = (r * ‖freqVec k‖) ^ 2 := by ring
        rw [this]; nlinarith
      rw [hmin, mul_one, ← mul_assoc, hRrξ, one_mul]
      rfl
    have h2 : (r + r) ^ (2 - ξ) ≤ 2 ^ (2 - ξ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have h3 : (1 / 2 : ℝ) ^ (-ξ) = 2 ^ ξ := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    calc ∑ k ∈ F', rieszWeight d ξ k ≤ ∑ k ∈ F', R ^ (-ξ) * (r ^ d * majorant d ξ (r • freqVec k) *
          (if ‖r • freqVec k‖ < r ∨ 1 / 2 < ‖r • freqVec k‖ then 1 else 0)) :=
          Finset.sum_le_sum hterm
      _ = R ^ (-ξ) * ∑ k ∈ F', r ^ d * majorant d ξ (r • freqVec k) *
          (if ‖r • freqVec k‖ < r ∨ 1 / 2 < ‖r • freqVec k‖ then 1 else 0) := by
          rw [Finset.mul_sum]
      _ ≤ R ^ (-ξ) * (K * ((r + r) ^ (2 - ξ) + (1 / 2) ^ (-ξ))) :=
          mul_le_mul_of_nonneg_left hb hRξ.le
      _ ≤ R ^ (-ξ) * (K * (2 ^ (2 - ξ) + 2 ^ ξ)) := by rw [h3]; gcongr
      _ ≤ (K * (2 ^ (2 - ξ) + 2 ^ ξ) + Wt * R₀ ^ ξ) * R ^ (-ξ) := by
          have : 0 ≤ Wt * R₀ ^ ξ * R ^ (-ξ) := by positivity
          nlinarith
  · push Not at hRR
    have hge : 1 ≤ R₀ ^ ξ * R ^ (-ξ) := by
      rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hR0 _)]
      exact Real.rpow_le_rpow hR0.le hRR.le hξ0.le
    have h1 : ∑ k ∈ F', rieszWeight d ξ k ≤ Wt * R₀ ^ ξ * R ^ (-ξ) := by
      calc ∑ k ∈ F', rieszWeight d ξ k ≤ Wt := hW F'
        _ = Wt * 1 := (mul_one Wt).symm
        _ ≤ Wt * (R₀ ^ ξ * R ^ (-ξ)) := mul_le_mul_of_nonneg_left hge hW0
        _ = Wt * R₀ ^ ξ * R ^ (-ξ) := by ring
    have : 0 ≤ K * (2 ^ (2 - ξ) + 2 ^ ξ) * R ^ (-ξ) := by positivity
    nlinarith

/-- `∑_{k ∈ HighFreq} |k|^{-d-ξ}(1 - cos 2πk·z) ≤ C |z|^ξ`. -/
lemma highCos_tsum_le {ξ : ℝ} {C : ℝ}
    (hC : ∀ (z : E d) (F : Finset (Fin d → ℤ)),
      ∑ k ∈ F, rieszWeight d ξ k * (1 - Real.cos (2 * π * ⟪freqVec k, z⟫)) ≤ C * ‖z‖ ^ ξ)
    (R : ℝ) (z : E d) :
    ∑' k : HighFreq d R, rieszWeight d ξ k.1 * (1 - Real.cos (2 * π * ⟪freqVec k.1, z⟫)) ≤
      C * ‖z‖ ^ ξ := by
  refine Real.tsum_le_of_sum_le (fun k => mul_nonneg (rieszWeight_nonneg ξ _)
    (one_sub_cos_nonneg _)) fun F => ?_
  have hFF : ∑ k ∈ F, rieszWeight d ξ k.1 * (1 - Real.cos (2 * π * ⟪freqVec k.1, z⟫)) =
      ∑ k ∈ F.map (Function.Embedding.subtype _),
        rieszWeight d ξ k * (1 - Real.cos (2 * π * ⟪freqVec k, z⟫)) := by
    simp only [Finset.sum_map, Function.Embedding.subtype_apply]
  rw [hFF]
  exact hC z _

/-! ### Sums over the localized index -/

lemma tsum_locIdx {F : Type*} [NormedAddCommGroup F] [CompleteSpace F] {R : ℝ}
    (f : LocIdx d R → F) (hf : Summable f) :
    ∑' v, f v = ∑' k : HighFreq d R, ∑ p : Fin d × Bool, f (k, p) := by
  rw [hf.tsum_prod]
  congr 1
  funext k
  exact tsum_fintype _

lemma summable_locIdx_of_le (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} {F : Type*}
    [NormedAddCommGroup F] [CompleteSpace F] (f : LocIdx d R → F) (C : ℝ)
    (hf : ∀ v, ‖f v‖ ≤ C * rieszWeight d ξ v.1.1) : Summable f :=
  Summable.of_norm_bounded ((summable_locWeight hd hξ R).mul_left C) hf

lemma tsum_locIdx_const (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {R : ℝ} (g : HighFreq d R → ℝ)
    (C : ℝ) (hg : ∀ k, |g k| ≤ C * rieszWeight d ξ k.1) :
    ∑' v : LocIdx d R, g v.1 = (2 * d) * ∑' k : HighFreq d R, g k := by
  have hs : Summable (fun v : LocIdx d R => g v.1) :=
    summable_locIdx_of_le hd hξ _ C fun v => by rw [Real.norm_eq_abs]; exact hg v.1
  rw [tsum_locIdx _ hs, ← tsum_mul_left]
  congr 1
  funext k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

end RieszPoincare.Providers.SmoothCase.MPCloseCut
