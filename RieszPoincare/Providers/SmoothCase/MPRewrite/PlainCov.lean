module

public import RieszPoincare.Providers.SmoothCase.MPRewrite.Family
public import RieszPoincare.Providers.TorusPair.LatticeTools

@[expose] public section

set_option autoImplicit false

/-!
# `eq:plain-covariance` (`PlainCovarianceStmt`, source §2.5, L1041–L1058)

The three closed forms are `hasSum_inner_sq`, `hasSum_selfTransport`, `hasSum_divTransport`
(`MPRewrite/Family.lean`).  The size bound `0 ≤ a_j ≤ C R^{-ξ}` follows from the lattice tail
bound `∑_{|k| ≥ R} |k|^{-d-ξ} ≤ C R^{-ξ}` (`highWeight_tail`), obtained from the rescaled
lattice sums of `TorusPair.lattice_tail_bound` with `r = 1/R`, `A = 1/2` (for `R ≥ 4√d`) and
from the total bound `TorusPair.rieszWeight_sum_le` (for `1 ≤ R < 4√d`).
-/

open Real Finset
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.Providers.SmoothCase.MPRewrite

open RieszPoincare.Providers.TorusPair RieszPoincare.Providers.SmoothCase.MiddleCore
open RieszPoincare.Providers.SmoothCase.MidFreq RieszPoincare.Providers.TorusKernel
open RieszPoincareDraft RieszPoincare.Providers.TorusIBP

variable {d : ℕ}

/-- **Lattice tail**: `∑_{|k| ≥ R} |k|^{-d-ξ} ≤ C R^{-ξ}` for every `R ≥ 1`. -/
theorem highWeight_tail (hd : 1 ≤ d) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ2 : ξ < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ∑' k : HighFreq d R, rieszWeight d ξ k.1 ≤ C * R ^ (-ξ) := by
  obtain ⟨K, hK0, hK⟩ := lattice_tail_bound hd hξ0 hξ2
  obtain ⟨W, hW0, hW⟩ := rieszWeight_sum_le hd hξ0
  set R₀ : ℝ := 4 * √(d : ℝ)
  have hR₀ : 0 ≤ R₀ := by positivity
  refine ⟨8 * K + W * R₀ ^ ξ, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hRξ : 0 < R ^ (-ξ) := Real.rpow_pos_of_pos hR0 _
  refine Real.tsum_le_of_sum_le (fun k => rieszWeight_nonneg ξ _) fun F => ?_
  set F' : Finset (Fin d → ℤ) := F.map (Function.Embedding.subtype _)
  have hFF : ∑ k ∈ F, rieszWeight d ξ k.1 = ∑ k ∈ F', rieszWeight d ξ k := by
    simp only [F', Finset.sum_map, Function.Embedding.subtype_apply]
  rw [hFF]
  by_cases hRR : R₀ ≤ R
  · -- rescaled lattice tail with `r = 1/R`, `a = 1`, `A = 1/2`
    set r : ℝ := R⁻¹
    have hr : 0 < r := inv_pos.2 hR0
    have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hR
    have hA : 2 * √(d : ℝ) * r ≤ 1 / 2 := by
      have : 2 * √(d : ℝ) * r = (R₀ / R) / 2 := by simp only [R₀, r]; field_simp; ring
      rw [this, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_one hR0).2 hRR
    have hb := hK 1 (1 / 2) r one_pos hr hA F'
    have hterm : ∀ k ∈ F', r ^ d * majorant d ξ (r • freqVec k) *
        (if ‖r • freqVec k‖ < 1 ∨ 1 / 2 < ‖r • freqVec k‖ then 1 else 0) =
        R ^ ξ * rieszWeight d ξ k := fun k hk => by
      have hkR : R ≤ ‖freqVec k‖ := by
        simp only [F', Finset.mem_map, Function.Embedding.subtype_apply] at hk
        obtain ⟨k', -, rfl⟩ := hk
        exact k'.2
      have hrk : 1 ≤ r * ‖freqVec k‖ := by
        rw [show (1 : ℝ) = r * R by simp only [r]; field_simp]
        exact mul_le_mul_of_nonneg_left hkR hr.le
      have hmin : min 1 (r ^ 2 * ‖freqVec k‖ ^ 2) = 1 := by
        refine min_eq_left ?_
        rw [← mul_pow]
        exact one_le_pow₀ hrk
      have hind : (if ‖r • freqVec k‖ < 1 ∨ 1 / 2 < ‖r • freqVec k‖ then (1 : ℝ) else 0) = 1 := by
        rw [if_pos]
        right
        rw [norm_smul_freqVec hr]
        linarith
      rw [rescaled_majorant hr, hmin, hind, mul_one, mul_one, rieszWeight]
      congr 1
      simp only [r]
      rw [Real.inv_rpow hR0.le, Real.rpow_neg hR0.le, inv_inv]
    rw [Finset.sum_congr rfl hterm, ← mul_sum] at hb
    have h1 : (1 + r) ^ (2 - ξ) ≤ 4 := by
      calc (1 + r) ^ (2 - ξ) ≤ 2 ^ (2 - ξ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    have h2 : (1 / 2 : ℝ) ^ (-ξ) ≤ 4 := by
      rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
      calc (2 : ℝ) ^ ξ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hξ2.le
        _ = 4 := by norm_num
    have hb' : R ^ ξ * ∑ k ∈ F', rieszWeight d ξ k ≤ 8 * K := by
      refine hb.trans ?_
      nlinarith
    have hRR' : R ^ ξ * R ^ (-ξ) = 1 := by
      rw [← Real.rpow_add hR0, add_neg_cancel, Real.rpow_zero]
    have hS : ∑ k ∈ F', rieszWeight d ξ k ≤ 8 * K * R ^ (-ξ) := by
      calc ∑ k ∈ F', rieszWeight d ξ k
          = (R ^ ξ * ∑ k ∈ F', rieszWeight d ξ k) * R ^ (-ξ) := by
            rw [mul_comm (R ^ ξ), mul_assoc, hRR', mul_one]
        _ ≤ 8 * K * R ^ (-ξ) := mul_le_mul_of_nonneg_right hb' hRξ.le
    have : 0 ≤ W * R₀ ^ ξ * R ^ (-ξ) := by positivity
    nlinarith
  · -- bounded range `1 ≤ R < 4√d`
    rw [not_le] at hRR
    have hge : 1 ≤ R₀ ^ ξ * R ^ (-ξ) := by
      rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hR0 _)]
      exact Real.rpow_le_rpow hR0.le hRR.le hξ0.le
    have h1 : ∑ k ∈ F', rieszWeight d ξ k ≤ W * R₀ ^ ξ * R ^ (-ξ) := by
      calc ∑ k ∈ F', rieszWeight d ξ k ≤ W := hW F'
        _ = W * 1 := (mul_one W).symm
        _ ≤ W * (R₀ ^ ξ * R ^ (-ξ)) := mul_le_mul_of_nonneg_left hge hW0
        _ = W * R₀ ^ ξ * R ^ (-ξ) := by ring
    have : 0 ≤ 8 * K * R ^ (-ξ) := by positivity
    nlinarith

lemma aJ_nonneg (hd : 1 ≤ d) (ξ R : ℝ) : 0 ≤ aJ d ξ R := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hdR
  exact mul_nonneg hc (tsum_nonneg fun k => rieszWeight_nonneg ξ _)

/-- **`eq:plain-covariance`** (L1041–L1058) for the localized family. -/
theorem plainCovariance : PlainCovarianceStmt := by
  intro d hd ξ hξ hξ2
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C, hC0, hC⟩ := highWeight_tail hd1 hξ hξ2
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hc0 : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hdR
  refine ⟨(1 - 1 / (d : ℝ)) * C, mul_nonneg hc0 hC0, fun j c R hR =>
    ⟨aJ_nonneg hd1 ξ R, ?_, fun z => ⟨fun e => hasSum_inner_sq hd1 hξ hR j c z e,
      hasSum_selfTransport hd1 hξ hR j c z, hasSum_divTransport hd1 hξ hR j c z⟩⟩⟩
  unfold aJ
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC R hR) hc0

end RieszPoincare.Providers.SmoothCase.MPRewrite
