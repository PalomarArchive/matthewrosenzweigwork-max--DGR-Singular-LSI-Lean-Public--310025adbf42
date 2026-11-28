import RieszPoincare.Providers.WholeRmesoDrift.Fields

set_option autoImplicit false

/-!
# `eq:Rshear` / `eq:Rplain-divergence` inputs (source L3022–L3035)

* `aLoc_scale` — `∫_{|k|≥λ}|k|^{-d-ξ} = λ^{-ξ} ∫_{|k|≥1}|k|^{-d-ξ}` (scaling `k = λk'`), hence
  `0 ≤ a_λ ≤ C λ^{-ξ}` (with `λ = K_j/r`: `a_j ≤ C (r/K_j)^ξ`);
* with `|∇h| ≤ (d/4)h/r`, `|Δh| ≤ (d²+d)h/r²` (`Profile.lean`): `rshearStep`.
-/

open MeasureTheory Set Filter Topology Module
open scoped RealInnerProductSpace

namespace RieszPoincare.Providers.WholeRmesoDrift

open RieszPoincare.Providers.WholeRmeso RieszPoincare.WholeTail.Kraichnan

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin (n + 1))

lemma geW_smul {ξ lam : ℝ} (hlam : 0 < lam) (k : E n) :
    geW n ξ lam ‖lam • k‖ = lam ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) * geW n ξ 1 ‖k‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
  unfold geW
  by_cases hk : 1 ≤ ‖k‖
  · have h1 : lam * ‖k‖ ∈ Ici lam := by
      show lam ≤ lam * ‖k‖; nlinarith
    rw [indicator_of_mem h1, indicator_of_mem (show ‖k‖ ∈ Ici (1 : ℝ) from hk),
      Real.mul_rpow hlam.le (norm_nonneg _)]
  · have h1 : lam * ‖k‖ ∉ Ici lam := by
      show ¬ lam ≤ lam * ‖k‖; push_neg at hk ⊢; nlinarith
    rw [indicator_of_notMem h1, indicator_of_notMem (show ‖k‖ ∉ Ici (1 : ℝ) from hk), mul_zero]

/-- Scaling: `∫ geW_λ = λ^{-ξ} ∫ geW_1`. -/
lemma integral_geW_scale {ξ lam : ℝ} (hlam : 0 < lam) :
    ∫ k : E n, geW n ξ lam ‖k‖ = lam ^ (-ξ) * ∫ k : E n, geW n ξ 1 ‖k‖ := by
  have h := Measure.integral_comp_smul (volume : Measure (E n)) (fun k => geW n ξ lam ‖k‖) lam
  simp_rw [geW_smul hlam] at h
  rw [integral_const_mul, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h
  have hp : (0 : ℝ) < lam ^ (n + 1) := by positivity
  rw [abs_of_pos (inv_pos.mpr hp)] at h
  have e1 : lam ^ (-(((n + 1 : ℕ) : ℝ) + ξ)) = (lam ^ (n + 1))⁻¹ * lam ^ (-ξ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hlam.le, ← Real.rpow_add hlam]; congr 1; ring
  rw [e1] at h
  have := congrArg (fun t => lam ^ (n + 1) * t) h
  field_simp at this
  linarith

theorem rshearStep : RshearStep := by
  intro n hn ξ hξ0 hξ2
  set I₁ := ∫ k : E n, geW n ξ 1 ‖k‖
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun k => by
    unfold geW
    exact indicator_nonneg (fun r hr => Real.rpow_nonneg (le_trans zero_le_one hr) _) _
  have hd : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨(n : ℝ) / (n + 1) * I₁ + ((((n + 1 : ℕ) : ℝ)) ^ 2 + ((n + 1 : ℕ) : ℝ)) +
    ((n + 1 : ℕ) : ℝ), by positivity, ?_, ?_⟩
  · intro lam hlam
    refine ⟨aLoc_nonneg ξ lam, ?_⟩
    rw [aLoc_eq, integral_geW_scale hlam]
    have h1 : 0 ≤ lam ^ (-ξ) := by positivity
    have h2 : 0 ≤ ((((n + 1 : ℕ) : ℝ)) ^ 2 + ((n + 1 : ℕ) : ℝ)) + ((n + 1 : ℕ) : ℝ) := by
      positivity
    nlinarith
  · intro j c x
    have hr := side_pos j
    have hh := (profH_pos j c x).le
    refine ⟨(norm_fderiv_profH_le j c x).trans ?_, (abs_laplacian_profH_le j c x).trans ?_⟩
    · rw [mul_div_assoc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (0 : ℝ) ≤ (n : ℝ) / (n + 1) * I₁ := by positivity
      have h3 : (((n + 1 : ℕ) : ℝ)) / 4 ≤ ((n + 1 : ℕ) : ℝ) := by linarith
      nlinarith
    · rw [mul_div_assoc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (0 : ℝ) ≤ (n : ℝ) / (n + 1) * I₁ := by positivity
      linarith

end RieszPoincare.Providers.WholeRmesoDrift
