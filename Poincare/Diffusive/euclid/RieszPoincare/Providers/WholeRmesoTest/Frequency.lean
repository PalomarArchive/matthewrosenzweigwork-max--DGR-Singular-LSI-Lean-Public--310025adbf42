import RieszPoincare.Providers.WholeRmesoTest.Gradient

set_option autoImplicit false

/-!
# The frequency integral `∫_v` (input of `TestCostStep`, source L3175–L3183)

`∫_{|k| ≥ λ} |k|^{-(d+ξ)} dk = λ^{-ξ} I₁` (`integral_tailW`, scaling `k = λk'`), and a family sum
whose `(m,b)`-summed integrand is `≤ A |k|^{-(d+ξ)}` on `|k| ≥ λ` is `≤ A λ^{-ξ} I₁`
(`famSum_le`).  With `λ = K_j/r ≥ 1/r`, `λ^{-ξ} ≤ r^ξ` (`lamJ_rpow_le`).
-/

open MeasureTheory Real Filter

namespace RieszPoincare.Providers.WholeRmesoTest

open RieszPoincare.Providers.WholeRmeso RieszPoincare.Providers.WholeMain
  RieszPoincare.Providers.EuclidBulk RieszPoincare.WholeTail

variable {d : ℕ}

/-- `1_{|k| ≥ λ} |k|^{-(d+ξ)}`. -/
noncomputable def tailW (d : ℕ) (ξ lam : ℝ) (k : OneParticle d) : ℝ :=
  (Set.Ici lam).indicator (fun _ => (1 : ℝ)) ‖k‖ * ‖k‖ ^ (-((d : ℝ) + ξ))

lemma tailW_nonneg (ξ lam : ℝ) (k : OneParticle d) : 0 ≤ tailW d ξ lam k :=
  mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Real.rpow_nonneg (norm_nonneg _) _)

lemma integrable_tailW {ξ lam : ℝ} (hξ : 0 < ξ) (hlam : 0 < lam) :
    Integrable (tailW d ξ lam) := by
  set p := (d : ℝ) + ξ with hp
  have hp0 : 0 < p := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hfin : (Module.finrank ℝ (OneParticle d) : ℝ) < p := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; linarith
  have hmeas : Measurable (tailW d ξ lam) :=
    ((measurable_const.indicator measurableSet_Ici).comp measurable_norm).mul
      (measurable_norm.pow_const _)
  refine ((integrable_one_add_norm hfin).const_mul ((1 + lam⁻¹) ^ p)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (tailW_nonneg ξ lam k)]
  unfold tailW
  by_cases hk : lam ≤ ‖k‖
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 hk), one_mul]
    have hkp : 0 < ‖k‖ := hlam.trans_le hk
    have h1 : 1 + ‖k‖ ≤ (1 + lam⁻¹) * ‖k‖ := by
      have : 1 ≤ lam⁻¹ * ‖k‖ := by
        rw [← div_eq_inv_mul, le_div_iff₀ hlam]; linarith
      nlinarith
    have h2 : ((1 + lam⁻¹) * ‖k‖) ^ (-p) ≤ (1 + ‖k‖) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    rw [Real.mul_rpow (by positivity) hkp.le] at h2
    have h3 : (0 : ℝ) < (1 + lam⁻¹) ^ p := by positivity
    calc ‖k‖ ^ (-p) = (1 + lam⁻¹) ^ p * ((1 + lam⁻¹) ^ (-p) * ‖k‖ ^ (-p)) := by
          rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + lam⁻¹), ← mul_assoc,
            mul_inv_cancel₀ h3.ne', one_mul]
      _ ≤ (1 + lam⁻¹) ^ p * (1 + ‖k‖) ^ (-p) := mul_le_mul_of_nonneg_left h2 h3.le
  · rw [Set.indicator_of_notMem (by simpa using hk), zero_mul]
    positivity

lemma tailW_smul {ξ lam : ℝ} (hlam : 0 < lam) (k : OneParticle d) :
    tailW d ξ lam (lam • k) = lam ^ (-((d : ℝ) + ξ)) * tailW d ξ 1 k := by
  unfold tailW
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
  by_cases hk : 1 ≤ ‖k‖
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 (by nlinarith)), Set.indicator_of_mem (Set.mem_Ici.2 hk),
      Real.mul_rpow hlam.le (norm_nonneg _)]
    ring
  · push Not at hk
    rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici, not_le]; nlinarith),
      Set.indicator_of_notMem (by simpa using hk)]
    ring

/-- `I₁ = ∫_{|k| ≥ 1} |k|^{-(d+ξ)}`. -/
noncomputable def I1 (d : ℕ) (ξ : ℝ) : ℝ := ∫ k : OneParticle d, tailW d ξ 1 k

lemma I1_nonneg (d : ℕ) (ξ : ℝ) : 0 ≤ I1 d ξ := integral_nonneg fun k => tailW_nonneg ξ 1 k

/-- Scaling: `∫ tailW_λ = λ^{-ξ} I₁`. -/
lemma integral_tailW {ξ lam : ℝ} (hlam : 0 < lam) :
    ∫ k : OneParticle d, tailW d ξ lam k = lam ^ (-ξ) * I1 d ξ := by
  have h := MeasureTheory.Measure.integral_comp_smul (volume : Measure (OneParticle d))
    (fun k => tailW d ξ lam k) lam
  simp_rw [tailW_smul hlam] at h
  rw [integral_const_mul, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h
  have hp : (0 : ℝ) < lam ^ d := by positivity
  rw [abs_of_pos (inv_pos.mpr hp)] at h
  have e1 : lam ^ (-((d : ℝ) + ξ)) = (lam ^ d)⁻¹ * lam ^ (-ξ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hlam.le, ← Real.rpow_add hlam]; congr 1; ring
  rw [e1] at h
  unfold I1
  rw [mul_assoc] at h
  exact (mul_left_cancel₀ (inv_ne_zero hp.ne') h).symm

/-- **Family-sum bound.** -/
lemma famSum_le {lam ξ A : ℝ} (hlam : 0 < lam) (hξ : 0 < ξ) (hA : 0 ≤ A)
    {F : OneParticle d → Fin d → Bool → ℝ} (hF0 : ∀ k m b, 0 ≤ F k m b)
    (hF : ∀ k, lam ≤ ‖k‖ → ∑ m, ∑ b, F k m b ≤ A * ‖k‖ ^ (-((d : ℝ) + ξ))) :
    famSum lam F ≤ A * (lam ^ (-ξ) * I1 d ξ) := by
  unfold famSum
  rw [← integral_tailW hlam, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun k => ?_)
    ((integrable_tailW hξ hlam).const_mul A) (Eventually.of_forall fun k => ?_)
  · exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun b _ => hF0 k m b)
  · unfold tailW
    dsimp only
    by_cases hk : lam ≤ ‖k‖
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 hk), one_mul, one_mul]; exact hF k hk
    · rw [Set.indicator_of_notMem (show ‖k‖ ∉ Set.Ici lam by simpa using hk), zero_mul,
        zero_mul, mul_zero]

lemma famSum_nonneg (lam : ℝ) {F : OneParticle d → Fin d → Bool → ℝ}
    (hF0 : ∀ k m b, 0 ≤ F k m b) : 0 ≤ famSum lam F :=
  integral_nonneg fun k => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun b _ => hF0 k m b)

/-- `(K_j/r)^{-ξ} ≤ r^ξ`. -/
lemma lamJ_rpow_le (mexp j : ℕ) {ξ : ℝ} (hξ : 0 < ξ) : lamJ mexp j ^ (-ξ) ≤ side j ^ ξ := by
  have hr := side_pos j
  have h1 : (side j)⁻¹ ≤ lamJ mexp j := by
    unfold lamJ Kj
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (inv_pos.2 hr).le (one_le_pow₀ (one_le_JJ j))
  calc lamJ mexp j ^ (-ξ) ≤ ((side j)⁻¹) ^ (-ξ) :=
        Real.rpow_le_rpow_of_nonpos (inv_pos.2 hr) h1 (by linarith)
    _ = side j ^ ξ := by rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]

lemma lamJ_pos (mexp j : ℕ) : 0 < lamJ mexp j :=
  div_pos (pow_pos (JJ_pos j) _) (side_pos j)

end RieszPoincare.Providers.WholeRmesoTest
