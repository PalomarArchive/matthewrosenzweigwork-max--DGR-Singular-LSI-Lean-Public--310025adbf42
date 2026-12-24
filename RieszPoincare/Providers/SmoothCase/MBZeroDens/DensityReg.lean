module

public import RieszPoincare.Providers.SmoothCase.MBZeroDens.WeakGrad

@[expose] public section

set_option autoImplicit false

/-!
# `eq:macrobnd#density-regularity` (source L722–L733)

A probability `μ` on `𝕋^d` with `∑_{ℓ≠0} |ℓ|^{2-p} |μ̂(ℓ)|² < ∞` (`p = d - s ∈ (0, 2)`) has a
density `ρ ∈ L²`; `G = ∇(g * ρ) ∈ L²` with `‖G‖₂² ≤ C ∑_{ℓ≠0} |ℓ|^{2-p} |ρ̂(ℓ)|²`; and
`ρ |G| ∈ L¹`.  The constant is `C = 4π² a² ((2π)^{s-d})²`, from `ĝ(ℓ) = a (2π|ℓ|)^{s-d}`
(`eq:periodic-kernel`, `Ann.gHat_eq`), `|ℓ| ≥ 1` and `p > 0`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff ComplexConjugate RealInnerProductSpace

namespace RieszPoincare.Providers.SmoothCase.MBZeroDens

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.SmoothCase.MacroBnd RieszPoincare.Providers.TorusPair UnitAddTorus

variable {d : ℕ}

lemma one_le_norm_freqVec {ℓ : Fin d → ℤ} (hℓ : ℓ ≠ 0) : 1 ≤ ‖freqVec ℓ‖ := by
  have h1 := RieszPoincare.Providers.PeriodicBulk.sum_sq_ge_one ℓ hℓ
  have h2 := norm_sq_freqVec ℓ
  have h3 := norm_nonneg (freqVec ℓ)
  nlinarith

/-- **`eq:macrobnd#density-regularity`** (L722–L733). -/
theorem densityRegularity : DensityRegularityStmt := by
  intro d hd s a hs hsd ha
  set Kc : ℝ := 4 * Real.pi ^ 2 * a ^ 2 * ((2 * Real.pi) ^ (s - d)) ^ 2 with hKc
  refine ⟨Kc, fun μ hμ => ?_⟩
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set c : (Fin d → ℤ) → ℂ := measFourier μ.toMeasure with hcdef
  set N : (Fin d → ℤ) → ℝ := fun ℓ => ‖freqVec ℓ‖ with hNdef
  set r : (Fin d → ℤ) → ℝ := fun ℓ =>
    if ℓ = 0 then 0 else ‖freqVec ℓ‖ ^ (2 - ((d : ℝ) - s)) * ‖c ℓ‖ ^ 2 with hrdef
  have hr0 : ∀ ℓ, 0 ≤ r ℓ := fun ℓ => by
    simp only [r]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have hSob_eq : hSob d s μ = ∑' ℓ, ENNReal.ofReal (r ℓ) := by
    unfold hSob
    congr 1; funext ℓ
    simp only [r]; split_ifs <;> first | rfl | simp
  have hrs : Summable r := by
    have h := ENNReal.summable_toReal (hSob_eq ▸ hμ)
    simpa only [ENNReal.toReal_ofReal (hr0 _)] using h
  have hrsum : (hSob d s μ).toReal = ∑' ℓ, r ℓ := by
    rw [hSob_eq, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hr0 _)]
  have hp2 : 0 ≤ 2 - ((d : ℝ) - s) := by linarith
  -- `μ̂ ∈ ℓ²`
  have hcs : Summable fun ℓ => ‖c ℓ‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun ℓ => ?_)
      (hrs.add (hasSum_ite_eq (0 : Fin d → ℤ) (1 : ℝ)).summable)
    by_cases hℓ : ℓ = 0
    · subst hℓ
      simp only [r, if_true]
      have := norm_measFourier_le μ 0
      nlinarith [norm_nonneg (c 0)]
    · simp only [r, if_neg hℓ, add_zero]
      have h1 := Real.one_le_rpow (one_le_norm_freqVec hℓ) hp2
      nlinarith [sq_nonneg ‖c ℓ‖]
  obtain ⟨f, hfm, hf2, hfc⟩ := exists_memLp_of_coeff c hcs
  obtain ⟨ρ, hρ, hρ2⟩ := isDensity_of_coeff μ hfm hf2 hfc
  have hρc : ∀ ℓ, mFourierCoeff (fun x => (ρ x : ℂ)) ℓ = c ℓ := mFourierCoeff_of_isDensity hρ
  -- the gradient coefficients
  set γ : (Fin d → ℤ) → ℝ := gam d s a with hγ
  set e : Fin d → (Fin d → ℤ) → ℂ := fun j ℓ =>
    2 * Real.pi * Complex.I * (ℓ j : ℂ) * (γ ℓ : ℂ) * c ℓ with hedef
  set T : (Fin d → ℤ) → ℝ := fun ℓ => 4 * Real.pi ^ 2 * N ℓ ^ 2 * γ ℓ ^ 2 * ‖c ℓ‖ ^ 2 with hTdef
  have he_norm : ∀ j ℓ, ‖e j ℓ‖ ^ 2 = 4 * Real.pi ^ 2 * (ℓ j : ℝ) ^ 2 * γ ℓ ^ 2 * ‖c ℓ‖ ^ 2 := by
    intro j ℓ
    have h : ‖e j ℓ‖ = 2 * Real.pi * |(ℓ j : ℝ)| * |γ ℓ| * ‖c ℓ‖ := by
      simp only [e, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_intCast,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      norm_num
    rw [h, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hsumj : ∀ ℓ, ∑ j, ‖e j ℓ‖ ^ 2 = T ℓ := by
    intro ℓ
    simp only [he_norm, T, N]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, norm_sq_freqVec ℓ]
  have hT : ∀ ℓ, T ℓ ≤ Kc * r ℓ := by
    intro ℓ
    by_cases hℓ : ℓ = 0
    · simp [T, γ, gam, hℓ, r]
    · have hN1 : 1 ≤ N ℓ := one_le_norm_freqVec hℓ
      have hN0 : 0 < N ℓ := by linarith
      set A : ℝ := (2 * Real.pi) ^ (s - d)
      set P : ℝ := N ℓ ^ (s - d)
      have hP0 : 0 ≤ P := Real.rpow_nonneg hN0.le _
      have hP1 : P ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
      have hγe : γ ℓ = a * (A * P) := by
        simp only [γ, gam, if_neg hℓ, A, P, N]
        rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
      have hre : r ℓ = N ℓ ^ 2 * P * ‖c ℓ‖ ^ 2 := by
        simp only [r, if_neg hℓ, P, N]
        rw [show 2 - ((d : ℝ) - s) = 2 + (s - d) by ring,
          Real.rpow_add (norm_pos_iff.2 ?_), Real.rpow_two]
        intro h0
        exact (lt_irrefl (0 : ℝ)) (by
          have := one_le_norm_freqVec hℓ; rw [h0, norm_zero] at this; linarith)
      have k1 : T ℓ = (4 * Real.pi ^ 2 * a ^ 2 * A ^ 2 * N ℓ ^ 2 * ‖c ℓ‖ ^ 2) * P ^ 2 := by
        simp only [T, hγe]; ring
      have k2 : Kc * r ℓ = (4 * Real.pi ^ 2 * a ^ 2 * A ^ 2 * N ℓ ^ 2 * ‖c ℓ‖ ^ 2) * P := by
        rw [hre]; simp only [Kc, A]; ring
      rw [k1, k2]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have he_summ : ∀ j, Summable fun ℓ => ‖e j ℓ‖ ^ 2 := by
    intro j
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun ℓ => ?_) (hrs.mul_left Kc)
    refine le_trans ?_ (hT ℓ)
    rw [← hsumj ℓ]
    exact Finset.single_le_sum (f := fun j => ‖e j ℓ‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  choose h hm h2 hcoef using fun j => exists_memLp_of_coeff (e j) (he_summ j)
  have hcoef' : ∀ j ℓ, mFourierCoeff (h j) ℓ = 2 * Real.pi * Complex.I * (ℓ j : ℂ) *
      (gam d s a ℓ : ℂ) * mFourierCoeff (fun x => (ρ x : ℂ)) ℓ := by
    intro j ℓ; rw [hcoef, hρc]
  have hW := hasWeakGrad_of_coeff hd hs hsd ha hρ.1 hρ2 hm h2 hcoef'
  obtain ⟨hG2, hGle⟩ := memLp_fieldOf hm h2
  refine ⟨ρ, hρ, hρ2, fieldOf h, hG2, hW, ?_, ?_⟩
  · -- the `L²` bound
    have hHS : HasSum (fun ℓ => ∑ j, ‖e j ℓ‖ ^ 2) (∑ j, ∫ x, ‖h j x‖ ^ 2) :=
      hasSum_sum fun j _ => by
        have := hasSum_norm_sq (h2 j)
        simpa only [hcoef] using this
    simp only [hsumj] at hHS
    have hle := hasSum_le hT hHS (hrs.hasSum.mul_left Kc)
    rw [hrsum]
    exact hGle.trans hle
  · have := hρ2.integrable_mul (p := 2) (q := 2) hG2.norm
    exact this

end RieszPoincare.Providers.SmoothCase.MBZeroDens
