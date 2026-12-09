module

public import Mathlib
public import UniformLSI.Lib.Mobile.SmallGauss

/-!
# The remainder `hk - 1 - gaussE` and its derivative bounds on the two time ranges
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

/-- The time-`τ` remainder of the heat kernel after removing the constant and the Euclidean
Gaussian. -/
def Rfun (d : ℕ) (τ : ℝ) (z : Eucl d) : ℝ :=
  Lib.Kernel.hk d τ (liftE d z) - 1 - gaussE d τ z

theorem Rfun_small (d : ℕ) {τ : ℝ} (hτ : 0 < τ) : Rfun d τ = fun z => Ssum d τ z - 1 := by
  funext z
  unfold Rfun
  rw [hk_liftE_small d hτ z]
  ring

theorem Rfun_big (d : ℕ) {τ : ℝ} (hτ : 1 ≤ τ) : Rfun d τ = fun z => Pfour d τ z - gaussE d τ z := by
  funext z
  unfold Rfun
  rw [hk_liftE_fourier d hτ z]
  ring

theorem Rfun_small_c2 (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ z : Eucl d, ‖z‖ < 3 / 8 →
      DifferentiableAt ℝ (Rfun d τ) z ∧ DifferentiableAt ℝ (fderiv ℝ (Rfun d τ)) z ∧
      ‖Rfun d τ z‖ ≤ B ∧ ‖fderiv ℝ (Rfun d τ) z‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (Rfun d τ)) z‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := Ssum_c2 d
  refine ⟨B + 1, by linarith, fun τ hτ hτ1 z hz => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hB τ hτ hτ1 z hz
  have hf : fderiv ℝ (Rfun d τ) = fderiv ℝ (Ssum d τ) := by
    rw [Rfun_small d hτ]
    funext w
    exact fderiv_sub_const _
  rw [hf]
  refine ⟨?_, h2, ?_, h4.trans (by linarith), h5.trans (by linarith)⟩
  · rw [Rfun_small d hτ]; exact h1.sub_const 1
  · rw [Rfun_small d hτ]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_one]
    linarith

theorem Rfun_big_c2 (d : ℕ) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ z : Eucl d, ‖z‖ ≤ 1 →
      DifferentiableAt ℝ (Rfun d τ) z ∧ DifferentiableAt ℝ (fderiv ℝ (Rfun d τ)) z ∧
      ‖Rfun d τ z‖ ≤ Cf * Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) +
        (4 * Real.pi) ^ (-((d : ℝ) / 2)) * τ ^ (-((d : ℝ) / 2)) ∧
      ‖fderiv ℝ (Rfun d τ) z‖ ≤ Cf * Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) +
        (4 * Real.pi) ^ (-((d : ℝ) / 2)) * τ ^ (-((d : ℝ) / 2)) ∧
      ‖fderiv ℝ (fderiv ℝ (Rfun d τ)) z‖ ≤ Cf * Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) +
        (4 * Real.pi) ^ (-((d : ℝ) / 2)) * τ ^ (-((d : ℝ) / 2)) := by
  set S0 := ∑' k, mfour (d := d) 0 k
  set S1 := ∑' k, mfour (d := d) 1 k
  set S2 := ∑' k, mfour (d := d) 2 k
  have hS0 : 0 ≤ S0 := tsum_nonneg (mfour_nonneg 0)
  have hS1 : 0 ≤ S1 := tsum_nonneg (mfour_nonneg 1)
  have hS2 : 0 ≤ S2 := tsum_nonneg (mfour_nonneg 2)
  refine ⟨S0 + S1 + S2, by positivity, fun τ hτ z hz => ?_⟩
  have hτ0 : 0 < τ := by linarith
  obtain ⟨p1, p2, p3, p4, p5⟩ := Pfour_c2 d hτ z
  obtain ⟨g1, g2, g3⟩ := gauss_large_bound d hτ hz
  have hE : 0 < Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) := Real.exp_pos _
  have hγ : ContDiff ℝ ∞ (gaussE d τ) := contDiff_gaussE d τ
  have hγd : Differentiable ℝ (gaussE d τ) := hγ.differentiable (by simp)
  have hγd1 : Differentiable ℝ (fderiv ℝ (gaussE d τ)) :=
    (hγ.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hPd : ∀ w, DifferentiableAt ℝ (Pfour d τ) w := fun w => (Pfour_c2 d hτ w).1
  have hPd1 : ∀ w, DifferentiableAt ℝ (fderiv ℝ (Pfour d τ)) w := fun w => (Pfour_c2 d hτ w).2.1
  have hf1 : fderiv ℝ (Rfun d τ) = fun w => fderiv ℝ (Pfour d τ) w - fderiv ℝ (gaussE d τ) w := by
    rw [Rfun_big d hτ]
    funext w
    exact fderiv_sub (hPd w) (hγd w)
  have hf2 : fderiv ℝ (fderiv ℝ (Rfun d τ)) z =
      fderiv ℝ (fderiv ℝ (Pfour d τ)) z - fderiv ℝ (fderiv ℝ (gaussE d τ)) z := by
    rw [hf1]
    exact fderiv_sub (hPd1 z) (hγd1 z)
  have hCf0 : Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * S0 ≤
      (S0 + S1 + S2) * Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) := by nlinarith
  have hCf1 : Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * S1 ≤
      (S0 + S1 + S2) * Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) := by nlinarith
  have hCf2 : Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * S2 ≤
      (S0 + S1 + S2) * Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Rfun_big d hτ]; exact (hPd z).sub (hγd z)
  · rw [hf1]; exact (hPd1 z).sub (hγd1 z)
  · rw [Rfun_big d hτ]
    refine (norm_sub_le _ _).trans ?_
    have : ‖gaussE d τ z‖ = gaussE d τ z := by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussE_nonneg d hτ0 z)]
    show ‖Pfour d τ z‖ + ‖gaussE d τ z‖ ≤ _
    linarith
  · rw [hf1]
    refine (norm_sub_le _ _).trans ?_
    linarith
  · rw [hf2]
    refine (norm_sub_le (fderiv ℝ (fderiv ℝ (Pfour d τ)) z)
      (fderiv ℝ (fderiv ℝ (gaussE d τ)) z)).trans ?_
    linarith

end

end UniformLSI.Lib.Mobile
