module

public import Mathlib
public import UniformLSI.Lib.Mobile.Fourier

/-!
# The image sum of the heat kernel for small times
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

/-- the translated Gaussians with the central one removed -/
def gshift (d : ℕ) (τ : ℝ) (n : Fin d → ℤ) : Eucl d → ℝ :=
  fun z => if n = 0 then 0 else gaussE d τ (z - nE n)

/-- the image sum -/
def Ssum (d : ℕ) (τ : ℝ) (z : Eucl d) : ℝ := ∑' n : Fin d → ℤ, gshift d τ n z

theorem nE_zero {d : ℕ} : nE (0 : Fin d → ℤ) = 0 := by
  ext j; simp [nE]

theorem one_le_norm_nE {d : ℕ} {n : Fin d → ℤ} (hn : n ≠ 0) : 1 ≤ ‖nE n‖ := by
  have h1 : 1 ≤ freqSq n := Lib.Kernel.one_le_freqSq hn
  rw [freqSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (nE n)]

theorem gshift_zero {d : ℕ} (τ : ℝ) : gshift d τ 0 = fun _ => 0 := by
  funext z; simp [gshift]

theorem contDiff_gshift {d : ℕ} (τ : ℝ) (n : Fin d → ℤ) : ContDiff ℝ 2 (gshift d τ n) := by
  by_cases hn : n = 0
  · subst hn; rw [gshift_zero]; exact contDiff_const
  · have h0 : gshift d τ n = fun z => gaussE d τ (z - nE n) := by
      funext z; simp [gshift, hn]
    rw [h0]
    exact ((contDiff_gaussE d τ).of_le (by norm_num)).comp (contDiff_id.sub contDiff_const)

theorem fderiv_gshift {d : ℕ} (τ : ℝ) {n : Fin d → ℤ} (hn : n ≠ 0) (z : Eucl d) :
    fderiv ℝ (gshift d τ n) z = fderiv ℝ (gaussE d τ) (z - nE n) := by
  have h0 : gshift d τ n = fun z => gaussE d τ (z - nE n) := by
    funext z; simp [gshift, hn]
  rw [h0]
  exact fderiv_translate _ ((contDiff_gaussE d τ).differentiable (by simp)) _ _

theorem fderiv2_gshift {d : ℕ} (τ : ℝ) {n : Fin d → ℤ} (hn : n ≠ 0) (z : Eucl d) :
    fderiv ℝ (fderiv ℝ (gshift d τ n)) z = fderiv ℝ (fderiv ℝ (gaussE d τ)) (z - nE n) := by
  have h1 : fderiv ℝ (gshift d τ n) = fun z => fderiv ℝ (gaussE d τ) (z - nE n) := by
    funext z; exact fderiv_gshift τ hn z
  rw [h1]
  have hd : Differentiable ℝ (fderiv ℝ (gaussE d τ)) :=
    ((contDiff_gaussE d τ).fderiv_right (m := 1) (by simp)).differentiable (by simp)
  exact fderiv_translate _ hd _ _

theorem norm_sub_nE_lower {d : ℕ} {n : Fin d → ℤ} (hn : n ≠ 0) {z : Eucl d}
    (hz : ‖z‖ < 3 / 8) : 5 / 8 ≤ ‖z - nE n‖ ∧ ‖nE n‖ / 2 ≤ ‖z - nE n‖ := by
  have h1 := one_le_norm_nE hn
  have h2 : ‖nE n‖ - ‖z‖ ≤ ‖z - nE n‖ := by
    have := norm_sub_norm_le (nE n) z
    rwa [norm_sub_rev] at this
  constructor <;> linarith

theorem gshift_bounds {d : ℕ} {K : ℝ}
    (hK : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ w : Eucl d, 5 / 8 ≤ ‖w‖ →
      gaussE d τ w ≤ K * Real.exp (-(‖w‖ ^ 2 / 8)) ∧
      ‖fderiv ℝ (gaussE d τ) w‖ ≤ K * Real.exp (-(‖w‖ ^ 2 / 8)) ∧
      ‖fderiv ℝ (fderiv ℝ (gaussE d τ)) w‖ ≤ K * Real.exp (-(‖w‖ ^ 2 / 8)))
    (hK0 : 0 ≤ K) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (n : Fin d → ℤ) {z : Eucl d}
    (hz : ‖z‖ < 3 / 8) :
    ‖gshift d τ n z‖ ≤ K * Real.exp (-(1 / 32 * lone n)) ∧
    ‖fderiv ℝ (gshift d τ n) z‖ ≤ K * Real.exp (-(1 / 32 * lone n)) ∧
    ‖fderiv ℝ (fderiv ℝ (gshift d τ n)) z‖ ≤ K * Real.exp (-(1 / 32 * lone n)) := by
  by_cases hn : n = 0
  · subst hn
    have hp : 0 ≤ K * Real.exp (-(1 / 32 * lone (0 : Fin d → ℤ))) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [gshift_zero]; simpa using hp
    · rw [gshift_zero]; simpa using hp
    · rw [gshift_zero]
      have : fderiv ℝ (fderiv ℝ (fun _ : Eucl d => (0 : ℝ))) = fun _ => 0 := by
        funext z; simp
      rw [this]
      refine le_trans (le_of_eq ?_) hp
      simp [ContinuousLinearMap.opNorm_zero]
  · obtain ⟨h5, h2⟩ := norm_sub_nE_lower hn hz
    obtain ⟨b0, b1, b2⟩ := hK τ hτ hτ1 (z - nE n) h5
    have hex : Real.exp (-(‖z - nE n‖ ^ 2 / 8)) ≤ Real.exp (-(1 / 32 * lone n)) := by
      apply Real.exp_le_exp.mpr
      have hl := lone_le_freqSq n
      rw [freqSq_eq_norm_sq] at hl
      have h3 : (‖nE n‖ / 2) ^ 2 ≤ ‖z - nE n‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      nlinarith
    have hh : K * Real.exp (-(‖z - nE n‖ ^ 2 / 8)) ≤ K * Real.exp (-(1 / 32 * lone n)) :=
      mul_le_mul_of_nonneg_left hex hK0
    have hgs : gshift d τ n z = gaussE d τ (z - nE n) := by simp [gshift, hn]
    refine ⟨?_, ?_, ?_⟩
    · rw [hgs, Real.norm_eq_abs, abs_of_nonneg (gaussE_nonneg d hτ _)]
      exact b0.trans hh
    · rw [fderiv_gshift τ hn]; exact b1.trans hh
    · rw [fderiv2_gshift τ hn]; exact b2.trans hh

theorem summable_lone_exp {d : ℕ} : Summable (fun n : Fin d → ℤ => Real.exp (-(1 / 32 * lone n))) :=
  summable_prod_exp_neg (by norm_num)

theorem hk_liftE_small (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (z : Eucl d) :
    Lib.Kernel.hk d τ (liftE d z) = gaussE d τ z + Ssum d τ z := by
  have h := hk_liftE_poisson d hτ z
  rw [← h.tsum_eq, h.summable.tsum_eq_add_tsum_ite 0]
  simp only [nE_zero, sub_zero]
  rfl

theorem Ssum_c2 (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ z : Eucl d, ‖z‖ < 3 / 8 →
      DifferentiableAt ℝ (Ssum d τ) z ∧ DifferentiableAt ℝ (fderiv ℝ (Ssum d τ)) z ∧
      ‖Ssum d τ z‖ ≤ B ∧ ‖fderiv ℝ (Ssum d τ) z‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (Ssum d τ)) z‖ ≤ B := by
  obtain ⟨K, hK0, hK⟩ := gauss_small_bound d (ρ := 5 / 8) (by norm_num)
  refine ⟨K * ∑' n : Fin d → ℤ, Real.exp (-(1 / 32 * lone n)),
    mul_nonneg hK0 (tsum_nonneg fun n => (Real.exp_pos _).le), ?_⟩
  intro τ hτ hτ1 z hz
  have hs := summable_lone_exp (d := d)
  have key := tsum_c2 (U := Metric.ball (0 : Eucl d) (3 / 8)) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (z0 := z) (by simpa using hz) (fun n => gshift d τ n)
    (fun n => K * Real.exp (-(1 / 32 * lone n))) (fun n => K * Real.exp (-(1 / 32 * lone n)))
    (fun n => K * Real.exp (-(1 / 32 * lone n))) (hs.mul_left K) (hs.mul_left K) (hs.mul_left K)
    (contDiff_gshift τ)
    (fun n w hw => (gshift_bounds hK hK0 hτ hτ1 n (by simpa using hw)).1)
    (fun n w hw => (gshift_bounds hK hK0 hτ hτ1 n (by simpa using hw)).2.1)
    (fun n w hw => (gshift_bounds hK hK0 hτ hτ1 n (by simpa using hw)).2.2) z (by simpa using hz)
  rw [tsum_mul_left] at key
  exact key

end

end UniformLSI.Lib.Mobile
