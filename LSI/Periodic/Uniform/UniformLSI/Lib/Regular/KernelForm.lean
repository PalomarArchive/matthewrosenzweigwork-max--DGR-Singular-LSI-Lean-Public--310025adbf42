module

public import Mathlib
public import UniformLSI.Lib.Regular.KernelBound
public import UniformLSI.Lib.Regular.Spectral
public import UniformLSI.Lib.Regular.Translate

/-!
# The source/form bound (4.1) for the shifted kernel in the regular range

* `s < d - 2`: `θ = 1`, `A = 0`, from `Δ g_s = -g_{s+2}` and `g_s ≤ g_{s+2} + C`;
* Coulomb exponents `(d, s) ∈ {(2,0), (3,1), (4,2)}`: `θ = 0`, from `g ≤ K₁ S^{1-m} + K₂` and the
  weighted form bound for `S^{-(m-1)}` (`m = 3/2` for `d ≤ 3`, `m = 2` for `d = 4`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace UniformLSI.Lib.Regular

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.Kernel
  UniformLSI.Lib.GlobalPI UniformLSI.Lib.UpperLap

variable {d : ℕ}

theorem ae_config_ne_zero (hd : 1 ≤ d) : ∀ᵐ X ∂configHaar d 1, X 0 ≠ 0 := by
  have hmp := measurePreserving_funUnique (torusHaar d) (Fin 1)
  exact hmp.quasiMeasurePreserving.ae (ae_ne_zero (d := d) hd)

theorem integrable_kernel_mul_bdd {F : Torus d → ℝ} (hF : Integrable F (torusHaar d))
    {G : Config d 1 → ℝ} (hG : BddMeas G) :
    Integrable (fun X : Config d 1 => F (X 0) * G X) (configHaar d 1) := by
  obtain ⟨hGm, C, hC⟩ := hG
  exact (integrable_comp_zero hF).mul_bdd hGm.aestronglyMeasurable
    (Eventually.of_forall fun X => (Real.norm_eq_abs _).trans_le (hC X))

theorem regular_le (d : ℕ) (s : ℝ) (hreg : RegularRange d s) : s ≤ (d : ℝ) - 2 := by
  rcases hreg with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.le
  all_goals norm_num

theorem kernel_source_form (d : ℕ) (hd : 2 ≤ d) (s a : ℝ) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (hreg : RegularRange d s) :
    ∃ c M A θ C₀ : ℝ, 0 ≤ M ∧ 0 ≤ A ∧ 0 ≤ θ ∧ 0 ≤ C₀ ∧
      (∀ x, 0 ≤ kernel d s a hd hs hsd ha 0 x + c) ∧
      (∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
        ∫ X, (kernel d s a hd hs hsd ha 0 (X 0) + c) * covLap φ X ∂configHaar d 1 ≤
          M * ∫ X, φ X ∂configHaar d 1) ∧
      SourceForm (fun x => kernel d s a hd hs hsd ha 0 x + c) M A θ C₀ := by
  have hsd' := regular_le d s hreg
  obtain ⟨c, hc0, hc⟩ := exists_kernel_lower d s a hd hs hsd ha
  obtain ⟨M', hM'⟩ := kernel_lap_le d s a hd hs hsd' ha c
  have hμ : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
      ∫ X, (kernel d s a hd hs hsd ha 0 (X 0) + c) * covLap φ X ∂configHaar d 1 ≤
        max M' 0 * ∫ X, φ X ∂configHaar d 1 := fun φ hφ hφ0 =>
    (hM' φ hφ hφ0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_nonneg hφ0))
  have hcx : ∀ x, 0 ≤ kernel d s a hd hs hsd ha 0 x + c := fun x => by
    have := hc 0 x; linarith
  have hgi := integrable_kernel d s a hd hs hsd ha 0
  have hd1 : 1 ≤ d := by omega
  rcases hreg with hlt | hcoul
  · -- `s < d - 2`
    have hs2 : 0 ≤ s + 2 := by linarith
    have hsd2 : s + 2 < d := by linarith
    obtain ⟨C, hC0, hC⟩ := riesz_kernel_step s a hd hs hsd ha hs2 hsd2
    refine ⟨c, max M' 0, 0, 1, C + c, le_max_right _ _, le_rfl, zero_le_one, by positivity,
      hcx, hμ, fun u hu => ?_⟩
    have hu2 := isSmoothTest_sq hu
    have bu2 : BddMeas (fun X => u X ^ 2) :=
      (BddMeas.of_liftCont (liftCont_of_isSmoothTest hu)).pow 2
    have bL : BddMeas (covLap (fun X => u X ^ 2)) := BddMeas.of_liftCont (liftCont_covLap hu2)
    have hg2i := integrable_kernel d (s + 2) a hd hs2 hsd2 ha 0
    have hspec := kernel_covLap_eq s a hd hs hsd ha hs2 hsd2 (fun X => u X ^ 2) hu2
    have hL0 : ∫ X, covLap (fun X => u X ^ 2) X ∂configHaar d 1 = 0 :=
      integral_covLap_eq_zero hu2
    have I1 := integrable_kernel_mul_bdd hgi bu2
    have I2 := integrable_kernel_mul_bdd hg2i bu2
    have I3 := integrable_kernel_mul_bdd hgi bL
    have e1 : ∫ X, (kernel d s a hd hs hsd ha 0 (X 0) + c) * u X ^ 2 ∂configHaar d 1 =
        ∫ X, kernel d s a hd hs hsd ha 0 (X 0) * u X ^ 2 ∂configHaar d 1 +
          c * ∫ X, u X ^ 2 ∂configHaar d 1 := by
      rw [← integral_const_mul, ← integral_add I1 (bu2.integrable.const_mul c)]
      exact integral_congr_ae (Eventually.of_forall fun X => by simp only; ring)
    have e2 : ∫ X, (kernel d s a hd hs hsd ha 0 (X 0) + c) * covLap (fun X => u X ^ 2) X
        ∂configHaar d 1 = -∫ X, kernel d (s + 2) a hd hs2 hsd2 ha 0 (X 0) * u X ^ 2
          ∂configHaar d 1 := by
      rw [← hspec]
      have : ∫ X, (kernel d s a hd hs hsd ha 0 (X 0) + c) * covLap (fun X => u X ^ 2) X
          ∂configHaar d 1 = ∫ X, kernel d s a hd hs hsd ha 0 (X 0) *
            covLap (fun X => u X ^ 2) X ∂configHaar d 1 +
            c * ∫ X, covLap (fun X => u X ^ 2) X ∂configHaar d 1 := by
        rw [← integral_const_mul, ← integral_add I3 (bL.integrable.const_mul c)]
        exact integral_congr_ae (Eventually.of_forall fun X => by simp only; ring)
      rw [this, hL0, mul_zero, add_zero]
    have h3 : ∫ X, kernel d s a hd hs hsd ha 0 (X 0) * u X ^ 2 ∂configHaar d 1 ≤
        ∫ X, kernel d (s + 2) a hd hs2 hsd2 ha 0 (X 0) * u X ^ 2 ∂configHaar d 1 +
          C * ∫ X, u X ^ 2 ∂configHaar d 1 := by
      rw [← integral_const_mul, ← integral_add I2 (bu2.integrable.const_mul C)]
      refine integral_mono I1 (I2.add (bu2.integrable.const_mul C)) fun X => ?_
      simp only
      have := mul_le_mul_of_nonneg_right (hC (X 0)) (sq_nonneg (u X))
      linarith
    have hQ : 0 ≤ ∫ X, u X ^ 2 ∂configHaar d 1 := integral_nonneg fun _ => sq_nonneg _
    have hMQ : 0 ≤ max M' 0 * ∫ X, u X ^ 2 ∂configHaar d 1 :=
      mul_nonneg (le_max_right _ _) hQ
    rw [e1, e2]
    nlinarith
  · -- Coulomb exponents
    have hcoul' : s = (d : ℝ) - 2 := by
      rcases hcoul with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    obtain ⟨m, hm1, hmd, hmq, hmqd⟩ : ∃ m : ℝ, 1 < m ∧ (d : ℝ) / 2 ≤ m ∧ m - 1 ≤ 1 ∧
        2 * (m - 1) < d := by
      rcases hcoul with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨3 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨3 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    obtain ⟨K1, K2, hK1, hK2, hK⟩ := coulomb_kernel_bound s a hd hs hsd ha hcoul' hm1 hmd
    obtain ⟨A', C', hA', hC', hW⟩ := weight_form (d := d) (p := m - 1) (by linarith) hmq hmqd
    refine ⟨c, max M' 0, K1 * A', 0, K1 * C' + K2 + c, le_max_right _ _, mul_nonneg hK1 hA',
      le_rfl, by positivity, hcx, hμ, fun u hu => ?_⟩
    obtain ⟨hWi, hWle⟩ := hW u hu
    have bu2 : BddMeas (fun X => u X ^ 2) :=
      (BddMeas.of_liftCont (liftCont_of_isSmoothTest hu)).pow 2
    have I1 : Integrable (fun X : Config d 1 =>
        (kernel d s a hd hs hsd ha 0 (X 0) + c) * u X ^ 2) (configHaar d 1) :=
      integrable_kernel_mul_bdd (hgi.add (integrable_const c)) bu2
    have I2 : Integrable (fun X : Config d 1 =>
        K1 * (u X ^ 2 * sDist (X 0) ^ (-(m - 1))) + (K2 + c) * u X ^ 2) (configHaar d 1) :=
      (hWi.const_mul K1).add (bu2.integrable.const_mul _)
    have hmono : ∫ X, (kernel d s a hd hs hsd ha 0 (X 0) + c) * u X ^ 2 ∂configHaar d 1 ≤
        ∫ X, (K1 * (u X ^ 2 * sDist (X 0) ^ (-(m - 1))) + (K2 + c) * u X ^ 2)
          ∂configHaar d 1 := by
      refine integral_mono_ae I1 I2 ?_
      filter_upwards [ae_config_ne_zero hd1] with X hX
      have h := hK (X 0) hX
      rw [show (1 : ℝ) - m = -(m - 1) by ring] at h
      have := mul_le_mul_of_nonneg_right (add_le_add_right h c) (sq_nonneg (u X))
      nlinarith
    rw [integral_add (hWi.const_mul K1) (bu2.integrable.const_mul _), integral_const_mul,
      integral_const_mul] at hmono
    have hQ : 0 ≤ ∫ X, u X ^ 2 ∂configHaar d 1 := integral_nonneg fun _ => sq_nonneg _
    have h2 := mul_le_mul_of_nonneg_left hWle hK1
    show _ ≤ K1 * A' * _ + 0 * _ + (K1 * C' + K2 + c) * _
    nlinarith

end UniformLSI.Lib.Regular

end
