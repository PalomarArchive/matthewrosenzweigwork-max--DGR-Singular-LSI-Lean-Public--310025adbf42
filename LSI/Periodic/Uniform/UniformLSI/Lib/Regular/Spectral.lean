module

public import Mathlib
public import UniformLSI.Lib.Regular.Defs
public import UniformLSI.Lib.GlobalPI.KernelLap

/-!
# The spectral identity `Δ g_s = -g_{s+2}`

For `s + 2 < d`, `∫ g_s Δψ = -∫ g_{s+2} ψ` for smooth one-particle tests `ψ`. It is checked on
trigonometric polynomials through the Fourier coefficients `ĝ_s(k) = a (2π|k|)^{s-d}`, transferred
to the Fejér means `moll n g_s`, and passed to the limit `n → ∞`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ContDiff

namespace UniformLSI.Lib.Regular

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.Kernel
  UniformLSI.Lib.GlobalPI UniformLSI.Lib.UpperLap

variable {d : ℕ}

/-- `ΔU = H` tested against trigonometric polynomials. -/
def DistLapEq (U H : Torus d → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) (φ : Torus d → ℝ),
    (∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) →
      ∫ z, U z * trigLap κ c z ∂torusHaar d = ∫ z, H z * φ z ∂torusHaar d

theorem kernel_distLapEq (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (hs2 : 0 ≤ s + 2) (hsd2 : s + 2 < d) :
    DistLapEq (kernel d s a hd hs hsd ha 0) (fun z => -kernel d (s + 2) a hd hs2 hsd2 ha 0 z) := by
  intro ι _ κ cc φ hφ
  have hgi := integrable_kernel d s a hd hs hsd ha 0
  have hterm : ∀ i, cc i * ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ) *
      fc (kernel d s a hd hs hsd ha 0) (κ i) =
        -(cc i * fc (kernel d (s + 2) a hd hs2 hsd2 ha 0) (κ i)) := by
    intro i
    rw [fc_kernel, fc_kernel]
    by_cases hk : κ i = 0
    · simp only [hk, ↓reduceIte, mul_zero, neg_zero]
    · simp only [hk, ↓reduceIte]
      have hf : 1 ≤ freqSq (κ i) := one_le_freqSq hk
      have hr : 0 < 2 * Real.pi * Real.sqrt (freqSq (κ i)) := by positivity
      have e : (2 * Real.pi * Real.sqrt (freqSq (κ i))) ^ (s + 2 - (d : ℝ)) =
          (2 * Real.pi * Real.sqrt (freqSq (κ i))) ^ (s - (d : ℝ)) *
            (4 * Real.pi ^ 2 * freqSq (κ i)) := by
        rw [show s + 2 - (d : ℝ) = (s - d) + 2 by ring, Real.rpow_add hr, Real.rpow_two,
          mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        ring
      rw [e]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg]
      ring
  rw [integral_mul_trigLap hgi κ cc, Finset.sum_congr rfl fun i _ => hterm i,
    Finset.sum_neg_distrib, Complex.neg_re,
    ← integral_mul_rep (integrable_kernel d (s + 2) a hd hs2 hsd2 ha 0) hφ, ← integral_neg]
  simp only [neg_mul]

theorem covLap_moll_eq {U H : Torus d → ℝ} (hUi : Integrable U (torusHaar d))
    (hD : DistLapEq U H) (n : ℕ) (X : Config d 1) :
    covLap (fun X : Config d 1 => moll n U (X 0)) X = moll n H (X 0) := by
  obtain ⟨ι, _, κ, c, hF⟩ := isTrig_fejer (d := d) n
  rw [covLap_trig (fun i => -κ i) (fun i => c i * fc U (κ i)) (moll_rep hUi n κ c hF)]
  set x := X 0
  have hrep : ∀ s, (fejer n (s - x) : ℂ) =
      ∑ i, (c i * UnitAddTorus.mFourier (κ i) (-x)) * UnitAddTorus.mFourier (κ i) s := by
    intro s
    rw [sub_eq_add_neg]
    exact trig_translate κ c hF (-x) s
  have h := hD ι κ (fun i => c i * UnitAddTorus.mFourier (κ i) (-x)) (fun s => fejer n (s - x))
    hrep
  rw [integral_mul_trigLap hUi] at h
  rw [moll_eq]
  simp_rw [mul_comm (fejer n _)]
  rw [← h]
  unfold trigLap
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mFourier_neg_apply, freqSq_neg]
  ring

theorem integral_mul_covLap_eq {U H : Torus d → ℝ} (hUm : Measurable U)
    (hUi : Integrable U (torusHaar d)) (hHm : Measurable H) (hHi : Integrable H (torusHaar d))
    (hD : DistLapEq U H) (φ : Config d 1 → ℝ) (hφ : IsSmoothTest φ) :
    ∫ X, U (X 0) * covLap φ X ∂configHaar d 1 = ∫ X, H (X 0) * φ X ∂configHaar d 1 := by
  obtain ⟨h, hhc, hh⟩ := liftCont_covLap hφ
  obtain ⟨C, hC⟩ := Poincare.exists_bound_comp_coverRep h hhc
  have hLb : ∀ X, |covLap φ X| ≤ C := fun X => by
    rw [hh X, ← Real.norm_eq_abs]; exact hC X
  have hLm : Measurable (covLap φ) := by
    have : covLap φ = h ∘ coverRep := funext hh
    rw [this]
    exact hhc.measurable.comp Calculus.measurable_coverRep
  obtain ⟨Mφ, hMφ⟩ := exists_bound_of_isSmoothTest hφ
  have hφm := measurable_of_isSmoothTest hφ
  have hstep : ∀ n, ∫ X, moll n U (X 0) * covLap φ X ∂configHaar d 1 =
      ∫ X, moll n H (X 0) * φ X ∂configHaar d 1 := by
    intro n
    have hs := isSmoothTest_moll hUi n
    have e1 := integral_mul_covLap hs hφ
    have e2 := integral_mul_covLap hφ hs
    beta_reduce at e1 e2
    have e : ∫ X, moll n U (X 0) * covLap φ X ∂configHaar d 1 =
        ∫ X, φ X * covLap (fun X : Config d 1 => moll n U (X 0)) X ∂configHaar d 1 := by
      rw [e1, e2]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun X => ?_)
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [e]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only
    rw [covLap_moll_eq hUi hD n X, mul_comm]
  have hint : ∀ F : Torus d → ℝ, Integrable F (torusHaar d) →
      Integrable (fun X : Config d 1 => F (X 0) * covLap φ X) (configHaar d 1) := fun F hF =>
    (integrable_comp_zero hF).mul_bdd hLm.aestronglyMeasurable
      (Eventually.of_forall fun X => (Real.norm_eq_abs _).trans_le (hLb X))
  have hint' : ∀ F : Torus d → ℝ, Integrable F (torusHaar d) →
      Integrable (fun X : Config d 1 => F (X 0) * φ X) (configHaar d 1) := fun F hF =>
    (integrable_comp_zero hF).mul_bdd hφm.aestronglyMeasurable
      (Eventually.of_forall fun X => (Real.norm_eq_abs _).trans_le (hMφ X))
  have hlimit : ∀ (F : Torus d → ℝ) (G : Config d 1 → ℝ) (M : ℝ), Measurable F →
      Integrable F (torusHaar d) → Measurable G → (∀ X, |G X| ≤ M) →
      Tendsto (fun n => ∫ X, moll n F (X 0) * G X ∂configHaar d 1) atTop
        (𝓝 (∫ X, F (X 0) * G X ∂configHaar d 1)) := by
    intro F G M hFm hFi hGm hGb
    have hmi : ∀ n, Integrable (moll n F) (torusHaar d) := integrable_moll hFm hFi
    have hintG : ∀ F' : Torus d → ℝ, Integrable F' (torusHaar d) →
        Integrable (fun X : Config d 1 => F' (X 0) * G X) (configHaar d 1) := fun F' hF' =>
      (integrable_comp_zero hF').mul_bdd hGm.aestronglyMeasurable
        (Eventually.of_forall fun X => (Real.norm_eq_abs _).trans_le (hGb X))
    have h0 : Tendsto (fun n => M * ∫ x, |moll n F x - F x| ∂torusHaar d) atTop (𝓝 0) := by
      simpa using (tendsto_integral_abs_moll_sub hFm hFi).const_mul M
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    rw [← integral_sub (hintG _ (hmi n)) (hintG _ hFi)]
    have hb : Integrable (fun X : Config d 1 => |moll n F (X 0) - F (X 0)| * M)
        (configHaar d 1) :=
      (integrable_comp_zero (F := fun z => |moll n F z - F z|) ((hmi n).sub hFi).abs).mul_const M
    calc ‖∫ X, (moll n F (X 0) * G X - F (X 0) * G X) ∂configHaar d 1‖
        ≤ ∫ X, |moll n F (X 0) - F (X 0)| * M ∂configHaar d 1 := by
          refine norm_integral_le_of_norm_le hb (Eventually.of_forall fun X => ?_)
          rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hGb X) (abs_nonneg _)
      _ = M * ∫ x, |moll n F x - F x| ∂torusHaar d := by
          rw [integral_mul_const, mul_comm, integral_config_one (fun z => |moll n F z - F z|)]
  have h1 := hlimit U (covLap φ) C hUm hUi hLm hLb
  have h2 := hlimit H φ Mφ hHm hHi hφm hMφ
  simp_rw [hstep] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Spectral identity** for `s + 2 < d`. -/
theorem kernel_covLap_eq (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (hs2 : 0 ≤ s + 2) (hsd2 : s + 2 < d) (φ : Config d 1 → ℝ) (hφ : IsSmoothTest φ) :
    ∫ X, kernel d s a hd hs hsd ha 0 (X 0) * covLap φ X ∂configHaar d 1 =
      -∫ X, kernel d (s + 2) a hd hs2 hsd2 ha 0 (X 0) * φ X ∂configHaar d 1 := by
  rw [integral_mul_covLap_eq (measurable_kernel d s a hd hs hsd ha 0)
    (integrable_kernel d s a hd hs hsd ha 0)
    (measurable_kernel d (s + 2) a hd hs2 hsd2 ha 0).neg
    (integrable_kernel d (s + 2) a hd hs2 hsd2 ha 0).neg
    (kernel_distLapEq s a hd hs hsd ha hs2 hsd2) φ hφ, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun X => by
    show (-kernel d (s + 2) a hd hs2 hsd2 ha 0) (X 0) * φ X = _
    rw [Pi.neg_apply, neg_mul])

end UniformLSI.Lib.Regular

end
