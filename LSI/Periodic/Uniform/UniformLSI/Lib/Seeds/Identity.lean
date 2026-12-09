module

public import Mathlib
public import UniformLSI.Lib.Seeds.Transfer
public import UniformLSI.Lib.GlobalPI.KernelLap

/-!
# The exact Laplacian identity for the critical kernel

For `s = d - 2` the frozen kernel `g = g_{d,s}` satisfies `Δg = -a (δ₀ - 1)` in the distributional
sense: `∫ g(X 0) Δψ = a ∫ ψ - a ψ(0)` for every smooth test `ψ` on `Config d 1`
(`kernel_lap_identity`).  The identity is checked on trigonometric polynomials through the Fourier
coefficients `ĝ(k) = a (2π|k|)^{-2}`, transferred to nonnegative smooth tests by
`lapBound_of_trigBound`, and extended to all smooth tests by adding and subtracting a constant.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ComplexOrder ContDiff

namespace UniformLSI.Lib.Seeds

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState
  UniformLSI.Lib.UpperLap UniformLSI.Lib.GlobalPI UniformLSI.Lib.ReplGap

section Identity

/-- The pairing of the critical kernel with a trigonometric symbol is `a ∫ φ - a φ(0)`. -/
theorem trig_pairing_kernel (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (hs2 : s = (d : ℝ) - 2) {ι : Type*} [Fintype ι] (κ : ι → Fin d → ℤ)
    (cc : ι → ℂ) {φ : Torus d → ℝ}
    (hφ : ∀ z, (φ z : ℂ) = ∑ i, cc i * UnitAddTorus.mFourier (κ i) z) :
    ∫ z, kernel d s a hd hs hsd ha 0 z * trigLap κ cc z ∂torusHaar d =
      a * ∫ z, φ z ∂torusHaar d - a * φ 0 := by
  have hgi := integrable_kernel d s a hd hs hsd ha 0
  have hterm : ∀ i, cc i * ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ) *
      fc (kernel d s a hd hs hsd ha 0) (κ i) =
        (a : ℂ) * (cc i * fc (fun _ => (1 : ℝ)) (κ i)) - (a : ℂ) * cc i := by
    intro i
    rw [fc_kernel, fc_one]
    by_cases hk : κ i = 0
    · simp only [hk, ↓reduceIte, mul_zero, mul_one, sub_self]
    · simp only [hk, ↓reduceIte, mul_zero, zero_sub]
      have hf : 1 ≤ freqSq (κ i) := one_le_freqSq hk
      have hr : 0 < 2 * Real.pi * Real.sqrt (freqSq (κ i)) := by positivity
      have e : (2 * Real.pi * Real.sqrt (freqSq (κ i))) ^ (s - (d : ℝ)) *
          (4 * Real.pi ^ 2 * freqSq (κ i)) = 1 := by
        rw [show s - (d : ℝ) = -2 by linarith, Real.rpow_neg hr.le, Real.rpow_two, mul_pow,
          mul_pow, Real.sq_sqrt (by linarith)]
        have : 0 < freqSq (κ i) := by linarith
        field_simp
        norm_num
      have e2 : (-(4 * Real.pi ^ 2 * freqSq (κ i))) *
          (a * (2 * Real.pi * Real.sqrt (freqSq (κ i))) ^ (s - (d : ℝ))) = -a := by
        linear_combination (-a) * e
      calc cc i * ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ) *
            ((a * (2 * Real.pi * Real.sqrt (freqSq (κ i))) ^ (s - (d : ℝ)) : ℝ) : ℂ)
          = cc i * (((-(4 * Real.pi ^ 2 * freqSq (κ i))) *
            (a * (2 * Real.pi * Real.sqrt (freqSq (κ i))) ^ (s - (d : ℝ))) : ℝ) : ℂ) := by
            simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring
        _ = -((a : ℂ) * cc i) := by rw [e2, Complex.ofReal_neg]; ring
  rw [integral_mul_trigLap hgi κ cc, Finset.sum_congr rfl fun i _ => hterm i,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Complex.sub_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    ← integral_mul_rep (integrable_const (1 : ℝ)) hφ]
  have h0 : (∑ i, cc i).re = φ 0 := by
    have h := hφ 0
    simp only [mFourier_apply_zero, mul_one] at h
    rw [← h, Complex.ofReal_re]
  rw [h0]
  simp only [one_mul]

theorem heatSmooth_zero_apply {d : ℕ} (F : Torus d → ℝ) : heatSmooth F 0 0 = F 0 := by
  have h : ¬ (0 < (((0 : ℝ≥0)) : ℝ)) := by simp
  rw [heatSmooth_of_not_pos F h]

/-- `ΔG ≤ a - a δ₀` for the critical kernel, against nonnegative smooth tests. -/
theorem lapBound_kernel (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (hs2 : s = (d : ℝ) - 2) :
    LapBound (kernel d s a hd hs hsd ha 0) 0 a a := by
  refine lapBound_of_trigBound (measurable_kernel d s a hd hs hsd ha 0)
    (integrable_kernel d s a hd hs hsd ha 0) ?_
  intro ι _ κ cc φ hφ _
  rw [trig_pairing_kernel d s a hd hs hsd ha hs2 κ cc hφ, heatSmooth_zero_apply]

theorem covLap_add_const {d : ℕ} {ψ : Config d 1 → ℝ} (hψ : IsSmoothTest ψ) (C : ℝ)
    (X : Config d 1) : covLap (fun X => ψ X + C) X = covLap ψ X := by
  have hψs : ContDiff ℝ ∞ (ψ ∘ coverProj) := hψ
  have h2 : ContDiff ℝ 2 (ψ ∘ coverProj) := hψs.of_le (by simp)
  have h : ((fun X => ψ X + C) ∘ coverProj) = (ψ ∘ coverProj) + fun _ => C := by
    funext y; simp
  unfold covLap
  rw [h, h2.contDiffAt.laplacian_add contDiffAt_const]
  simp

theorem covLap_const_sub {d : ℕ} {ψ : Config d 1 → ℝ} (hψ : IsSmoothTest ψ) (C : ℝ)
    (X : Config d 1) : covLap (fun X => C - ψ X) X = -covLap ψ X := by
  have hψs : ContDiff ℝ ∞ (ψ ∘ coverProj) := hψ
  have h2 : ContDiff ℝ 2 (ψ ∘ coverProj) := hψs.of_le (by simp)
  have h : ((fun X => C - ψ X) ∘ coverProj) = (fun _ => C) - (ψ ∘ coverProj) := by
    funext y; simp
  unfold covLap
  rw [h, contDiffAt_const.laplacian_sub h2.contDiffAt]
  simp

/-- The exact identity `Δ g = -a (δ₀ - 1)` for the kernel at `s = d - 2`, tested on any smooth
function: `∫ g Δψ = -a (ψ(0) - ∫ ψ)`. -/
theorem kernel_lap_identity (d : ℕ) (a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ (d : ℝ) - 2)
    (hsd : (d : ℝ) - 2 < d) (ha : 0 < a) (ψ : Config d 1 → ℝ) (hψ : IsSmoothTest ψ) :
    ∫ X, kernel d ((d : ℝ) - 2) a hd hs hsd ha 0 (X 0) * covLap ψ X ∂configHaar d 1 =
      -a * (ψ (fun _ => 0) - ∫ X, ψ X ∂configHaar d 1) := by
  have hL := lapBound_kernel d ((d : ℝ) - 2) a hd hs hsd ha rfl
  obtain ⟨h, hhc, hh⟩ := liftCont_of_isSmoothTest hψ
  obtain ⟨C, hC⟩ := Poincare.exists_bound_comp_coverRep h hhc
  have hbd : ∀ X, |ψ X| ≤ C := fun X => by
    rw [hh X, ← Real.norm_eq_abs]; exact hC X
  have hintψ : Integrable ψ (configHaar d 1) := (liftCont_of_isSmoothTest hψ).integrable
  have hsm1 : IsSmoothTest (fun X => ψ X + C) := by
    have hψs : ContDiff ℝ ∞ (ψ ∘ coverProj) := hψ
    exact hψs.add contDiff_const
  have hsm2 : IsSmoothTest (fun X => C - ψ X) := by
    have hψs : ContDiff ℝ ∞ (ψ ∘ coverProj) := hψ
    exact contDiff_const.sub hψs
  have hb1 := hL _ hsm1 fun X => by linarith [(abs_le.1 (hbd X)).1]
  have hb2 := hL _ hsm2 fun X => by linarith [(abs_le.1 (hbd X)).2]
  simp_rw [covLap_add_const hψ] at hb1
  simp_rw [covLap_const_sub hψ, mul_neg] at hb2
  rw [integral_neg] at hb2
  have e1 : ∫ X, (ψ X + C) ∂configHaar d 1 = ∫ X, ψ X ∂configHaar d 1 + C := by
    rw [integral_add hintψ (integrable_const C)]; simp
  have e2 : ∫ X, (C - ψ X) ∂configHaar d 1 = C - ∫ X, ψ X ∂configHaar d 1 := by
    rw [integral_sub (integrable_const C) hintψ]; simp
  have e3 : heatSmooth (fun w : Torus d => (ψ (fun _ => w) + C)) 0 0 = ψ (fun _ => 0) + C :=
    heatSmooth_zero_apply (fun w : Torus d => (ψ (fun _ => w) + C))
  have e4 : heatSmooth (fun w : Torus d => (C - ψ (fun _ => w))) 0 0 = C - ψ (fun _ => 0) :=
    heatSmooth_zero_apply (fun w : Torus d => (C - ψ (fun _ => w)))
  rw [e1, e3] at hb1
  rw [e2, e4] at hb2
  linarith

end Identity

end UniformLSI.Lib.Seeds

end
