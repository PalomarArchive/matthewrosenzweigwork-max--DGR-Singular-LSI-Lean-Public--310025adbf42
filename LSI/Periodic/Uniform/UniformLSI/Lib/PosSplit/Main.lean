module

public import Mathlib
public import UniformLSI.Lib.PosSplit.LongKernel
public import UniformLSI.Lib.PosSplit.LongSmooth
public import UniformLSI.Lib.PosSplit.ShortProfile
public import UniformLSI.Lib.PosSplit.ShortConv

/-!
# `lem:common-positive-split`: public statements

Namespace `UniformLSI.Lib.PosSplit`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.PosSplit

open UniformLSI UniformLSI.Lib.SmallStrength UniformLSI.Lib.Kernel

noncomputable section

/-- regularity package of `S_{R,ε}`: exactly the hypotheses `small_strength` needs of `v = b·S_{R,ε}`
(measurable, nonnegative, even, integrable), plus conservation of mass. -/
theorem shortKernel_regular (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (_hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (p : ℕ) (hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R) (ε : ℝ≥0) :
    Measurable (shortKernel d s a p R ε) ∧ (∀ x, 0 ≤ shortKernel d s a p R ε x) ∧
      (∀ x, shortKernel d s a p R ε (-x) = shortKernel d s a p R ε x) ∧
      Integrable (shortKernel d s a p R ε) (torusHaar d) ∧
      ∫ x, shortKernel d s a p R ε x ∂torusHaar d = shortMass d s a p R := by
  have h := integrable_integral_shortKernel (a := a) (by omega) hsd hp hR ε
  refine ⟨measurable_shortKernel s a p R ε, shortKernel_nonneg ha hsd p R ε,
    shortKernel_neg s a p R ε, h.1, ?_⟩
  rw [h.2, shortMass, (integrable_integral_shortKernel (a := a) (by omega) hsd hp hR 0).2]

/-- (2.3) -/
theorem short_mass (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (_hs : 0 ≤ s) (hsd : s < d) (_ha : 0 < a)
    (p : ℕ) (hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (MpIntegrand d s p) (Set.Ioi 0) ∧
      shortMass d s a p R = Mp d s a p * R ^ ((d : ℝ) - s) :=
  ⟨integrableOn_MpIntegrand hsd hp, shortMass_eq (by omega) hsd hp hR⟩

/-- `K_R = g - S_R + M_R` off the collision point. -/
theorem longKernel_eq (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (p : ℕ) (hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R) (x : Torus d) (hx : x ≠ 0) :
    longKernel d s a p R x =
      kernel d s a hd hs hsd ha 0 x - shortKernel d s a p R 0 x + shortMass d s a p R :=
  longKernel_eq_off_zero hd hs hsd ha hp hR x hx

/-- smoothness, mean zero, Fourier nonnegativity of `K_R`. -/
theorem longKernel_regular (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (_hs : 0 ≤ s) (hsd : s < d)
    (ha : 0 < a) (p : ℕ) (_hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R) :
    IsSmoothTorus (longKernel d s a p R) ∧
      ∫ x, longKernel d s a p R x ∂torusHaar d = 0 ∧
      ∀ k : Fin d → ℤ, ∃ c : ℝ, 0 ≤ c ∧
        UnitAddTorus.mFourierCoeff (fun x => (longKernel d s a p R x : ℂ)) k = (c : ℂ) := by
  refine ⟨isSmooth_longKernel a ha hsd p hR (by omega), integral_longKernel s a hsd p R, fun k => ?_⟩
  rw [longKernel_fourierCoeff s a hsd p R k]
  by_cases hk : k = 0
  · exact ⟨0, le_rfl, by simp [hk]⟩
  · exact ⟨longCoeff d s a p R k, longCoeff_nonneg ha hsd p R k, by simp [hk]⟩

/-- (2.4) -/
theorem long_bounds (d : ℕ) (s a : ℝ) (_hd : 2 ≤ d) (_hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (p : ℕ) (_hp : ((d : ℝ) - s) / 2 < p) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ ∀ R : ℝ, 0 < R → R ≤ 1 / 16 →
      (∀ x, -c₀ ≤ longKernel d s a p R x) ∧ ∫ x, |longKernel d s a p R x| ∂torusHaar d ≤ c₁ :=
  ⟨c0Const d s a, 2 * c0Const d s a, c0Const_nonneg ha hsd,
    by have := c0Const_nonneg (d := d) (s := s) ha hsd; linarith,
    fun R _ _ => long_bounds' ha hsd p R⟩

/-- (2.5): two-sided profile bounds for `S_{R,ε}`. -/
theorem short_profile (d : ℕ) (s a : ℝ) (_hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (p : ℕ) (hp : ((d : ℝ) - s) / 2 < p) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 / 16 → ∀ ε : ℝ≥0, (ε : ℝ) ≤ R ^ 2 →
      ∀ x : Torus d, (ε ≠ 0 ∨ x ≠ 0) →
        c * profile s p R (Real.sqrt (torusDist x ^ 2 + ε)) ≤ shortKernel d s a p R ε x ∧
          shortKernel d s a p R ε x ≤ C * profile s p R (Real.sqrt (torusDist x ^ 2 + ε)) :=
  short_profile_aux hs hsd ha hp

/-- `S_R(x) → ∞` as `x → 0`. -/
theorem short_singular (d : ℕ) (s a : ℝ) (_hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (p : ℕ) (hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R) :
    Tendsto (shortKernel d s a p R 0) (𝓝[≠] (0 : Torus d)) atTop :=
  short_singular_aux hs hsd ha hp hR

/-- (2.6): `h * h ≤ D a_h h` almost everywhere, in the exact `(3.3)` shape of `small_strength`. -/
theorem short_convolution (d : ℕ) (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (p : ℕ) (hp : ((d : ℝ) - s) / 2 < p) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 0 < R → R ≤ 1 / 16 → ∀ ε : ℝ≥0, (ε : ℝ) ≤ R ^ 2 → ∀ b : ℝ, 0 ≤ b →
      ∀ᵐ x ∂torusHaar d,
        convH (fun y => b * shortKernel d s a p R ε y) x ≤
          D * aH (fun y => b * shortKernel d s a p R ε y) *
            hFun (fun y => b * shortKernel d s a p R ε y) x :=
  short_convolution_aux (by omega) hs hsd ha hp

end

end UniformLSI.Lib.PosSplit
