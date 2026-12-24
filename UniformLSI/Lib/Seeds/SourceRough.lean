module

public import Mathlib
public import UniformLSI.Lib.Seeds.SourceSmooth
public import UniformLSI.Lib.GlobalPI.KernelLap

/-!
# The form bound for a rough positive source

For a measurable `F` with values in `[0,1]` such that `σ = K_F - ΔF ≥ 0` (tested against nonnegative
smooth functions), `sourcePair F K_F (χ²) ≤ 2 ∫ |∇χ|² + 2 K_F ∫ χ²`.  The smooth case is
`form_bound_smooth`; the general case follows by Fejér mollification of `F`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace UniformLSI.Lib.Seeds

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.UpperLap
  UniformLSI.Lib.GlobalPI

section Rough

variable {d : ℕ}

theorem covLap_const (c : ℝ) (X : Config d 1) : covLap (fun _ : Config d 1 => c) X = 0 := by
  have : ((fun _ : Config d 1 => c) ∘ coverProj) = fun _ => c := rfl
  simp [covLap, this]

theorem tendsto_integral_moll_mul_covLap {G : Torus d → ℝ} (hGm : Measurable G)
    (hGi : Integrable G (torusHaar d)) {φ : Config d 1 → ℝ} (hφ : IsSmoothTest φ) :
    Tendsto (fun n => ∫ X, moll n G (X 0) * covLap φ X ∂configHaar d 1) atTop
      (𝓝 (∫ X, G (X 0) * covLap φ X ∂configHaar d 1)) := by
  obtain ⟨h, hhc, hh⟩ := liftCont_covLap hφ
  obtain ⟨C, hC⟩ := Poincare.exists_bound_comp_coverRep h hhc
  have hLb : ∀ X, |covLap φ X| ≤ C := fun X => by
    rw [hh X, ← Real.norm_eq_abs]; exact hC X
  have hLm : Measurable (covLap φ) := by
    have : covLap φ = h ∘ coverRep := funext hh
    rw [this]
    exact hhc.measurable.comp Calculus.measurable_coverRep
  have hint : ∀ F : Torus d → ℝ, Integrable F (torusHaar d) →
      Integrable (fun X : Config d 1 => F (X 0) * covLap φ X) (configHaar d 1) := fun F hF =>
    (integrable_comp_zero hF).mul_bdd hLm.aestronglyMeasurable
      (Eventually.of_forall fun X => (Real.norm_eq_abs _).trans_le (hLb X))
  have hmi : ∀ n, Integrable (moll n G) (torusHaar d) := integrable_moll hGm hGi
  have h0 : Tendsto (fun n => C * ∫ x, |moll n G x - G x| ∂torusHaar d) atTop (𝓝 0) := by
    simpa using (tendsto_integral_abs_moll_sub hGm hGi).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
  rw [← integral_sub (hint _ (hmi n)) (hint _ hGi)]
  have hb : Integrable (fun X : Config d 1 => |moll n G (X 0) - G (X 0)| * C) (configHaar d 1) :=
    (integrable_comp_zero (F := fun z => |moll n G z - G z|) ((hmi n).sub hGi).abs).mul_const C
  calc ‖∫ X, (moll n G (X 0) * covLap φ X - G (X 0) * covLap φ X) ∂configHaar d 1‖
      ≤ ∫ X, |moll n G (X 0) - G (X 0)| * C ∂configHaar d 1 := by
        refine norm_integral_le_of_norm_le hb (Eventually.of_forall fun X => ?_)
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hLb X) (abs_nonneg _)
    _ = C * ∫ x, |moll n G x - G x| ∂torusHaar d := by
        rw [integral_mul_const, mul_comm, integral_config_one (fun z => |moll n G z - G z|)]

theorem moll_le_one {F : Torus d → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hF1 : ∀ x, F x ≤ 1) (n : ℕ) (x : Torus d) : moll n F x ≤ 1 := by
  have hFi : Integrable F (torusHaar d) := integrable_of_bound hFm (C := 1) fun z => by
    rw [abs_of_nonneg (hF0 z)]; exact hF1 z
  have h1 : moll n (fun _ : Torus d => (1 : ℝ)) x = 1 := by
    unfold moll
    simp only [mul_one]
    exact integral_fejer n
  have h2 := moll_sub (U := fun _ : Torus d => (1 : ℝ)) (g := F) (integrable_const _) hFi n x
  have h3 : 0 ≤ moll n (fun z => (fun _ : Torus d => (1 : ℝ)) z - F z) x :=
    moll_nonneg (fun z => sub_nonneg.mpr (hF1 z)) n x
  linarith

/-- `K_F ≥ 0` for a source `K_F - ΔF` that is nonnegative against smooth tests. -/
theorem sourceConst_nonneg {F : Torus d → ℝ} {KF : ℝ}
    (hσ : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) → 0 ≤ sourcePair F KF φ) :
    0 ≤ KF := by
  have h1 : IsSmoothTest (fun _ : Config d 1 => (1 : ℝ)) := by
    show ContDiff ℝ ∞ (fun _ : Cover d 1 => (1 : ℝ))
    exact contDiff_const
  have := hσ _ h1 fun _ => zero_le_one
  unfold sourcePair at this
  simp only [covLap_const, mul_zero, integral_zero, sub_zero, integral_const, probReal_univ,
    smul_eq_mul, mul_one] at this
  exact this

theorem form_bound_rough {F : Torus d → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hF1 : ∀ x, F x ≤ 1) {KF : ℝ}
    (hσ : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) → 0 ≤ sourcePair F KF φ)
    (χ : Config d 1 → ℝ) (hχ : IsSmoothTest χ) :
    sourcePair F KF (fun X => χ X ^ 2) ≤
      2 * ∫ X, ‖labeledGradient χ hχ X‖ ^ 2 ∂configHaar d 1 +
        2 * KF * ∫ X, χ X ^ 2 ∂configHaar d 1 := by
  have hKF := sourceConst_nonneg hσ
  have hFi : Integrable F (torusHaar d) := integrable_of_bound hFm (C := 1) fun z => by
    rw [abs_of_nonneg (hF0 z)]; exact hF1 z
  have hlap : LapLeTrig F KF := lapLeTrig_of_covLap fun φ hφ hφ0 => by
    have := hσ φ hφ hφ0
    unfold sourcePair at this
    linarith
  have hS2 : IsSmoothTest (fun X => χ X ^ 2) := isSmoothTest_sq hχ
  have hstep : ∀ n, KF * ∫ X, χ X ^ 2 ∂configHaar d 1 -
      ∫ X, moll n F (X 0) * covLap (fun X => χ X ^ 2) X ∂configHaar d 1 ≤
      2 * ∫ X, ‖labeledGradient χ hχ X‖ ^ 2 ∂configHaar d 1 +
        2 * KF * ∫ X, χ X ^ 2 ∂configHaar d 1 := fun n =>
    form_bound_smooth (isSmoothTest_moll hFi n) hχ (fun X => moll_nonneg hF0 n _)
      (fun X => moll_le_one hFm hF0 hF1 n _) hKF (fun X => covLap_moll_le hFi hlap n X)
  have hlim := (tendsto_integral_moll_mul_covLap hFm hFi hS2)
  have hlim2 : Tendsto (fun n => KF * ∫ X, χ X ^ 2 ∂configHaar d 1 -
      ∫ X, moll n F (X 0) * covLap (fun X => χ X ^ 2) X ∂configHaar d 1) atTop
      (𝓝 (KF * ∫ X, χ X ^ 2 ∂configHaar d 1 -
        ∫ X, F (X 0) * covLap (fun X => χ X ^ 2) X ∂configHaar d 1)) :=
    tendsto_const_nhds.sub hlim
  exact le_of_tendsto' hlim2 hstep

end Rough

end UniformLSI.Lib.Seeds

end
