module

public import Mathlib
public import UniformLSI.Lib.Seeds.Identity
public import UniformLSI.Lib.CondPI.Potential
public import UniformLSI.Lib.PosSplit.Main

/-!
# The trigonometric Laplacian bound for the short kernel

For `s = d - 2` the short kernel `S_R = g - K_R + M_R` (`K_R` smooth) satisfies
`∫ S_R Λ ≤ (a + B) ∫ φ - a φ(0)` against nonnegative trigonometric polynomials `φ` with symbol `Λ`;
heat smoothing then gives the same bound for `S_{R,ε}` with the point term `φ(0)` replaced by
`(p_ε ⋆ φ)(0)`.  Then `lapBound_of_trigBound` yields `LapBound`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ComplexOrder ContDiff

namespace UniformLSI.Lib.Seeds

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState
  UniformLSI.Lib.UpperLap UniformLSI.Lib.GlobalPI UniformLSI.Lib.PosSplit

section ShortTrig

variable {d : ℕ}

/-- The heat-smoothed trigonometric test. -/
theorem heat_trig_test {ι : Type*} [Fintype ι] {κ : ι → Fin d → ℤ} {c : ι → ℂ}
    {φ : Torus d → ℝ} (hφ : ∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z)
    (hφ0 : ∀ z, 0 ≤ φ z) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) :
    ∃ φ' : Torus d → ℝ,
      (∀ w, (φ' w : ℂ) = ∑ i, (c i * ((Real.exp (-(4 * Real.pi ^ 2 * freqSq (κ i) * (ε : ℝ))) : ℝ) : ℂ)) *
        UnitAddTorus.mFourier (κ i) w) ∧
      (∀ w, 0 ≤ φ' w) ∧ ∫ w, φ' w ∂torusHaar d = ∫ z, φ z ∂torusHaar d ∧
        φ' 0 = heatSmooth φ ε 0 := by
  set τ : ℝ := (ε : ℝ) with hτdef
  set a : ι → ℂ := fun i => ((Real.exp (-(4 * Real.pi ^ 2 * freqSq (κ i) * τ)) : ℝ) : ℂ)
    with ha
  -- the smoothed test `φ' = p_ε ⋆ φ`
  set φ' : Torus d → ℝ := fun w => ∫ v, hk d τ v * φ (v + w) ∂torusHaar d with hφ'
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_bound_of_rep hφ
  obtain ⟨Cp, hCp0, hCp⟩ := exists_bound_hk (d := d) hε
  have hφc := continuous_of_rep hφ
  have hrep' : ∀ w, (φ' w : ℂ) = ∑ i, (c i * a i) * UnitAddTorus.mFourier (κ i) w := by
    intro w
    rw [hφ', ← integral_complex_ofReal]
    have e : ∀ v, ((hk d τ v * φ (v + w) : ℝ) : ℂ) =
        (hk d τ v : ℂ) * ∑ i, c i * UnitAddTorus.mFourier (κ i) (v + w) := by
      intro v; rw [Complex.ofReal_mul, hφ]
    simp_rw [e]
    rw [integral_hk_mul_rep hε κ c w]
  have hφ'0 : ∀ w, 0 ≤ φ' w := fun w =>
    integral_nonneg fun v => mul_nonneg (hk_pos hε v).le (hφ0 _)
  have hint_pφ : ∀ w, Integrable (fun v => hk d τ v * φ (v + w)) (torusHaar d) := fun w =>
    integrable_of_bound ((continuous_hk hε).measurable.mul
      (hφc.measurable.comp (measurable_id.add_const w))) (C := Cp * Cφ) fun v => by
        rw [abs_mul]; exact mul_le_mul (hCp v) (hCφ _) (abs_nonneg _) hCp0
  have hmass' : ∫ w, φ' w ∂torusHaar d = ∫ z, φ z ∂torusHaar d := by
    have hprod : Integrable (fun q : Torus d × Torus d => hk d τ q.2 * φ (q.2 + q.1))
        ((torusHaar d).prod (torusHaar d)) :=
      integrable_of_bound (((continuous_hk hε).measurable.comp measurable_snd).mul
        (hφc.measurable.comp (measurable_snd.add measurable_fst))) (C := Cp * Cφ) fun q => by
          rw [abs_mul]; exact mul_le_mul (hCp _) (hCφ _) (abs_nonneg _) hCp0
    rw [hφ', integral_integral_swap hprod]
    simp_rw [integral_const_mul, integral_add_left_eq_self φ]
    rw [integral_mul_const, integral_hk hε, one_mul]
  refine ⟨φ', hrep', hφ'0, hmass', ?_⟩
  rw [heatSmooth_of_pos φ hε]
  show ∫ v, hk d τ v * φ (v + 0) ∂torusHaar d = ∫ w, hk d ε (0 - w) * φ w ∂torusHaar d
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [add_zero, zero_sub, hk_neg_apply]
  rfl

/-- `∫ (p_ε ⋆ G) Λ = ∫ G (p_ε ⋆ Λ)` for a trigonometric symbol. -/
theorem integral_heatSmooth_mul_trigLap {G : Torus d → ℝ} (hGm : Measurable G)
    (hG0 : ∀ x, 0 ≤ G x) (hGi : Integrable G (torusHaar d)) {ε : ℝ≥0} (hε : 0 < (ε : ℝ))
    {ι : Type*} [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) :
    ∫ z, heatSmooth G ε z * trigLap κ c z ∂torusHaar d =
      ∫ z, G z * trigLap κ (fun i => c i *
        ((Real.exp (-(4 * Real.pi ^ 2 * freqSq (κ i) * (ε : ℝ))) : ℝ) : ℂ)) z ∂torusHaar d := by
  set τ : ℝ := (ε : ℝ) with hτdef
  set a : ι → ℂ := fun i => ((Real.exp (-(4 * Real.pi ^ 2 * freqSq (κ i) * τ)) : ℝ) : ℂ)
    with ha
  obtain ⟨Cp, hCp0, hCp⟩ := exists_bound_hk (d := d) hε
  obtain ⟨CΛ, hCΛ0, hCΛ⟩ := exists_bound_trigLap κ c
  have hprod2 : Integrable (fun q : Torus d × Torus d => hk d τ (q.1 - q.2) * G q.2 * trigLap κ c q.1)
      ((torusHaar d).prod (torusHaar d)) :=
    (integrable_hkG hGm hG0 hGi hε).mul_bdd
      ((continuous_trigLap κ c).measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hCΛ _)
  rw [heatSmooth_of_pos G hε]
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hprod2]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  -- inner integral: `∫ p(u - w) Λ(u) du = trigLap κ (c a) w`
  have e1 : ∫ u, hk d τ (u - w) * G w * trigLap κ c u ∂torusHaar d =
      G w * ∫ v, hk d τ v * trigLap κ c (v + w) ∂torusHaar d := by
    rw [← integral_add_right_eq_self (fun u => hk d τ (u - w) * G w * trigLap κ c u) w,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [add_sub_cancel_right]
    ring
  rw [e1]
  congr 1
  have hint3 : Integrable (fun v => (hk d τ v : ℂ) * ∑ i, (c i *
      ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ)) * UnitAddTorus.mFourier (κ i) (v + w))
      (torusHaar d) := by
    refine Integrable.of_bound ((Complex.continuous_ofReal.comp (continuous_hk hε)).mul
      ((continuous_mFourier_sum κ _).comp (continuous_id.add continuous_const))).aestronglyMeasurable
      (Cp * ∑ i, ‖c i * ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ)‖)
      (Eventually.of_forall fun v => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (hCp v) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
      (norm_nonneg _) hCp0
    rw [norm_mul, Port.norm_mFourier_apply, mul_one]
  have e2 : ∀ v, hk d τ v * trigLap κ c (v + w) = RCLike.re ((hk d τ v : ℂ) *
      ∑ i, (c i * ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ)) *
        UnitAddTorus.mFourier (κ i) (v + w)) := by
    intro v
    unfold trigLap
    show _ = Complex.re _
    rw [Complex.re_ofReal_mul]
  simp_rw [e2]
  rw [integral_re hint3, integral_hk_mul_rep hε κ _ w]
  unfold trigLap
  show Complex.re _ = Complex.re _
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  beta_reduce
  ring

/-- Heat smoothing preserves the trigonometric bound with the point term. -/
theorem trigBound_heatSmooth {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G (torusHaar d)) {K a : ℝ}
    (hG : ∀ (ι : Type) [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) (φ : Torus d → ℝ),
      (∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) → (∀ z, 0 ≤ φ z) →
        ∫ z, G z * trigLap κ c z ∂torusHaar d ≤ K * ∫ z, φ z ∂torusHaar d - a * φ 0)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (ι : Type) [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ)
    (φ : Torus d → ℝ) (hφ : ∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z)
    (hφ0 : ∀ z, 0 ≤ φ z) :
    ∫ z, heatSmooth G ε z * trigLap κ c z ∂torusHaar d ≤
      K * ∫ z, φ z ∂torusHaar d - a * heatSmooth φ ε 0 := by
  obtain ⟨φ', hrep', hnn', hmass', h0'⟩ := heat_trig_test hφ hφ0 hε
  have h := hG ι κ _ φ' hrep' hnn'
  rw [integral_heatSmooth_mul_trigLap hGm hG0 hGi hε, ← hmass', ← h0']
  exact h

end ShortTrig

end UniformLSI.Lib.Seeds

end
