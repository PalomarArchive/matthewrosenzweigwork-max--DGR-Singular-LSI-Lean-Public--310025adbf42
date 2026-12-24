module

public import Mathlib
public import UniformLSI.Lib.CondPI.Defs
public import UniformLSI.Lib.CondPI.Approx
public import UniformLSI.Lib.Kernel.HeatBounds

/-!
# The charge potential `U = G_ε * η`

For `G ≥ 0` Borel and integrable and a finite charge measure `η`:
`U ≥ 0`, `U` is measurable and integrable with `m(U) = η(𝕋)·m(G)`, and the distributional
bound `ΔG ≤ M_G` (tested against nonnegative trigonometric polynomials) passes to
`ΔU ≤ η(𝕋)·M_G`, for every heat time `ε ≥ 0`. For `ε > 0` the heat kernel acts on
trigonometric polynomials through its Fourier coefficients `e^{-4π²|k|²ε}`.
-/

@[expose] public section

open MeasureTheory Complex Filter
open scoped ENNReal NNReal

namespace UniformLSI.Lib.CondPI

open UniformLSI UniformLSI.Lib.GroundState UniformLSI.Lib.Kernel

variable {d : ℕ}

/-! ### The heat kernel as an operator on trigonometric polynomials -/

theorem exists_bound_hk {τ : ℝ} (hτ : 0 < τ) : ∃ C, 0 ≤ C ∧ ∀ v : Torus d, |hk d τ v| ≤ C :=
  ⟨_, (abs_nonneg _).trans (abs_hk_le (d := d) hτ 0), fun v => abs_hk_le hτ v⟩

theorem integral_hk_mul_mFourier {τ : ℝ} (hτ : 0 < τ) (k : Fin d → ℤ) :
    ∫ v, (hk d τ v : ℂ) * UnitAddTorus.mFourier k v ∂torusHaar d =
      ((Real.exp (-(4 * Real.pi ^ 2 * freqSq k * τ)) : ℝ) : ℂ) := by
  have h := Port.heatKernel_fourierCoeff' d ⟨τ, hτ⟩ (-k)
  rw [Port.mFourierCoeff_eq_integral_torusHaar, neg_neg, freqSq_neg] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  rfl

theorem integrable_hk_mul_mFourier {τ : ℝ} (hτ : 0 < τ) (k : Fin d → ℤ) :
    Integrable (fun v => (hk d τ v : ℂ) * UnitAddTorus.mFourier k v) (torusHaar d) := by
  obtain ⟨C, _, hC⟩ := exists_bound_hk (d := d) hτ
  refine Integrable.of_bound ((Complex.continuous_ofReal.comp (continuous_hk hτ)).mul
    (UnitAddTorus.mFourier k).continuous).aestronglyMeasurable C
    (Eventually.of_forall fun v => ?_)
  rw [norm_mul, Port.norm_mFourier_apply, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact hC v

/-- Heat action on a representation: `∫ p_τ(v) Σ b_i e_{κ_i}(v + z) dv = Σ b_i a_i e_{κ_i}(z)`. -/
theorem integral_hk_mul_rep {τ : ℝ} (hτ : 0 < τ) {ι : Type*} [Fintype ι] (κ : ι → Fin d → ℤ)
    (b : ι → ℂ) (z : Torus d) :
    ∫ v, (hk d τ v : ℂ) * ∑ i, b i * UnitAddTorus.mFourier (κ i) (v + z) ∂torusHaar d =
      ∑ i, b i * ((Real.exp (-(4 * Real.pi ^ 2 * freqSq (κ i) * τ)) : ℝ) : ℂ) *
        UnitAddTorus.mFourier (κ i) z := by
  have hpt : ∀ v, (hk d τ v : ℂ) * ∑ i, b i * UnitAddTorus.mFourier (κ i) (v + z) =
      ∑ i, (b i * UnitAddTorus.mFourier (κ i) z) *
        ((hk d τ v : ℂ) * UnitAddTorus.mFourier (κ i) v) := by
    intro v
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Poincare.mFourier_add_apply]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => (integrable_hk_mul_mFourier hτ (κ i)).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_hk_mul_mFourier hτ]
  ring

/-! ### `heatSmooth` -/

theorem heatSmooth_of_pos (G : Torus d → ℝ) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) :
    heatSmooth G ε = fun z => ∫ w, hk d ε (z - w) * G w ∂torusHaar d := by
  funext z
  simp only [heatSmooth, hε, ↓reduceDIte]
  rfl

theorem heatSmooth_of_not_pos (G : Torus d → ℝ) {ε : ℝ≥0} (hε : ¬ 0 < (ε : ℝ)) :
    heatSmooth G ε = G := by
  funext z
  simp only [heatSmooth, hε, ↓reduceDIte]

section HeatSmooth

variable {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
  (hGi : Integrable G (torusHaar d))
include hGm hG0 hGi

omit hG0 hGi in
theorem measurable_hkG {τ : ℝ} (hτ : 0 < τ) :
    Measurable (fun q : Torus d × Torus d => hk d τ (q.1 - q.2) * G q.2) :=
  ((continuous_hk hτ).measurable.comp (measurable_fst.sub measurable_snd)).mul
    (hGm.comp measurable_snd)

theorem integrable_hkG {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun q : Torus d × Torus d => hk d τ (q.1 - q.2) * G q.2)
      ((torusHaar d).prod (torusHaar d)) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_hk (d := d) hτ
  refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod (hGi.const_mul C))
    (measurable_hkG hGm hτ).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hG0 _), one_mul]
  exact mul_le_mul_of_nonneg_right (hC _) (hG0 _)

omit hGm hGi in
theorem heatSmooth_nonneg (ε : ℝ≥0) (z : Torus d) : 0 ≤ heatSmooth G ε z := by
  by_cases hε : 0 < (ε : ℝ)
  · rw [heatSmooth_of_pos G hε]
    exact integral_nonneg fun w => mul_nonneg (hk_pos hε _).le (hG0 w)
  · rw [heatSmooth_of_not_pos G hε]; exact hG0 z

omit hG0 hGi in
theorem measurable_heatSmooth (ε : ℝ≥0) : Measurable (heatSmooth G ε) := by
  by_cases hε : 0 < (ε : ℝ)
  · rw [heatSmooth_of_pos G hε]
    exact ((measurable_hkG hGm hε).stronglyMeasurable.integral_prod_right').measurable
  · rw [heatSmooth_of_not_pos G hε]; exact hGm

theorem integrable_heatSmooth (ε : ℝ≥0) : Integrable (heatSmooth G ε) (torusHaar d) := by
  by_cases hε : 0 < (ε : ℝ)
  · rw [heatSmooth_of_pos G hε]
    exact (integrable_hkG hGm hG0 hGi hε).integral_prod_left
  · rw [heatSmooth_of_not_pos G hε]; exact hGi

theorem integral_heatSmooth (ε : ℝ≥0) :
    ∫ z, heatSmooth G ε z ∂torusHaar d = ∫ z, G z ∂torusHaar d := by
  by_cases hε : 0 < (ε : ℝ)
  · rw [heatSmooth_of_pos G hε]
    rw [integral_integral_swap (integrable_hkG hGm hG0 hGi hε)]
    simp_rw [integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [integral_sub_right_eq_self (fun z => hk d ε z) w, integral_hk hε, one_mul]
  · rw [heatSmooth_of_not_pos G hε]

end HeatSmooth

/-! ### Distributional Laplacian bounds against trigonometric tests -/

/-- `ΔG ≤ M` against nonnegative trigonometric polynomials, unnormalized pairing form. -/
def LapLeTrig (G : Torus d → ℝ) (M : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) (φ : Torus d → ℝ),
    (∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) → (∀ z, 0 ≤ φ z) →
      ∫ z, G z * trigLap κ c z ∂torusHaar d ≤ M * ∫ z, φ z ∂torusHaar d

/-- The statement's distributional hypothesis, restricted to trigonometric tests. -/
theorem lapLeTrig_of_covLap {G : Torus d → ℝ} {M : ℝ}
    (hΔG : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
      ∫ X, G (X 0) * covLap φ X ∂configHaar d 1 ≤ M * ∫ X, φ X ∂configHaar d 1) :
    LapLeTrig G M := by
  intro ι _ κ c φ hφ hφ0
  have h := hΔG (fun X => φ (X 0)) (isSmoothTest_trig κ c hφ) fun X => hφ0 _
  simp_rw [covLap_trig κ c hφ] at h
  rwa [integral_config_one (fun z => G z * trigLap κ c z), integral_config_one φ] at h

theorem continuous_mFourier_sum {ι : Type*} [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) :
    Continuous (fun z => ∑ i, c i * UnitAddTorus.mFourier (κ i) z) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (UnitAddTorus.mFourier (κ i)).continuous

theorem continuous_of_rep {ι : Type*} [Fintype ι] {κ : ι → Fin d → ℤ} {c : ι → ℂ}
    {φ : Torus d → ℝ} (hφ : ∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) :
    Continuous φ := by
  have h : φ = fun z => (∑ i, c i * UnitAddTorus.mFourier (κ i) z).re := by
    funext z; rw [← hφ, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp (continuous_mFourier_sum κ c)

theorem exists_bound_trigLap {ι : Type*} [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ z, |trigLap κ c z| ≤ C :=
  ⟨_, (abs_nonneg _).trans (abs_trigLap_le κ c 0), abs_trigLap_le κ c⟩

theorem exists_bound_of_rep {ι : Type*} [Fintype ι] {κ : ι → Fin d → ℤ} {c : ι → ℂ}
    {φ : Torus d → ℝ} (hφ : ∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) :
    ∃ C, 0 ≤ C ∧ ∀ z, |φ z| ≤ C := by
  refine ⟨∑ i, ‖c i‖, Finset.sum_nonneg fun i _ => norm_nonneg _, fun z => ?_⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hφ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Port.norm_mFourier_apply, mul_one]

/-- Translation: the bound holds for `h(· - y)`. -/
theorem integral_translate_mul_trigLap_le {h : Torus d → ℝ} {M : ℝ} (hh : LapLeTrig h M)
    {ι : Type} [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) {φ : Torus d → ℝ}
    (hφ : ∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) (hφ0 : ∀ z, 0 ≤ φ z)
    (y : Torus d) :
    ∫ x, h (x - y) * trigLap κ c x ∂torusHaar d ≤ M * ∫ z, φ z ∂torusHaar d := by
  have e1 : ∫ x, h (x - y) * trigLap κ c x ∂torusHaar d =
      ∫ w, h w * trigLap κ (fun i => c i * UnitAddTorus.mFourier (κ i) y) w ∂torusHaar d := by
    rw [← integral_add_right_eq_self (fun x => h (x - y) * trigLap κ c x) y]
    simp only [add_sub_cancel_right, trigLap_translate]
  have e2 : ∫ z, φ (z + y) ∂torusHaar d = ∫ z, φ z ∂torusHaar d :=
    integral_add_right_eq_self φ y
  rw [e1, ← e2]
  exact hh ι κ _ (fun z => φ (z + y)) (trig_translate κ c hφ y) fun z => hφ0 _

/-- Heat smoothing preserves the trigonometric Laplacian bound. -/
theorem lapLeTrig_heatSmooth {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G (torusHaar d)) {M : ℝ} (hG : LapLeTrig G M) (ε : ℝ≥0) :
    LapLeTrig (heatSmooth G ε) M := by
  by_cases hε : 0 < (ε : ℝ)
  swap
  · rw [heatSmooth_of_not_pos G hε]; exact hG
  intro ι _ κ c φ hφ hφ0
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
  have hG' := hG ι κ (fun i => c i * a i) φ' hrep' hφ'0
  rw [hmass'] at hG'
  refine le_of_eq_of_le ?_ hG'
  -- Fubini: `∫ (p ⋆ G) Λ = ∫ G (p ⋆ Λ)`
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
  rw [ha]
  ring

/-! ### The charge potential -/

section Charge

variable {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
  (hGi : Integrable G (torusHaar d)) {η : Measure (Torus d)} [IsFiniteMeasure η]
include hGm hG0 hGi

omit hG0 hGi in
theorem measurable_chargeKernel (ε : ℝ≥0) :
    Measurable (fun q : Torus d × Torus d => heatSmooth G ε (q.1 - q.2)) :=
  (measurable_heatSmooth hGm ε).comp (measurable_fst.sub measurable_snd)

theorem integrable_chargeKernel (ε : ℝ≥0) :
    Integrable (fun q : Torus d × Torus d => heatSmooth G ε (q.1 - q.2))
      ((torusHaar d).prod η) := by
  rw [integrable_prod_iff' (measurable_chargeKernel hGm ε).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun y =>
    (integrable_heatSmooth hGm hG0 hGi ε).comp_sub_right y, ?_⟩
  have e : (fun y => ∫ x, ‖heatSmooth G ε (x - y)‖ ∂torusHaar d) =
      fun _ => ∫ x, ‖heatSmooth G ε x‖ ∂torusHaar d := by
    funext y
    exact integral_sub_right_eq_self (fun x => ‖heatSmooth G ε x‖) y
  rw [e]
  exact integrable_const _

omit [IsFiniteMeasure η] hGm hGi in
theorem chargePotential_nonneg (ε : ℝ≥0) (x : Torus d) : 0 ≤ chargePotential G ε η x :=
  integral_nonneg fun _ => heatSmooth_nonneg hG0 ε _

omit hG0 hGi in
theorem measurable_chargePotential (ε : ℝ≥0) : Measurable (chargePotential G ε η) :=
  (measurable_chargeKernel hGm ε).stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_chargePotential (ε : ℝ≥0) :
    Integrable (chargePotential G ε η) (torusHaar d) :=
  (integrable_chargeKernel hGm hG0 hGi ε).integral_prod_left

theorem integral_chargePotential (ε : ℝ≥0) :
    ∫ x, chargePotential G ε η x ∂torusHaar d = η.real Set.univ * ∫ z, G z ∂torusHaar d := by
  unfold chargePotential
  rw [integral_integral_swap (integrable_chargeKernel hGm hG0 hGi ε)]
  simp_rw [integral_sub_right_eq_self (fun x => heatSmooth G ε x)]
  rw [integral_const, smul_eq_mul, integral_heatSmooth hGm hG0 hGi]

theorem chargePotential_lap {M : ℝ} (hG : LapLeTrig G M) (ε : ℝ≥0)
    {ι : Type} [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) {φ : Torus d → ℝ}
    (hφ : ∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) (hφ0 : ∀ z, 0 ≤ φ z) :
    ∫ x, chargePotential G ε η x * trigLap κ c x ∂torusHaar d ≤
      η.real Set.univ * (M * ∫ z, φ z ∂torusHaar d) := by
  have hh := lapLeTrig_heatSmooth hGm hG0 hGi hG ε
  obtain ⟨CΛ, hCΛ0, hCΛ⟩ := exists_bound_trigLap κ c
  have hprod : Integrable (fun q : Torus d × Torus d => heatSmooth G ε (q.1 - q.2) *
      trigLap κ c q.1) ((torusHaar d).prod η) :=
    (integrable_chargeKernel hGm hG0 hGi ε).mul_bdd
      ((continuous_trigLap κ c).measurable.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hCΛ _)
  unfold chargePotential
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hprod]
  calc ∫ y, ∫ x, heatSmooth G ε (x - y) * trigLap κ c x ∂torusHaar d ∂η
      ≤ ∫ _y, M * ∫ z, φ z ∂torusHaar d ∂η :=
        integral_mono hprod.integral_prod_right (integrable_const _) fun y =>
          integral_translate_mul_trigLap_le hh κ c hφ hφ0 y
    _ = η.real Set.univ * (M * ∫ z, φ z ∂torusHaar d) := by
        rw [integral_const, smul_eq_mul]

end Charge

end UniformLSI.Lib.CondPI
