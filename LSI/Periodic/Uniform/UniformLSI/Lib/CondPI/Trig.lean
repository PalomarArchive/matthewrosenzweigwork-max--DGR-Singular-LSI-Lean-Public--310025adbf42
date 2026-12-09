module

public import Mathlib
public import UniformLSI.Frozen.IsSmoothTest
public import UniformLSI.Frozen.FreqSq
public import UniformLSI.Lib.GroundState.Defs
public import UniformLSI.Lib.Calculus.CoverProj
public import UniformLSI.Lib.Port.FourierUniqueness
public import UniformLSI.Lib.Poincare.TorusFourier

/-!
# Trigonometric polynomials on the one-particle torus

A real function `φ` on `𝕋^d` is a trigonometric polynomial (`IsTrig`) when
`φ = Σ_i c_i e_{κ_i}` for finitely many frequencies. Read at `X 0` on `Config d 1`, such a
function is a smooth test, and its cover Laplacian is the explicit symbol `trigLap`.
These finite sums replace every differentiation under an integral sign in `Lib/CondPI`.
-/

@[expose] public section

open MeasureTheory Complex
open scoped ContDiff

namespace UniformLSI.Lib.CondPI

open UniformLSI UniformLSI.Lib.GroundState

variable {d : ℕ}

/-! ### The phase functional and plane waves on the cover -/

/-- The phase `y ↦ 2π Σ_j k_j y_{(0,j)}` on the one-particle cover. -/
noncomputable def phase (k : Fin d → ℤ) : Cover d 1 →L[ℝ] ℝ :=
  ∑ j, (2 * Real.pi * (k j : ℝ)) • EuclideanSpace.proj ((0 : Fin 1), j)

theorem phase_apply (k : Fin d → ℤ) (y : Cover d 1) :
    phase k y = ∑ j, 2 * Real.pi * (k j : ℝ) * y (0, j) := by
  simp [phase]

theorem mFourier_coverProj (k : Fin d → ℤ) (y : Cover d 1) :
    UnitAddTorus.mFourier k (coverProj y 0) = Complex.exp (phase k y * I) := by
  have h : UnitAddTorus.mFourier k (coverProj y 0) =
      ∏ j, fourier (k j) (((y (0, j) : ℝ)) : UnitAddCircle) := rfl
  rw [h, phase_apply, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- The real profile `θ ↦ Re(c e^{iθ})`. -/
noncomputable def wave (c : ℂ) (θ : ℝ) : ℝ := c.re * Real.cos θ - c.im * Real.sin θ

theorem wave_eq (c : ℂ) (θ : ℝ) : wave c θ = (c * Complex.exp (θ * I)).re := by
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, wave]

theorem contDiff_wave (c : ℂ) : ContDiff ℝ ∞ (wave c) := by
  unfold wave
  fun_prop

theorem deriv_wave (c : ℂ) :
    deriv (wave c) = fun θ => -(c.re * Real.sin θ) - c.im * Real.cos θ := by
  funext θ
  have h : HasDerivAt (fun θ => c.re * Real.cos θ - c.im * Real.sin θ)
      (c.re * -Real.sin θ - c.im * Real.cos θ) θ :=
    ((Real.hasDerivAt_cos θ).const_mul c.re).sub ((Real.hasDerivAt_sin θ).const_mul c.im)
  have h' : HasDerivAt (wave c) (-(c.re * Real.sin θ) - c.im * Real.cos θ) θ :=
    h.congr_deriv (by ring)
  exact h'.deriv

theorem iteratedDeriv_two_wave (c : ℂ) (θ : ℝ) : iteratedDeriv 2 (wave c) θ = -wave c θ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_wave]
  have h : HasDerivAt (fun θ => -(c.re * Real.sin θ) - c.im * Real.cos θ)
      (-(c.re * Real.cos θ) - c.im * -Real.sin θ) θ :=
    ((Real.hasDerivAt_sin θ).const_mul c.re).neg.sub ((Real.hasDerivAt_cos θ).const_mul c.im)
  rw [h.deriv, wave]
  ring

theorem iteratedFDeriv_two_wave_comp (c : ℂ) (ℓ : Cover d 1 →L[ℝ] ℝ) (y v : Cover d 1) :
    iteratedFDeriv ℝ 2 (wave c ∘ ℓ) y ![v, v] = -((ℓ v) ^ 2 * wave c (ℓ y)) := by
  rw [ℓ.iteratedFDeriv_comp_right (contDiff_wave c) y (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_two_wave]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  ring

theorem laplacian_sum_wave {ι : Type*} [Fintype ι] (c : ι → ℂ) (ℓ : ι → Cover d 1 →L[ℝ] ℝ)
    (y : Cover d 1) :
    Laplacian.laplacian (fun y => ∑ i, wave (c i) (ℓ i y)) y =
      ∑ i, -((∑ b, (ℓ i (EuclideanSpace.basisFun (Fin 1 × Fin d) ℝ b)) ^ 2) *
        wave (c i) (ℓ i y)) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 1 × Fin d) ℝ)]
  have hs : (iteratedFDeriv ℝ 2 fun x => ∑ i ∈ Finset.univ, wave (c i) (ℓ i x)) =
      ∑ i ∈ Finset.univ, iteratedFDeriv ℝ 2 (wave (c i) ∘ ℓ i) :=
    iteratedFDeriv_sum fun i _ => ((contDiff_wave (c i)).comp (ℓ i).contDiff).of_le (by simp)
  simp only [hs, Finset.sum_apply, _root_.sum_apply,
    iteratedFDeriv_two_wave_comp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_neg_distrib, Finset.sum_mul]

theorem phase_basisFun (k : Fin d → ℤ) (b : Fin 1 × Fin d) :
    phase k (EuclideanSpace.basisFun (Fin 1 × Fin d) ℝ b) = 2 * Real.pi * (k b.2 : ℝ) := by
  obtain ⟨i, j⟩ := b
  rw [phase_apply]
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp [EuclideanSpace.basisFun_apply]

theorem sum_sq_phase_basisFun (k : Fin d → ℤ) :
    ∑ b, (phase k (EuclideanSpace.basisFun (Fin 1 × Fin d) ℝ b)) ^ 2 =
      4 * Real.pi ^ 2 * freqSq k := by
  simp only [phase_basisFun, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
    freqSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### Trigonometric polynomials -/

/-- `φ` is a real trigonometric polynomial: `φ = Σ_i c_i e_{κ_i}` (finite sum). -/
def IsTrig (φ : Torus d → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (κ : ι → Fin d → ℤ) (c : ι → ℂ),
    ∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z

/-- Laplacian symbol `Re Σ_i c_i (-4π²|κ_i|²) e_{κ_i}` of a representation. -/
noncomputable def trigLap {ι : Type*} [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ)
    (z : Torus d) : ℝ :=
  (∑ i, c i * ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ) *
    UnitAddTorus.mFourier (κ i) z).re

section Rep

variable {ι : Type*} [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) {φ : Torus d → ℝ}

theorem trig_comp_coverProj
    (hφ : ∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) :
    (fun X : Config d 1 => φ (X 0)) ∘ coverProj = fun y => ∑ i, wave (c i) (phase (κ i) y) := by
  funext y
  have h := congrArg Complex.re (hφ (coverProj y 0))
  rw [Complex.ofReal_re] at h
  simp only [Function.comp_apply, h, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mFourier_coverProj, wave_eq]

theorem isSmoothTest_trig
    (hφ : ∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) :
    IsSmoothTest (fun X : Config d 1 => φ (X 0)) := by
  unfold IsSmoothTest
  rw [trig_comp_coverProj κ c hφ]
  exact ContDiff.sum fun i _ => (contDiff_wave _).comp (phase _).contDiff

theorem covLap_trig
    (hφ : ∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z) (X : Config d 1) :
    covLap (fun X : Config d 1 => φ (X 0)) X = trigLap κ c (X 0) := by
  unfold covLap
  rw [trig_comp_coverProj κ c hφ, laplacian_sum_wave, trigLap, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_sq_phase_basisFun, wave_eq, ← mFourier_coverProj, Calculus.coverProj_coverRep,
    show c i * ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ) * UnitAddTorus.mFourier (κ i) (X 0) =
      ((-(4 * Real.pi ^ 2 * freqSq (κ i)) : ℝ) : ℂ) * (c i * UnitAddTorus.mFourier (κ i) (X 0))
      by ring, Complex.re_ofReal_mul]
  ring

end Rep

/-! ### Elementary facts on characters -/

theorem mFourier_apply_zero (k : Fin d → ℤ) : UnitAddTorus.mFourier k (0 : Torus d) = 1 := by
  have h : UnitAddTorus.mFourier k (0 : Torus d) = ∏ j, fourier (k j) ((0 : Torus d) j) := rfl
  rw [h]
  exact Finset.prod_eq_one fun j _ => fourier_eval_zero _

theorem mFourier_neg_apply (k : Fin d → ℤ) (x : Torus d) :
    UnitAddTorus.mFourier k (-x) = UnitAddTorus.mFourier (-k) x := by
  rw [UnitAddTorus.mFourier_neg]
  have h1 : UnitAddTorus.mFourier k (-x) * UnitAddTorus.mFourier k x = 1 := by
    rw [← Poincare.mFourier_add_apply, neg_add_cancel, mFourier_apply_zero]
  have h2 : (starRingEnd ℂ) (UnitAddTorus.mFourier k x) * UnitAddTorus.mFourier k x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Port.norm_mFourier_apply]
    simp
  have h3 : UnitAddTorus.mFourier k x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ h3 (h1.trans h2.symm)

theorem mFourier_sub_apply (k : Fin d → ℤ) (x y : Torus d) :
    UnitAddTorus.mFourier k (x - y) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-k) y := by
  rw [sub_eq_add_neg, Poincare.mFourier_add_apply, mFourier_neg_apply]

theorem freqSq_neg (k : Fin d → ℤ) : freqSq (-k) = freqSq k := by
  simp [freqSq]

theorem freqSq_nonneg' (k : Fin d → ℤ) : 0 ≤ freqSq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### Closure properties -/

theorem isTrig_const (a : ℝ) : IsTrig (fun _ : Torus d => a) :=
  ⟨Unit, inferInstance, fun _ => 0, fun _ => (a : ℂ), fun z => by
    simp [UnitAddTorus.mFourier_zero]⟩

theorem isTrig_mul {φ ψ : Torus d → ℝ} (hφ : IsTrig φ) (hψ : IsTrig ψ) :
    IsTrig (fun z => φ z * ψ z) := by
  obtain ⟨ι, _, κ, c, hc⟩ := hφ
  obtain ⟨ι', _, κ', c', hc'⟩ := hψ
  refine ⟨ι × ι', inferInstance, fun p => κ p.1 + κ' p.2, fun p => c p.1 * c' p.2, fun z => ?_⟩
  rw [Complex.ofReal_mul, hc, hc', Finset.sum_mul_sum, ← Finset.univ_product_univ,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [UnitAddTorus.mFourier_add]
  ring

theorem isTrig_finset_prod {α : Type*} (s : Finset α) {f : α → Torus d → ℝ}
    (hf : ∀ a ∈ s, IsTrig (f a)) : IsTrig (fun z => ∏ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTrig_const (d := d) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact isTrig_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Translation: `φ(· + y)` is represented with coefficients `c_i e_{κ_i}(y)`. -/
theorem trig_translate {ι : Type*} [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ)
    {φ : Torus d → ℝ} (hφ : ∀ z, (φ z : ℂ) = ∑ i, c i * UnitAddTorus.mFourier (κ i) z)
    (y : Torus d) (z : Torus d) :
    (φ (z + y) : ℂ) =
      ∑ i, (c i * UnitAddTorus.mFourier (κ i) y) * UnitAddTorus.mFourier (κ i) z := by
  rw [hφ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Poincare.mFourier_add_apply]
  ring

theorem trigLap_translate {ι : Type*} [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ)
    (y z : Torus d) :
    trigLap κ (fun i => c i * UnitAddTorus.mFourier (κ i) y) z = trigLap κ c (z + y) := by
  unfold trigLap
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Poincare.mFourier_add_apply]
  ring

theorem continuous_trigLap {ι : Type*} [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) :
    Continuous (trigLap κ c) := by
  unfold trigLap
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (UnitAddTorus.mFourier (κ i)).continuous)

theorem abs_trigLap_le {ι : Type*} [Fintype ι] (κ : ι → Fin d → ℤ) (c : ι → ℂ) (z : Torus d) :
    |trigLap κ c z| ≤ ∑ i, ‖c i‖ * (4 * Real.pi ^ 2 * freqSq (κ i)) := by
  unfold trigLap
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, norm_mul, Port.norm_mFourier_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (by have := freqSq_nonneg' (κ i); positivity)]

end UniformLSI.Lib.CondPI
