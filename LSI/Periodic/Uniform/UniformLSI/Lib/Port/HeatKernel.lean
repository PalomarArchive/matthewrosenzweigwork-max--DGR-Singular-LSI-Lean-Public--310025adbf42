module

public import Mathlib
public import UniformLSI.Frozen.Torus
public import UniformLSI.Frozen.TorusHaar
public import UniformLSI.Frozen.FreqSq
public import UniformLSI.Frozen.HeatKernel
public import UniformLSI.Lib.Port.FourierUniqueness

/-!
# Heat kernel on the torus: summability and Fourier coefficients

Public Lib lemmas (namespace `UniformLSI.Lib.Port`): `heatCoeff`, `summable_heatCoeff`,
`heatKernel_summable'`, `heatKernel_eq_tsum`, `heatKernel_fourierCoeff'`.
-/

@[expose] public section

open MeasureTheory Complex

namespace UniformLSI.Lib.Port

open UniformLSI

theorem hasSum_pi_prod {n : ℕ} (g : Fin n → ℤ → ℝ) (hg0 : ∀ j m, 0 ≤ g j m)
    (hg : ∀ j, Summable (g j)) :
    HasSum (fun k : Fin n → ℤ => ∏ j, g j (k j)) (∏ j, ∑' m, g j m) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    convert hasSum_fintype (fun _ : Fin 0 → ℤ => (1 : ℝ))
    simp
  | succ n ih =>
    have ih' := ih (fun j => g j.succ) (fun j m => hg0 _ _) (fun j => hg _)
    have h0 := (hg 0).hasSum
    have hprod := Summable.mul_of_nonneg (hg 0) ih'.summable (fun m => hg0 0 m)
      (fun k => Finset.prod_nonneg fun j _ => hg0 _ _)
    have hmul := h0.mul ih' hprod
    rw [Fin.prod_univ_succ, ← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).hasSum_iff]
    convert hmul using 1
    funext p
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]

/-! ### Gaussian coefficients -/

/-- The heat multiplier `e^{-4π²|k|²t}`. -/
noncomputable def heatCoeff {d : ℕ} (t : ℝ) (k : Fin d → ℤ) : ℝ :=
  Real.exp (-(4 * Real.pi ^ 2 * freqSq k * t))

theorem summable_gauss_int {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => Real.exp (-(4 * Real.pi ^ 2 * ((n : ℝ) ^ 2) * t)) := by
  have hτ : 0 < (Complex.I * (4 * Real.pi * t : ℝ)).im := by
    simp; positivity
  have h := ((summable_jacobiTheta₂_term_iff 0 _).mpr hτ).norm
  refine h.congr fun n => ?_
  rw [norm_jacobiTheta₂_term]
  congr 1
  simp; ring

theorem heatCoeff_eq_prod {d : ℕ} (t : ℝ) (k : Fin d → ℤ) :
    heatCoeff t k = ∏ j, Real.exp (-(4 * Real.pi ^ 2 * (((k j : ℤ) : ℝ) ^ 2) * t)) := by
  rw [heatCoeff, ← Real.exp_sum, freqSq]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]

theorem summable_heatCoeff {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Summable (heatCoeff (d := d) t) := by
  have h := hasSum_pi_prod (n := d)
    (fun _ n => Real.exp (-(4 * Real.pi ^ 2 * ((n : ℝ) ^ 2) * t)))
    (fun _ _ => (Real.exp_pos _).le) (fun _ => summable_gauss_int ht)
  exact h.summable.congr fun k => (heatCoeff_eq_prod t k).symm

theorem heatCoeff_pos {d : ℕ} (t : ℝ) (k : Fin d → ℤ) : 0 < heatCoeff t k := Real.exp_pos _

theorem heatCoeff_neg {d : ℕ} (t : ℝ) (k : Fin d → ℤ) : heatCoeff t (-k) = heatCoeff t k := by
  simp [heatCoeff, freqSq]

theorem summable_heat_series {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Torus d) :
    Summable fun k : Fin d → ℤ => (heatCoeff t k : ℂ) * UnitAddTorus.mFourier k x := by
  refine Summable.of_norm_bounded (summable_heatCoeff ht) fun k => ?_
  rw [norm_mul, norm_mFourier_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (heatCoeff_pos t k)]

theorem heatKernel_eq_tsum {d : ℕ} (t : Set.Ioi (0 : ℝ)) (x : Torus d) :
    (heatKernel d t x : ℂ) =
      ∑' k : Fin d → ℤ, (heatCoeff (t : ℝ) k : ℂ) * UnitAddTorus.mFourier k x := by
  have ht : 0 < (t : ℝ) := t.2
  have hs := summable_heat_series ht x
  set S := ∑' k : Fin d → ℤ, (heatCoeff (t : ℝ) k : ℂ) * UnitAddTorus.mFourier k x with hS
  have hre : S.re = heatKernel d t x := by
    rw [hS, Complex.re_tsum hs]
    simp only [Complex.re_ofReal_mul]
    rfl
  have him : S.im = 0 := by
    have h1 : S.im = ∑' k : Fin d → ℤ, heatCoeff t k * (UnitAddTorus.mFourier k x).im := by
      rw [hS, Complex.im_tsum hs]
      simp only [Complex.im_ofReal_mul]
    have h2 : S.im = -S.im := by
      rw [h1, ← tsum_neg, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
      congr 1
      funext k
      simp only [Equiv.neg_apply, heatCoeff_neg, UnitAddTorus.mFourier_neg, Complex.conj_im,
        mul_neg]
    linarith
  apply Complex.ext
  · simp [hre]
  · simp [him]


/-- Summability of the heat series (the content of the frozen `heatKernel_summable`). -/
theorem heatKernel_summable' (d : ℕ) (t : Set.Ioi (0 : ℝ)) (x : Torus d) :
    Summable fun k : Fin d → ℤ =>
      Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (t : ℝ))) * (UnitAddTorus.mFourier k x).re := by
  refine Summable.of_norm_bounded (summable_heatCoeff (d := d) t.2) fun k => ?_
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : |(UnitAddTorus.mFourier k x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (norm_mFourier_apply k x).le
  calc Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (t : ℝ))) * ‖(UnitAddTorus.mFourier k x).re‖
      ≤ Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (t : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left (by simpa using h1) (Real.exp_pos _).le
    _ = heatCoeff (t : ℝ) k := by rw [mul_one]; rfl

/-- Fourier coefficients of the heat kernel (the content of the frozen `heatKernel_fourierCoeff`). -/
theorem heatKernel_fourierCoeff' (d : ℕ) (t : Set.Ioi (0 : ℝ)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => (heatKernel d t x : ℂ)) k =
      (Real.exp (-(4 * Real.pi ^ 2 * freqSq k * (t : ℝ))) : ℂ) := by
  have ht : 0 < (t : ℝ) := t.2
  rw [mFourierCoeff_eq_integral_torusHaar]
  have hpt : ∀ x : Torus d, UnitAddTorus.mFourier (-k) x • (heatKernel d t x : ℂ) =
      ∑' n : Fin d → ℤ, (heatCoeff (t : ℝ) n : ℂ) *
        (UnitAddTorus.mFourier (-k) x * UnitAddTorus.mFourier n x) := by
    intro x
    rw [heatKernel_eq_tsum, smul_eq_mul, ← tsum_mul_left]
    congr 1; funext n; ring
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm (fun n => integrable_mFourier_mul _ k n)]
  · have hint : ∀ n : Fin d → ℤ, ∫ x, (heatCoeff (t : ℝ) n : ℂ) *
        (UnitAddTorus.mFourier (-k) x * UnitAddTorus.mFourier n x) ∂torusHaar d =
        if n = k then (heatCoeff (t : ℝ) n : ℂ) else 0 := by
      intro n
      simp_rw [← UnitAddTorus.mFourier_add]
      rw [integral_const_mul, integral_mFourier]
      by_cases h : n = k
      · simp [h]
      · have h' : ¬ (-k + n = 0) := fun h' => h (by
          have := congrArg (· + k) h'; simpa [add_comm, add_assoc] using this)
        simp [h, h']
    simp_rw [hint]
    rw [tsum_ite_eq]
    rfl
  · refine (summable_heatCoeff (d := d) ht).congr fun n => ?_
    have : ∀ x, ‖(heatCoeff (t : ℝ) n : ℂ) *
        (UnitAddTorus.mFourier (-k) x * UnitAddTorus.mFourier n x)‖ = heatCoeff (t : ℝ) n := by
      intro x
      rw [norm_mul, norm_mul, norm_mFourier_apply, norm_mFourier_apply, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (heatCoeff_pos (t : ℝ) n)]
      ring
    simp_rw [this]
    simp

end UniformLSI.Lib.Port
