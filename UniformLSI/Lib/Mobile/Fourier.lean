module

public import Mathlib
public import UniformLSI.Lib.Mobile.FourierCalc
public import UniformLSI.Lib.Mobile.Poisson
public import UniformLSI.Lib.PosSplit.LongSmooth

/-!
# The Fourier part of the heat kernel for large times
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

/-- The linear functional `z ↦ 2π ⟪k, z⟫` on Euclidean space. -/
def ellE {d : ℕ} (k : Fin d → ℤ) : Eucl d →L[ℝ] ℝ := (2 * Real.pi) • innerSL ℝ (nE k)

theorem ellE_apply {d : ℕ} (k : Fin d → ℤ) (z : Eucl d) :
    ellE k z = ellK k (fun j => z j) := by
  rw [ellK_apply]
  simp only [ellE, smul_apply, innerSL_apply_apply, smul_eq_mul]
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [nE, mul_comm]

theorem norm_ellE_le {d : ℕ} (k : Fin d → ℤ) : ‖ellE k‖ ≤ 2 * Real.pi * ‖nE k‖ := by
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [innerSL_apply_norm, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem freqSq_eq_norm_sq {d : ℕ} (k : Fin d → ℤ) : freqSq k = ‖nE k‖ ^ 2 := by
  rw [norm_sq_nE]; rfl

theorem lone_le_freqSq {d : ℕ} (k : Fin d → ℤ) : lone k ≤ freqSq k := by
  unfold lone freqSq
  refine Finset.sum_le_sum fun j _ => ?_
  have h : ∀ m : ℤ, |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      rw [← sq_abs]; nlinarith [abs_nonneg (m : ℝ)]
  exact h _

theorem norm_nE_le_freqSq {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : ‖nE k‖ ≤ freqSq k := by
  have h1 : 1 ≤ freqSq k := Lib.Kernel.one_le_freqSq hk
  have h2 : 0 ≤ ‖nE k‖ := norm_nonneg _
  rw [freqSq_eq_norm_sq] at h1 ⊢
  nlinarith

/-- the nonzero Fourier modes -/
def fterm {d : ℕ} (τ : ℝ) (k : Fin d → ℤ) : Eucl d → ℝ :=
  fun z => if k = 0 then 0 else Real.exp (-(4 * Real.pi ^ 2 * freqSq k * τ)) * Real.cos (ellE k z)

theorem contDiff_fterm {d : ℕ} (τ : ℝ) (k : Fin d → ℤ) : ContDiff ℝ 2 (fterm τ k) := by
  by_cases hk : k = 0
  · have h0 : fterm τ k = fun _ => 0 := by funext z; simp [fterm, hk]
    rw [h0]; exact contDiff_const
  · have h0 : fterm τ k = fun z => Real.exp (-(4 * Real.pi ^ 2 * freqSq k * τ)) *
        Real.cos (ellE k z) := by funext z; simp [fterm, hk]
    rw [h0]
    exact (contDiff_cosTerm (ellE k) _).of_le (by norm_num)

theorem pow_exp_le (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
    x ^ j * Real.exp (-(4 * Real.pi ^ 2 * x)) ≤ C * Real.exp (-(2 * Real.pi ^ 2 * x)) := by
  have hp : 0 < 2 * Real.pi ^ 2 := by positivity
  refine ⟨(j.factorial : ℝ) / (2 * Real.pi ^ 2) ^ j, by positivity, fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp (2 * Real.pi ^ 2 * x) (by positivity) j
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [div_le_iff₀ hfac] at h
  have e : Real.exp (-(4 * Real.pi ^ 2 * x)) =
      Real.exp (-(2 * Real.pi ^ 2 * x)) * Real.exp (-(2 * Real.pi ^ 2 * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp : Real.exp (2 * Real.pi ^ 2 * x) * Real.exp (-(2 * Real.pi ^ 2 * x)) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : (2 * Real.pi ^ 2 * x) ^ j * Real.exp (-(2 * Real.pi ^ 2 * x)) ≤ j.factorial := by
    calc (2 * Real.pi ^ 2 * x) ^ j * Real.exp (-(2 * Real.pi ^ 2 * x))
        ≤ (Real.exp (2 * Real.pi ^ 2 * x) * j.factorial) * Real.exp (-(2 * Real.pi ^ 2 * x)) := by
          gcongr
      _ = j.factorial := by rw [mul_right_comm, hexp, one_mul]
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc x ^ j * (Real.exp (-(2 * Real.pi ^ 2 * x)) * Real.exp (-(2 * Real.pi ^ 2 * x))) *
        (2 * Real.pi ^ 2) ^ j
      = ((2 * Real.pi ^ 2 * x) ^ j * Real.exp (-(2 * Real.pi ^ 2 * x))) *
          Real.exp (-(2 * Real.pi ^ 2 * x)) := by rw [mul_pow]; ring
    _ ≤ j.factorial * Real.exp (-(2 * Real.pi ^ 2 * x)) := by gcongr
    _ = _ := by ring

/-- majorant coefficients -/
def mfour {d : ℕ} (j : ℕ) (k : Fin d → ℤ) : ℝ :=
  (2 * Real.pi * freqSq k) ^ j * Real.exp (-(4 * Real.pi ^ 2 * freqSq k))

theorem mfour_nonneg {d : ℕ} (j : ℕ) (k : Fin d → ℤ) : 0 ≤ mfour j k := by
  unfold mfour
  have : 0 ≤ freqSq k := Lib.Kernel.freqSq_nonneg k
  positivity

theorem summable_mfour {d : ℕ} (j : ℕ) : Summable (mfour (d := d) j) := by
  obtain ⟨C, hC0, hC⟩ := pow_exp_le j
  have hs := (summable_prod_exp_neg (d := d) (a := 2 * Real.pi ^ 2) (by positivity)).mul_left
    ((2 * Real.pi) ^ j * C)
  refine Summable.of_nonneg_of_le (mfour_nonneg j) (fun k => ?_) hs
  have hf := Lib.Kernel.freqSq_nonneg k
  have h1 := hC (freqSq k) hf
  have h2 : Real.exp (-(2 * Real.pi ^ 2 * freqSq k)) ≤ Real.exp (-(2 * Real.pi ^ 2 * lone k)) := by
    apply Real.exp_le_exp.mpr
    have := lone_le_freqSq k
    nlinarith [Real.pi_pos]
  unfold mfour
  rw [mul_pow, mul_assoc]
  calc (2 * Real.pi) ^ j * (freqSq k ^ j * Real.exp (-(4 * Real.pi ^ 2 * freqSq k)))
      ≤ (2 * Real.pi) ^ j * (C * Real.exp (-(2 * Real.pi ^ 2 * freqSq k))) := by gcongr
    _ ≤ (2 * Real.pi) ^ j * (C * Real.exp (-(2 * Real.pi ^ 2 * lone k))) := by gcongr
    _ = _ := by ring

theorem exp_decay_aux {f τ : ℝ} (hf : 1 ≤ f) (hτ : 1 ≤ τ) :
    Real.exp (-(4 * Real.pi ^ 2 * f * τ)) ≤
      Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * Real.exp (-(4 * Real.pi ^ 2 * f)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hτ), Real.pi_pos,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hτ)) (sq_nonneg Real.pi)]

theorem fterm_bounds {d : ℕ} {τ : ℝ} (hτ : 1 ≤ τ) (k : Fin d → ℤ) (z : Eucl d) :
    ‖fterm τ k z‖ ≤ Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * mfour 0 k ∧
    ‖fderiv ℝ (fterm τ k) z‖ ≤ Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * mfour 1 k ∧
    ‖fderiv ℝ (fderiv ℝ (fterm τ k)) z‖ ≤ Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * mfour 2 k := by
  by_cases hk : k = 0
  · have h0 : fterm τ k = fun _ => 0 := by funext z; simp [fterm, hk]
    rw [h0]
    have hm : ∀ j, 0 ≤ Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * mfour (d := d) j k :=
      fun j => mul_nonneg (Real.exp_pos _).le (mfour_nonneg j k)
    refine ⟨?_, ?_, ?_⟩
    · simpa using hm 0
    · simpa using hm 1
    · have : fderiv ℝ (fderiv ℝ (fun _ : Eucl d => (0 : ℝ))) = fun _ => 0 := by
        funext z; simp
      rw [this]
      refine le_trans (le_of_eq ?_) (hm 2)
      simp [ContinuousLinearMap.opNorm_zero]
  · have hf1 : 1 ≤ freqSq k := Lib.Kernel.one_le_freqSq hk
    have hE : Real.exp (-(4 * Real.pi ^ 2 * freqSq k * τ)) ≤
        Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * Real.exp (-(4 * Real.pi ^ 2 * freqSq k)) :=
      exp_decay_aux hf1 hτ
    have hfe : fterm τ k = fun z => Real.exp (-(4 * Real.pi ^ 2 * freqSq k * τ)) *
        Real.cos (ellE k z) := by
      funext z; simp [fterm, hk]
    set c0 := Real.exp (-(4 * Real.pi ^ 2 * freqSq k * τ)) with hc0
    have hc0pos : 0 < c0 := Real.exp_pos _
    have hℓ : ‖ellE k‖ ≤ 2 * Real.pi * freqSq k :=
      (norm_ellE_le k).trans (by gcongr; exact norm_nE_le_freqSq hk)
    have hℓ0 : 0 ≤ ‖ellE k‖ := norm_nonneg _
    set E := Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) with hEdef
    have hEpos : 0 < E := Real.exp_pos _
    rw [hfe]
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc0pos]
      have := Real.abs_cos_le_one (ellE k z)
      calc c0 * |Real.cos (ellE k z)| ≤ c0 * 1 := by gcongr
        _ ≤ E * Real.exp (-(4 * Real.pi ^ 2 * freqSq k)) := by simpa using hE
        _ = E * mfour 0 k := by simp [mfour]
    · refine (norm_fderiv_cosTerm (ellE k) c0 z).trans ?_
      rw [abs_of_pos hc0pos]
      calc c0 * ‖ellE k‖ ≤ (E * Real.exp (-(4 * Real.pi ^ 2 * freqSq k))) *
            (2 * Real.pi * freqSq k) := by gcongr
        _ = E * mfour 1 k := by simp [mfour]; ring
    · refine (norm_fderiv2_cosTerm (ellE k) c0 z).trans ?_
      rw [abs_of_pos hc0pos]
      calc c0 * ‖ellE k‖ ^ 2 ≤ (E * Real.exp (-(4 * Real.pi ^ 2 * freqSq k))) *
            (2 * Real.pi * freqSq k) ^ 2 := by gcongr
        _ = E * mfour 2 k := by simp [mfour]; ring

theorem summable_fterm {d : ℕ} {τ : ℝ} (hτ : 1 ≤ τ) (z : Eucl d) :
    Summable (fun k : Fin d → ℤ => fterm τ k z) := by
  refine Summable.of_norm_bounded
    ((summable_mfour (d := d) 0).mul_left (Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))))) fun k => ?_
  exact (fterm_bounds hτ k z).1

/-- The Fourier part of the heat kernel. -/
def Pfour (d : ℕ) (τ : ℝ) (z : Eucl d) : ℝ := ∑' k : Fin d → ℤ, fterm τ k z

theorem hk_liftE_fourier (d : ℕ) {τ : ℝ} (hτ : 1 ≤ τ) (z : Eucl d) :
    Lib.Kernel.hk d τ (liftE d z) = 1 + Pfour d τ z := by
  unfold Lib.Kernel.hk Pfour
  have hT : ∀ k : Fin d → ℤ, Real.exp (-(4 * Real.pi ^ 2 * freqSq k * τ)) *
      (UnitAddTorus.mFourier k (liftE d z)).re =
      (if k = 0 then (1 : ℝ) else 0) + fterm τ k z := by
    intro k
    have hre : (UnitAddTorus.mFourier k (liftE d z)).re = Real.cos (ellE k z) := by
      rw [ellE_apply]; exact re_mFourier_lift k (fun j => z j)
    rw [hre]
    by_cases hk : k = 0
    · subst hk
      simp [fterm, Lib.Kernel.freqSq_zero, ellE_apply, ellK_apply]
    · simp [fterm, hk]
  simp_rw [hT]
  rw [(hasSum_ite_eq (0 : Fin d → ℤ) (1 : ℝ)).summable.tsum_add (summable_fterm hτ z)]
  rw [tsum_ite_eq]

theorem Pfour_c2 (d : ℕ) {τ : ℝ} (hτ : 1 ≤ τ) :
    ∀ z : Eucl d, DifferentiableAt ℝ (Pfour d τ) z ∧
      DifferentiableAt ℝ (fderiv ℝ (Pfour d τ)) z ∧
      ‖Pfour d τ z‖ ≤ Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * ∑' k, mfour (d := d) 0 k ∧
      ‖fderiv ℝ (Pfour d τ) z‖ ≤ Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * ∑' k, mfour (d := d) 1 k ∧
      ‖fderiv ℝ (fderiv ℝ (Pfour d τ)) z‖ ≤
        Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * ∑' k, mfour (d := d) 2 k := by
  intro z
  have key := tsum_c2 (U := Set.univ) isOpen_univ isPreconnected_univ (Set.mem_univ z)
    (fun k => fterm τ k)
    (fun k => Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * mfour (d := d) 0 k)
    (fun k => Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * mfour (d := d) 1 k)
    (fun k => Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) * mfour (d := d) 2 k)
    ((summable_mfour 0).mul_left _) ((summable_mfour 1).mul_left _) ((summable_mfour 2).mul_left _)
    (contDiff_fterm τ)
    (fun k z _ => (fterm_bounds hτ k z).1) (fun k z _ => (fterm_bounds hτ k z).2.1)
    (fun k z _ => (fterm_bounds hτ k z).2.2) z (Set.mem_univ z)
  rw [tsum_mul_left, tsum_mul_left, tsum_mul_left] at key
  exact key

end

end UniformLSI.Lib.Mobile
