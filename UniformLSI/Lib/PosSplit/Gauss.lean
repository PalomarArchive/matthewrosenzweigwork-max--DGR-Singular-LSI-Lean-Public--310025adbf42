module

public import Mathlib
public import UniformLSI.Lib.PosSplit.Defs
public import UniformLSI.Lib.Kernel.ThetaBounds
public import UniformLSI.Lib.Kernel.HeatBounds

/-!
# Gaussian bounds for the torus heat kernel and facts on the torus distance

* `torusDist` basic facts (nonnegativity, bound `d/4`, vanishing, symmetry, triangle inequality);
* `hk_lower`: `p_τ(x) ≥ (4πτ)^{-d/2} e^{-r²/(4τ)}` for all `τ > 0`;
* `hk_upper`: `p_τ(x) ≤ C τ^{-d/2} e^{-r²/(8τ)}` for `0 < τ ≤ 2`;
* `hk_le_large`: `p_τ(x) ≤ C` for `τ ≥ 1`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.Port

noncomputable section

variable {d : ℕ}

/-! ### the torus distance -/

theorem torusDist_nonneg (x : Torus d) : 0 ≤ torusDist x := Real.sqrt_nonneg _

theorem torusDist_sq (x : Torus d) : torusDist x ^ 2 = ∑ j, ‖x j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem norm_circle_le (y : UnitAddCircle) : ‖y‖ ≤ 1 / 2 := by
  have := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := y) one_ne_zero
  simpa using this

theorem torusDist_sq_le (x : Torus d) : torusDist x ^ 2 ≤ d / 4 := by
  rw [torusDist_sq]
  calc ∑ j, ‖x j‖ ^ 2 ≤ ∑ _j : Fin d, (1 / 2 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_circle_le _) 2
    _ = d / 4 := by simp; ring

theorem torusDist_eq_zero_iff (x : Torus d) : torusDist x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h2 : ∑ j, ‖x j‖ ^ 2 = 0 := by rw [← torusDist_sq, h]; norm_num
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖x j‖)).mp h2
    funext j
    have := this j (Finset.mem_univ j)
    simpa using this
  · rintro rfl
    simp [torusDist]

theorem torusDist_pos {x : Torus d} (hx : x ≠ 0) : 0 < torusDist x :=
  lt_of_le_of_ne (torusDist_nonneg x) (fun h => hx ((torusDist_eq_zero_iff x).mp h.symm))

theorem torusDist_neg (x : Torus d) : torusDist (-x) = torusDist x := by
  simp [torusDist]

theorem torusDist_add_le (x y : Torus d) : torusDist (x + y) ≤ torusDist x + torusDist y := by
  have key : ∀ z : Torus d, torusDist z = ‖(WithLp.toLp 2 (fun j => ‖z j‖) : EuclideanSpace ℝ (Fin d))‖ := by
    intro z
    rw [EuclideanSpace.norm_eq, torusDist]
    simp
  rw [key, key, key]
  calc ‖(WithLp.toLp 2 (fun j => ‖(x + y) j‖) : EuclideanSpace ℝ (Fin d))‖
      ≤ ‖(WithLp.toLp 2 (fun j => ‖x j‖) : EuclideanSpace ℝ (Fin d)) +
          (WithLp.toLp 2 (fun j => ‖y j‖) : EuclideanSpace ℝ (Fin d))‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
        simp only [Real.norm_eq_abs, abs_norm, PiLp.add_apply]
        have h1 : ‖(x + y) j‖ ≤ ‖x j‖ + ‖y j‖ := norm_add_le _ _
        have h2 : 0 ≤ ‖(x + y) j‖ := norm_nonneg _
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x j‖ + ‖y j‖)]
        exact pow_le_pow_left₀ h2 h1 2
    _ ≤ _ := norm_add_le _ _

/-! ### one-dimensional factor -/

theorem norm_eq_abs_of_lift {y : UnitAddCircle} {r : ℝ} (hy : (r : UnitAddCircle) = y)
    (hr : |r| ≤ 1 / 2) : ‖y‖ = |r| := by
  rw [← hy]
  exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using hr)

theorem theta1R_lower {τ : ℝ} (hτ : 0 < τ) (y : UnitAddCircle) :
    1 / Real.sqrt (4 * Real.pi * τ) * Real.exp (-(‖y‖ ^ 2 / (4 * τ))) ≤ theta1R τ y := by
  obtain ⟨r, hry, hr⟩ := exists_lift y
  have hn := norm_eq_abs_of_lift hry hr
  rw [hn, sq_abs, ← hry, theta1R_eq hτ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs := summable_gauss_shift r (by positivity : (0 : ℝ) < 4 * τ)
  have := hs.le_tsum 0 (fun n _ => (Real.exp_pos _).le)
  simpa using this

theorem theta1R_upper {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ 2) (y : UnitAddCircle) :
    theta1R τ y ≤ (∑' n : ℤ, Real.exp (-(((0 : ℝ) - n) ^ 2 / 64))) *
      (1 / Real.sqrt (4 * Real.pi * τ) * Real.exp (-(‖y‖ ^ 2 / (8 * τ)))) := by
  obtain ⟨r, hry, hr⟩ := exists_lift y
  have hn := norm_eq_abs_of_lift hry hr
  rw [hn, sq_abs, ← hry, theta1R_eq hτ]
  have hs1 := summable_gauss_shift r (by positivity : (0 : ℝ) < 4 * τ)
  have hs2 := summable_gauss_shift 0 (by norm_num : (0 : ℝ) < 64)
  have hsum : ∑' n : ℤ, Real.exp (-((r - n) ^ 2 / (4 * τ))) ≤
      Real.exp (-(r ^ 2 / (8 * τ))) * ∑' n : ℤ, Real.exp (-(((0 : ℝ) - n) ^ 2 / 64)) := by
    rw [← tsum_mul_left]
    refine hs1.tsum_le_tsum (fun n => ?_) (hs2.mul_left _)
    rw [← Real.exp_add, Real.exp_le_exp]
    have key : r ^ 2 / 2 + (n : ℝ) ^ 2 / 8 ≤ (r - n) ^ 2 := by
      by_cases hn0 : n = 0
      · subst hn0; simp; nlinarith [sq_nonneg r]
      · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        have hr' : |r| ≤ |(n : ℝ)| / 2 := by linarith
        have h3 : |(n : ℝ)| / 2 ≤ |(n : ℝ)| - |r| := by linarith
        have h4 : ((n : ℝ) ^ 2) / 4 ≤ (r - n) ^ 2 := by
          have : (|(n : ℝ)| / 2) ^ 2 ≤ (|(n : ℝ)| - |r|) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h3 2
          have h5 : (|(n : ℝ)| - |r|) ^ 2 ≤ (r - n) ^ 2 := by
            rw [← sq_abs (r - n)]
            refine pow_le_pow_left₀ (by linarith) ?_ 2
            have := abs_sub_abs_le_abs_sub (n : ℝ) r
            rw [abs_sub_comm] at this
            exact this
          nlinarith [sq_abs (n : ℝ)]
        have h6 : r ^ 2 ≤ (n : ℝ) ^ 2 / 4 := by
          have : |r| ^ 2 ≤ (|(n : ℝ)| / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hr' 2
          nlinarith [sq_abs r, sq_abs (n : ℝ)]
        nlinarith
    have e1 : r ^ 2 / (8 * τ) + (0 - (n : ℝ)) ^ 2 / 64 ≤ (r - n) ^ 2 / (4 * τ) := by
      have a1 : r ^ 2 / (8 * τ) = (r ^ 2 / 2) / (4 * τ) := by field_simp; ring
      have a2 : (0 - (n : ℝ)) ^ 2 / 64 ≤ ((n : ℝ) ^ 2 / 8) / (4 * τ) := by
        rw [zero_sub, neg_sq, div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
        have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
        nlinarith
      calc r ^ 2 / (8 * τ) + (0 - (n : ℝ)) ^ 2 / 64
          ≤ (r ^ 2 / 2) / (4 * τ) + ((n : ℝ) ^ 2 / 8) / (4 * τ) := by rw [a1]; linarith
        _ = (r ^ 2 / 2 + (n : ℝ) ^ 2 / 8) / (4 * τ) := by ring
        _ ≤ (r - n) ^ 2 / (4 * τ) := by gcongr
    linarith
  calc 1 / Real.sqrt (4 * Real.pi * τ) * ∑' n : ℤ, Real.exp (-((r - n) ^ 2 / (4 * τ)))
      ≤ 1 / Real.sqrt (4 * Real.pi * τ) * (Real.exp (-(r ^ 2 / (8 * τ))) *
          ∑' n : ℤ, Real.exp (-(((0 : ℝ) - n) ^ 2 / 64))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-! ### the `d`-dimensional kernel -/

/-- the Gaussian constant. -/
def gaussC (d : ℕ) : ℝ := ((∑' n : ℤ, Real.exp (-(((0 : ℝ) - n) ^ 2 / 64))) ^ d) *
  (4 * Real.pi) ^ (-((d : ℝ) / 2))

theorem gaussC_pos (d : ℕ) : 0 < gaussC d := by
  unfold gaussC
  have hs2 := summable_gauss_shift 0 (by norm_num : (0 : ℝ) < 64)
  have h0 : 0 < ∑' n : ℤ, Real.exp (-(((0 : ℝ) - n) ^ 2 / 64)) :=
    hs2.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  positivity

theorem inv_sqrt_pow {τ : ℝ} (hτ : 0 < τ) (d : ℕ) :
    (1 / Real.sqrt (4 * Real.pi * τ)) ^ d = (4 * Real.pi) ^ (-((d : ℝ) / 2)) * τ ^ (-((d : ℝ) / 2)) := by
  have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
  rw [one_div, ← Real.rpow_neg_one, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow h4.le hτ.le]
  congr 2 <;> ring

theorem hk_eq_prod (τ : ℝ) (hτ : 0 < τ) (x : Torus d) :
    hk d τ x = ∏ j, theta1R τ (x j) := by
  have := heatKernel_eq_prod (d := d) ⟨τ, hτ⟩ x
  exact this

/-- lower Gaussian bound, all times. -/
theorem hk_lower {τ : ℝ} (hτ : 0 < τ) (x : Torus d) :
    (4 * Real.pi) ^ (-((d : ℝ) / 2)) * τ ^ (-((d : ℝ) / 2)) *
      Real.exp (-(torusDist x ^ 2 / (4 * τ))) ≤ hk d τ x := by
  rw [hk_eq_prod τ hτ x]
  have h1 : ∏ j, (1 / Real.sqrt (4 * Real.pi * τ) * Real.exp (-(‖x j‖ ^ 2 / (4 * τ)))) ≤
      ∏ j, theta1R τ (x j) :=
    Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => theta1R_lower hτ (x j))
  refine le_trans (le_of_eq ?_) h1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_sqrt_pow hτ, ← Real.exp_sum]
  have e : (∑ j, -(‖x j‖ ^ 2 / (4 * τ))) = -(torusDist x ^ 2 / (4 * τ)) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, torusDist_sq]
  rw [e]

/-- upper Gaussian bound for `τ ≤ 2`. -/
theorem hk_upper {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ 2) (x : Torus d) :
    hk d τ x ≤ gaussC d * τ ^ (-((d : ℝ) / 2)) * Real.exp (-(torusDist x ^ 2 / (8 * τ))) := by
  rw [hk_eq_prod τ hτ x]
  have h1 : ∏ j, theta1R τ (x j) ≤ ∏ j, ((∑' n : ℤ, Real.exp (-(((0 : ℝ) - n) ^ 2 / 64))) *
      (1 / Real.sqrt (4 * Real.pi * τ) * Real.exp (-(‖x j‖ ^ 2 / (8 * τ))))) :=
    Finset.prod_le_prod₀ (fun j _ => (theta1R_pos hτ _).le) (fun j _ => theta1R_upper hτ hτ2 (x j))
  refine h1.trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, inv_sqrt_pow hτ, ← Real.exp_sum]
  have e : (∑ j, -(‖x j‖ ^ 2 / (8 * τ))) = -(torusDist x ^ 2 / (8 * τ)) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, torusDist_sq]
  rw [e, gaussC]
  ring

/-- bounded for large times. -/
theorem hk_le_large {τ : ℝ} (hτ : 1 ≤ τ) (x : Torus d) :
    hk d τ x ≤ 1 + ∑' k, tailCoeff (d := d) 1 k := by
  have hτ0 : 0 < τ := by linarith
  have h1 := abs_hk_sub_one_le hτ0 x
  have h2 : ∑' k, tailCoeff (d := d) τ k ≤ ∑' k, tailCoeff (d := d) 1 k := by
    refine (tsum_tailCoeff_le one_pos hτ).trans ?_
    have : Real.exp (-(4 * Real.pi ^ 2 * (τ - 1))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ 4 * Real.pi ^ 2 * (τ - 1) := by
        have : 0 ≤ τ - 1 := by linarith
        positivity
      linarith
    have hT : 0 ≤ ∑' k, tailCoeff (d := d) 1 k := tsum_nonneg (tailCoeff_nonneg 1)
    nlinarith
  have := (abs_le.mp (h1.trans h2)).2
  linarith

theorem tailTsum_nonneg (d : ℕ) : 0 ≤ ∑' k, tailCoeff (d := d) 1 k :=
  tsum_nonneg (tailCoeff_nonneg 1)

end

end UniformLSI.Lib.PosSplit
