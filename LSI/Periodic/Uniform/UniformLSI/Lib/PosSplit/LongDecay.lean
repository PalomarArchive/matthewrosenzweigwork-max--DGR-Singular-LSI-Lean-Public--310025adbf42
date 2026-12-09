module

public import Mathlib
public import UniformLSI.Lib.PosSplit.LongKernel

/-!
# Exponential decay of the Fourier multipliers of `K_R`

`I_k = ∫ t^β (1 - w_R(t)) e^{-4π²|k|²t} dt ≤ C e^{-b |k|₁}` (`b = 2πR/d`), obtained from
`1 - w_R(t) ≤ p e^{-R²/t}` and the AM-GM bound `R²/t + θ²t/4 ≥ Rθ`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.Port

noncomputable section

variable {d : ℕ}

/-- `ℓ¹` norm of a frequency. -/
def lone (k : Fin d → ℤ) : ℝ := ∑ j, |((k j : ℤ) : ℝ)|

/-- the weight `t^β (1 - w_R(t))`. -/
def longWeight (d : ℕ) (s : ℝ) (p : ℕ) (R : ℝ) (u : ℝ) : ℝ :=
  u ^ (((d : ℝ) - s) / 2 - 1) * (1 - wR p R u)

/-- the unnormalized multiplier. -/
def longI (d : ℕ) (s : ℝ) (p : ℕ) (R : ℝ) (k : Fin d → ℤ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), longWeight d s p R u * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * u))

theorem longWeight_nonneg {s : ℝ} {p : ℕ} {R u : ℝ} (hu : 0 < u) : 0 ≤ longWeight d s p R u :=
  mul_nonneg (Real.rpow_pos_of_pos hu _).le (one_sub_wR_nonneg hu)

theorem longI_nonneg {s : ℝ} (p : ℕ) (R : ℝ) (k : Fin d → ℤ) : 0 ≤ longI d s p R k :=
  setIntegral_nonneg measurableSet_Ioi fun _ hu =>
    mul_nonneg (longWeight_nonneg hu) (Real.exp_pos _).le

theorem longCoeff_eq {s a : ℝ} {p : ℕ} {R : ℝ} {k : Fin d → ℤ} :
    longCoeff d s a p R k = kappa d s a * longI d s p R k := rfl

theorem one_sub_wR_le {p : ℕ} {R u : ℝ} (hu : 0 < u) :
    1 - wR p R u ≤ p * Real.exp (-(R ^ 2 / u)) := by
  have hx : 0 ≤ Real.exp (-(R ^ 2 / u)) := (Real.exp_pos _).le
  have h1 := one_add_mul_le_pow (a := -Real.exp (-(R ^ 2 / u))) (by
    have : Real.exp (-(R ^ 2 / u)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ R ^ 2 / u := by positivity
      linarith)
    linarith) p
  unfold wR
  have : (1 + -Real.exp (-(R ^ 2 / u))) = 1 - Real.exp (-(R ^ 2 / u)) := by ring
  rw [this] at h1
  nlinarith

/-- AM-GM: `R²/u + θ²u/4 ≥ Rθ`. -/
theorem amgm_exp {R θ u : ℝ} (hu : 0 < u) :
    R * θ ≤ R ^ 2 / u + θ ^ 2 * u / 4 := by
  have h : 0 ≤ (R - θ * u / 2) ^ 2 := sq_nonneg _
  have : R ^ 2 / u + θ ^ 2 * u / 4 - R * θ = (R - θ * u / 2) ^ 2 / u := by
    field_simp
    ring
  have h2 : 0 ≤ (R - θ * u / 2) ^ 2 / u := by positivity
  linarith

theorem longWeight_mul_exp_le {s : ℝ} {p : ℕ} {R θ u : ℝ} (hu : 0 < u) :
    longWeight d s p R u * Real.exp (-(θ ^ 2 * u)) ≤
      p * Real.exp (-(R * θ)) * (u ^ (((d : ℝ) - s) / 2 - 1) * Real.exp (-((3 / 4 * θ ^ 2) * u))) := by
  have hpos : 0 < u ^ (((d : ℝ) - s) / 2 - 1) := Real.rpow_pos_of_pos hu _
  have h1 := one_sub_wR_le (p := p) (R := R) hu
  have h2 : Real.exp (-(R ^ 2 / u)) * Real.exp (-(θ ^ 2 * u)) ≤
      Real.exp (-(R * θ)) * Real.exp (-((3 / 4 * θ ^ 2) * u)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have := amgm_exp (R := R) (θ := θ) hu
    nlinarith
  unfold longWeight
  calc u ^ (((d : ℝ) - s) / 2 - 1) * (1 - wR p R u) * Real.exp (-(θ ^ 2 * u))
      ≤ u ^ (((d : ℝ) - s) / 2 - 1) * (p * Real.exp (-(R ^ 2 / u))) * Real.exp (-(θ ^ 2 * u)) := by
        gcongr
    _ = p * u ^ (((d : ℝ) - s) / 2 - 1) *
          (Real.exp (-(R ^ 2 / u)) * Real.exp (-(θ ^ 2 * u))) := by ring
    _ ≤ p * u ^ (((d : ℝ) - s) / 2 - 1) *
          (Real.exp (-(R * θ)) * Real.exp (-((3 / 4 * θ ^ 2) * u))) := by
        gcongr
    _ = _ := by ring

/-- Gamma integral bound for the multiplier. -/
theorem longI_le {s : ℝ} (hsd : s < d) (p : ℕ) (R : ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) :
    longI d s p R k ≤ p * Real.exp (-(R * Real.sqrt (4 * Real.pi ^ 2 * freqSq k))) *
      ((1 / (3 / 4 * (4 * Real.pi ^ 2 * freqSq k))) ^ (((d : ℝ) - s) / 2) *
        Real.Gamma (((d : ℝ) - s) / 2)) := by
  have hβ := beta_gt (d := d) hsd
  have hα : 0 < ((d : ℝ) - s) / 2 := by linarith
  have hf : 1 ≤ freqSq k := one_le_freqSq hk
  set θ := Real.sqrt (4 * Real.pi ^ 2 * freqSq k) with hθ
  have hθ2 : θ ^ 2 = 4 * Real.pi ^ 2 * freqSq k := Real.sq_sqrt (by positivity)
  have hr : 0 < 3 / 4 * θ ^ 2 := by rw [hθ2]; positivity
  have hint : IntegrableOn (fun u : ℝ => u ^ (((d : ℝ) - s) / 2 - 1) *
      Real.exp (-((3 / 4 * θ ^ 2) * u))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp hβ hr
  have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi hα hr
  unfold longI
  calc ∫ u in Set.Ioi (0 : ℝ), longWeight d s p R u * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * u))
      ≤ ∫ u in Set.Ioi (0 : ℝ), p * Real.exp (-(R * θ)) *
          (u ^ (((d : ℝ) - s) / 2 - 1) * Real.exp (-((3 / 4 * θ ^ 2) * u))) := by
        refine integral_mono_of_nonneg ?_ (hint.const_mul _) ?_
        · exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
            mul_nonneg (longWeight_nonneg hu) (Real.exp_pos _).le
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
          have := longWeight_mul_exp_le (d := d) (s := s) (p := p) (R := R) (θ := θ) hu
          have e : 4 * Real.pi ^ 2 * freqSq k * u = θ ^ 2 * u := by rw [hθ2]
          beta_reduce
          rw [e]
          exact this
    _ = _ := by
        rw [integral_const_mul, hG, hθ2]

theorem lone_nonneg (k : Fin d → ℤ) : 0 ≤ lone k := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem lone_sq_le (k : Fin d → ℤ) : lone k ^ 2 ≤ d * freqSq k := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
    (f := fun j => |((k j : ℤ) : ℝ)|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
  exact h

/-- the exponential decay of the multiplier. -/
theorem longI_le_exp {s : ℝ} (hsd : s < d) (p : ℕ) {R : ℝ} (hR : 0 < R) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin d → ℤ, k ≠ 0 →
      longI d s p R k ≤ C * Real.exp (-(R * (2 * Real.pi / d) * lone k)) := by
  have hα : 0 < ((d : ℝ) - s) / 2 := by have := hsd; linarith
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set C := p * ((1 / (3 * Real.pi ^ 2)) ^ (((d : ℝ) - s) / 2) * Real.Gamma (((d : ℝ) - s) / 2))
    with hC
  refine ⟨C, by positivity, fun k hk => ?_⟩
  have h1 := longI_le hsd p R hk
  have hf : 1 ≤ freqSq k := one_le_freqSq hk
  have hΓ : 0 ≤ Real.Gamma (((d : ℝ) - s) / 2) := (Real.Gamma_pos_of_pos hα).le
  -- the power factor
  have hpow : (1 / (3 / 4 * (4 * Real.pi ^ 2 * freqSq k))) ^ (((d : ℝ) - s) / 2) ≤
      (1 / (3 * Real.pi ^ 2)) ^ (((d : ℝ) - s) / 2) := by
    refine Real.rpow_le_rpow (by positivity) ?_ hα.le
    rw [one_div_le_one_div (by positivity) (by positivity)]
    nlinarith [Real.pi_pos, sq_nonneg Real.pi]
  -- the exponential factor
  have hθ : R * (2 * Real.pi / d) * lone k ≤ R * Real.sqrt (4 * Real.pi ^ 2 * freqSq k) := by
    have hl := lone_sq_le k
    have hlz := lone_nonneg k
    have h2 : (2 * Real.pi / d * lone k) ^ 2 ≤ 4 * Real.pi ^ 2 * freqSq k := by
      have : (2 * Real.pi / d * lone k) ^ 2 = 4 * Real.pi ^ 2 * (lone k ^ 2 / d ^ 2) := by
        field_simp
        ring
      rw [this]
      have : lone k ^ 2 / d ^ 2 ≤ freqSq k := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [freqSq_nonneg k]
      nlinarith [Real.pi_pos, sq_nonneg Real.pi]
    have h3 : 2 * Real.pi / d * lone k ≤ Real.sqrt (4 * Real.pi ^ 2 * freqSq k) :=
      (le_abs_self _).trans (Real.abs_le_sqrt h2)
    calc R * (2 * Real.pi / d) * lone k = R * (2 * Real.pi / d * lone k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hR.le
  refine h1.trans ?_
  have hE : Real.exp (-(R * Real.sqrt (4 * Real.pi ^ 2 * freqSq k))) ≤
      Real.exp (-(R * (2 * Real.pi / d) * lone k)) := Real.exp_le_exp.mpr (by linarith)
  calc (p : ℝ) * Real.exp (-(R * Real.sqrt (4 * Real.pi ^ 2 * freqSq k))) *
        ((1 / (3 / 4 * (4 * Real.pi ^ 2 * freqSq k))) ^ (((d : ℝ) - s) / 2) *
          Real.Gamma (((d : ℝ) - s) / 2))
      ≤ p * Real.exp (-(R * (2 * Real.pi / d) * lone k)) *
          ((1 / (3 * Real.pi ^ 2)) ^ (((d : ℝ) - s) / 2) * Real.Gamma (((d : ℝ) - s) / 2)) := by
        gcongr
    _ = _ := by rw [hC]; ring

end

end UniformLSI.Lib.PosSplit
