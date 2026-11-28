import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# `prop:whole-tail#log-max-consequences`

Source L2233–L2247.  For radii `R : Fin N → ℝ`, a rate `a > 0`,
`W = ∑ᵢ e^{a Rᵢ}`, `pᵢ = e^{a Rᵢ}/W`, `A_N = ∑ᵢ pᵢ Rᵢ`:
`log W = a A_N - ∑ pᵢ log pᵢ`, `-∑ pᵢ log pᵢ ≤ log N`, hence `log (W/N) ≤ a A_N` and
`Rᵢ ≤ a⁻¹ log W ≤ A_N + a⁻¹ log N` for every `i`.
-/

namespace RieszPoincare.WholeTail

open Finset

variable {N : ℕ}

/-- `W = ∑ᵢ e^{a Rᵢ}`. -/
noncomputable def softmaxNorm (a : ℝ) (R : Fin N → ℝ) : ℝ := ∑ i, Real.exp (a * R i)

/-- `pᵢ = e^{a Rᵢ} / W`. -/
noncomputable def softmaxWeight (a : ℝ) (R : Fin N → ℝ) (i : Fin N) : ℝ :=
  Real.exp (a * R i) / softmaxNorm a R

/-- `A_N = ∑ᵢ pᵢ Rᵢ`. -/
noncomputable def softmaxMean (a : ℝ) (R : Fin N → ℝ) : ℝ :=
  ∑ i, softmaxWeight a R i * R i

lemma softmaxNorm_pos (hN : 0 < N) (a : ℝ) (R : Fin N → ℝ) : 0 < softmaxNorm a R := by
  unfold softmaxNorm
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hN⟩, mem_univ _⟩

lemma softmaxWeight_pos (hN : 0 < N) (a : ℝ) (R : Fin N → ℝ) (i : Fin N) :
    0 < softmaxWeight a R i :=
  div_pos (Real.exp_pos _) (softmaxNorm_pos hN a R)

lemma sum_softmaxWeight (hN : 0 < N) (a : ℝ) (R : Fin N → ℝ) :
    ∑ i, softmaxWeight a R i = 1 := by
  unfold softmaxWeight
  rw [← Finset.sum_div]
  exact div_self (a := softmaxNorm a R) (softmaxNorm_pos hN a R).ne'

lemma log_softmaxWeight (hN : 0 < N) (a : ℝ) (R : Fin N → ℝ) (i : Fin N) :
    Real.log (softmaxWeight a R i) = a * R i - Real.log (softmaxNorm a R) := by
  unfold softmaxWeight
  rw [Real.log_div (Real.exp_pos _).ne' (softmaxNorm_pos hN a R).ne', Real.log_exp]

/-- Exact identity `log W = a A_N - ∑ pᵢ log pᵢ`. -/
theorem log_softmaxNorm_eq (hN : 0 < N) (a : ℝ) (R : Fin N → ℝ) :
    Real.log (softmaxNorm a R)
      = a * softmaxMean a R - ∑ i, softmaxWeight a R i * Real.log (softmaxWeight a R i) := by
  simp_rw [log_softmaxWeight hN, mul_sub, Finset.sum_sub_distrib, softmaxMean, Finset.mul_sum,
    ← Finset.sum_mul, sum_softmaxWeight hN, one_mul]
  have : ∀ i, softmaxWeight a R i * (a * R i) = a * (softmaxWeight a R i * R i) := fun i => by ring
  simp_rw [this]
  ring

/-- Entropy bound `-∑ pᵢ log pᵢ ≤ log N`. -/
theorem neg_sum_mul_log_softmaxWeight_le (hN : 0 < N) (a : ℝ) (R : Fin N → ℝ) :
    -∑ i, softmaxWeight a R i * Real.log (softmaxWeight a R i) ≤ Real.log N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  -- `∑ pᵢ log(1/(N pᵢ)) ≤ ∑ pᵢ (1/(N pᵢ) - 1) = 0`
  have key : ∀ i, softmaxWeight a R i * Real.log ((N : ℝ)⁻¹ * (softmaxWeight a R i)⁻¹)
      ≤ (N : ℝ)⁻¹ - softmaxWeight a R i := by
    intro i
    have hp := softmaxWeight_pos hN a R i
    have h := Real.log_le_sub_one_of_pos (x := (N : ℝ)⁻¹ * (softmaxWeight a R i)⁻¹)
      (by positivity)
    calc softmaxWeight a R i * Real.log ((N : ℝ)⁻¹ * (softmaxWeight a R i)⁻¹)
        ≤ softmaxWeight a R i * ((N : ℝ)⁻¹ * (softmaxWeight a R i)⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left h hp.le
      _ = (N : ℝ)⁻¹ - softmaxWeight a R i := by field_simp
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin N))) => key i
  rw [Finset.sum_sub_distrib, sum_softmaxWeight hN, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hNr.ne', sub_self] at hsum
  have hrw : ∀ i, softmaxWeight a R i * Real.log ((N : ℝ)⁻¹ * (softmaxWeight a R i)⁻¹)
      = -(softmaxWeight a R i * Real.log (softmaxWeight a R i))
        - softmaxWeight a R i * Real.log N := by
    intro i
    have hp := softmaxWeight_pos hN a R i
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_inv]
    ring
  simp_rw [hrw, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_softmaxWeight hN, one_mul,
    Finset.sum_neg_distrib] at hsum
  linarith

/-- `log (W/N) ≤ a A_N`. -/
theorem log_softmaxNorm_div_le (hN : 0 < N) (a : ℝ) (R : Fin N → ℝ) :
    Real.log (softmaxNorm a R / N) ≤ a * softmaxMean a R := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.log_div (softmaxNorm_pos hN a R).ne' hNr.ne', log_softmaxNorm_eq hN]
  linarith [neg_sum_mul_log_softmaxWeight_le hN a R]

/-- `Rᵢ ≤ a⁻¹ log W` for every particle. -/
theorem le_inv_mul_log_softmaxNorm {a : ℝ} (ha : 0 < a) (R : Fin N → ℝ)
    (i : Fin N) : R i ≤ a⁻¹ * Real.log (softmaxNorm a R) := by
  have hle : Real.exp (a * R i) ≤ softmaxNorm a R :=
    Finset.single_le_sum (f := fun j => Real.exp (a * R j)) (fun j _ => (Real.exp_pos _).le)
      (mem_univ i)
  have := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at this
  rw [le_inv_mul_iff₀ ha]
  exact this

/-- **`prop:whole-tail#log-max-consequences`.** Pointwise: `log W = a A_N - ∑ pᵢ log pᵢ`,
`-∑ pᵢ log pᵢ ≤ log N`, `log (W/N) ≤ a A_N`, and for every `i`,
`Rᵢ ≤ a⁻¹ log W ≤ A_N + a⁻¹ log N`. -/
theorem logMaxConsequences (hN : 0 < N) {a : ℝ} (ha : 0 < a) (R : Fin N → ℝ) :
    Real.log (softmaxNorm a R)
        = a * softmaxMean a R - ∑ i, softmaxWeight a R i * Real.log (softmaxWeight a R i) ∧
    -∑ i, softmaxWeight a R i * Real.log (softmaxWeight a R i) ≤ Real.log N ∧
    Real.log (softmaxNorm a R / N) ≤ a * softmaxMean a R ∧
    ∀ i, R i ≤ a⁻¹ * Real.log (softmaxNorm a R) ∧
      a⁻¹ * Real.log (softmaxNorm a R) ≤ softmaxMean a R + a⁻¹ * Real.log N := by
  refine ⟨log_softmaxNorm_eq hN a R, neg_sum_mul_log_softmaxWeight_le hN a R,
    log_softmaxNorm_div_le hN a R, fun i => ⟨le_inv_mul_log_softmaxNorm ha R i, ?_⟩⟩
  rw [log_softmaxNorm_eq hN, mul_sub, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have := neg_sum_mul_log_softmaxWeight_le hN a R
  have hai : 0 < a⁻¹ := inv_pos.mpr ha
  nlinarith
end RieszPoincare.WholeTail
