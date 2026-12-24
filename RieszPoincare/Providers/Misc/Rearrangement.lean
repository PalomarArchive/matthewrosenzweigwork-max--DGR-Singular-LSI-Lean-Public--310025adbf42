module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Increasing rearrangement is `ℓ²`-contracting (`lem:dilute#rearrangement`, source L1346–L1356)

For `a b : Fin n → ℝ` with increasing rearrangements `a ∘ Tuple.sort a`, `b ∘ Tuple.sort b`:
`Σ_j |a_(j) - b_(j)|² ≤ Σ_j |a_j - b_j|²`, i.e. the scalar sorting map is `1`-Lipschitz.
Proof route: Mathlib's rearrangement inequality (`Monovary.sum_mul_comp_perm_le_sum_mul`)
instead of the source's uncrossing argument.
-/

namespace RieszPoincare.Providers.Misc

/-- **Rearrangement contraction**: `Σ (a_(j) - b_(j))² ≤ Σ (a_j - b_j)²`. -/
theorem sum_sq_sort_sub_le {n : ℕ} (a b : Fin n → ℝ) :
    ∑ j, (a (Tuple.sort a j) - b (Tuple.sort b j)) ^ 2 ≤ ∑ j, (a j - b j) ^ 2 := by
  set σ := Tuple.sort a
  set τ := Tuple.sort b
  have hA : ∑ j, a (σ j) ^ 2 = ∑ j, a j ^ 2 :=
    Equiv.sum_comp σ (fun j => a j ^ 2)
  have hB : ∑ j, b (τ j) ^ 2 = ∑ j, b j ^ 2 :=
    Equiv.sum_comp τ (fun j => b j ^ 2)
  have hmv : Monovary (a ∘ σ) (b ∘ τ) := (Tuple.monotone_sort a).monovary (Tuple.monotone_sort b)
  have hre := hmv.sum_mul_comp_perm_le_sum_mul (σ := σ.trans τ.symm)
  have hcross : ∑ j, a j * b j = ∑ j, (a ∘ σ) j * (b ∘ τ) ((σ.trans τ.symm) j) := by
    rw [← Equiv.sum_comp σ (fun j => a j * b j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have e1 : ∑ j, (a (σ j) - b (τ j)) ^ 2 =
      ∑ j, a (σ j) ^ 2 + ∑ j, b (τ j) ^ 2 - 2 * ∑ j, (a ∘ σ) j * (b ∘ τ) j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp]; ring
  have e2 : ∑ j, (a j - b j) ^ 2 = ∑ j, a j ^ 2 + ∑ j, b j ^ 2 - 2 * ∑ j, a j * b j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1, e2, hA, hB, hcross]
  linarith

end RieszPoincare.Providers.Misc
