module

/-
Graph nodes `eq:rough-delete` (weight comparison part) and the log-sum-exp/entropy step of
`eq:rough-A-div` (App. B, L4966–L4998): soft-max bin weights, deleted weights, and the
selection bound `∑ p_ℓ n_ℓ ≥ n_* - log J / λ`.
-/
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.Planar

open Finset Real

variable {ι : Type*} [Fintype ι]

/-- Soft-max weights `p_ℓ = e^{λ n_ℓ} / ∑_m e^{λ n_m}`. -/
noncomputable def softmaxWeight (lam : ℝ) (n : ι → ℝ) (ℓ : ι) : ℝ :=
  Real.exp (lam * n ℓ) / ∑ m, Real.exp (lam * n m)

lemma softmax_denom_pos [Nonempty ι] (lam : ℝ) (n : ι → ℝ) :
    0 < ∑ m, Real.exp (lam * n m) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma softmaxWeight_nonneg (lam : ℝ) (n : ι → ℝ) (ℓ : ι) : 0 ≤ softmaxWeight lam n ℓ :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma sum_softmaxWeight [Nonempty ι] (lam : ℝ) (n : ι → ℝ) : ∑ ℓ, softmaxWeight lam n ℓ = 1 := by
  simp only [softmaxWeight]
  rw [← Finset.sum_div]
  exact div_self (softmax_denom_pos lam n).ne'

/-- **Selection bound** (log-sum-exp with the entropy bound `H(p) ≤ log J`):
for `λ > 0` and every bin `ℓ₀`, `∑_ℓ p_ℓ n_ℓ ≥ n_{ℓ₀} - log J / λ`. -/
theorem softmax_selection [Nonempty ι] (lam : ℝ) (hlam : 0 < lam) (n : ι → ℝ) (ℓ₀ : ι) :
    n ℓ₀ - Real.log (Fintype.card ι) / lam ≤ ∑ ℓ, softmaxWeight lam n ℓ * n ℓ := by
  set Z := ∑ m, Real.exp (lam * n m) with hZ
  have hZpos : 0 < Z := softmax_denom_pos lam n
  set p := softmaxWeight lam n
  have hp0 : ∀ ℓ ∈ (univ : Finset ι), 0 ≤ p ℓ := fun ℓ _ => softmaxWeight_nonneg lam n ℓ
  have hp1 : ∑ ℓ ∈ (univ : Finset ι), p ℓ = 1 := sum_softmaxWeight lam n
  -- Jensen for the concave logarithm at the points `e^{λ(n₀ - n_ℓ)}`.
  have hJ := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := (univ : Finset ι)) (w := p)
    (p := fun ℓ => Real.exp (lam * (n ℓ₀ - n ℓ))) hp0 hp1 (fun ℓ _ => Real.exp_pos _)
  simp only [smul_eq_mul, Real.log_exp] at hJ
  -- evaluate the right side
  have hsum : ∑ ℓ, p ℓ * Real.exp (lam * (n ℓ₀ - n ℓ)) =
      (Fintype.card ι : ℝ) * Real.exp (lam * n ℓ₀) / Z := by
    have : ∀ ℓ, p ℓ * Real.exp (lam * (n ℓ₀ - n ℓ)) = Real.exp (lam * n ℓ₀) / Z := by
      intro ℓ
      simp only [p, softmaxWeight, ← hZ]
      rw [div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
    simp [this, Finset.sum_const, Finset.card_univ]; ring
  rw [hsum] at hJ
  have hZge : Real.exp (lam * n ℓ₀) ≤ Z :=
    Finset.single_le_sum (f := fun m => Real.exp (lam * n m))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ ℓ₀)
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hlog : Real.log ((Fintype.card ι : ℝ) * Real.exp (lam * n ℓ₀) / Z) ≤
      Real.log (Fintype.card ι) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hZpos]; exact mul_le_mul_of_nonneg_left hZge hcard.le
  have hlhs : ∑ ℓ, p ℓ * (lam * (n ℓ₀ - n ℓ)) = lam * (n ℓ₀ - ∑ ℓ, p ℓ * n ℓ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1]
    rw [Finset.mul_sum]; congr 1
    · simp [mul_comm]
    · exact Finset.sum_congr rfl fun ℓ _ => by ring
  have := hJ.trans hlog
  rw [hlhs] at this
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hlam]
  linarith

/-- **Deleted-weight comparison** (`eq:rough-delete`, middle display): if the counts `m`
are obtained from `n` by removing one particle from bin `ℓ₀` (`m ≤ n`, `m ℓ₀ = n ℓ₀ - 1`),
then `p^{m}_{ℓ₀} ≥ e^{-λ} p^{n}_{ℓ₀}` for `λ ≥ 0`. -/
theorem softmax_delete_ge [Nonempty ι] (lam : ℝ) (hlam : 0 ≤ lam) (n m : ι → ℝ)
    (hmn : ∀ ℓ, m ℓ ≤ n ℓ) (ℓ₀ : ι) (hm₀ : m ℓ₀ = n ℓ₀ - 1) :
    Real.exp (-lam) * softmaxWeight lam n ℓ₀ ≤ softmaxWeight lam m ℓ₀ := by
  unfold softmaxWeight
  have hZn := softmax_denom_pos lam n
  have hZm := softmax_denom_pos lam m
  have hZle : ∑ k, Real.exp (lam * m k) ≤ ∑ k, Real.exp (lam * n k) :=
    Finset.sum_le_sum fun k _ => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hmn k) hlam)
  rw [hm₀, mul_div_assoc', ← Real.exp_add]
  have : -lam + lam * n ℓ₀ = lam * (n ℓ₀ - 1) := by ring
  rw [this]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hZm hZle

/-- Occupation counts `n_ℓ = #{i : b i = ℓ}` of a bin assignment `b`. -/
noncomputable def binCount {N : ℕ} (b : Fin N → ι) [DecidableEq ι] (ℓ : ι) : ℝ :=
  ((univ.filter fun i => b i = ℓ).card : ℝ)

/-- Counts after deleting particle `i`. -/
noncomputable def binCountDel {N : ℕ} (b : Fin N → ι) [DecidableEq ι] (i : Fin N) (ℓ : ι) : ℝ :=
  ((univ.filter fun j => j ≠ i ∧ b j = ℓ).card : ℝ)

omit [Fintype ι] in
lemma binCountDel_le {N : ℕ} (b : Fin N → ι) [DecidableEq ι] (i : Fin N) (ℓ : ι) :
    binCountDel b i ℓ ≤ binCount b ℓ := by
  unfold binCountDel binCount
  exact_mod_cast Finset.card_le_card (fun j hj => by simp at hj ⊢; exact hj.2)

omit [Fintype ι] in
lemma binCountDel_self {N : ℕ} (b : Fin N → ι) [DecidableEq ι] (i : Fin N) :
    binCountDel b i (b i) = binCount b (b i) - 1 := by
  unfold binCountDel binCount
  have : (univ.filter fun j => j ≠ i ∧ b j = b i) = (univ.filter fun j => b j = b i).erase i := by
    ext j; simp [and_comm]
  rw [this, Finset.card_erase_of_mem (by simp)]
  have : 1 ≤ (univ.filter fun j => b j = b i).card :=
    Finset.card_pos.2 ⟨i, by simp⟩
  push_cast [this]; ring

/-- **`eq:rough-delete`** (summed form): `∑_i p^{-i}_{ℓ(i)} ≥ e^{-λ} ∑_ℓ p_ℓ n_ℓ`. -/
theorem rough_delete_sum [Nonempty ι] [DecidableEq ι] {N : ℕ} (b : Fin N → ι)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    Real.exp (-lam) * ∑ ℓ, softmaxWeight lam (binCount b) ℓ * binCount b ℓ ≤
      ∑ i, softmaxWeight lam (binCountDel b i) (b i) := by
  have hregroup : ∑ ℓ, softmaxWeight lam (binCount b) ℓ * binCount b ℓ =
      ∑ i, softmaxWeight lam (binCount b) (b i) := by
    unfold binCount
    simp_rw [mul_comm (softmaxWeight lam _ _), Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_mul, Nat.cast_one, one_mul]
    rw [Finset.sum_comm' (t' := univ) (s' := fun i => {b i})]
    · simp
    · intro ℓ i; simp [eq_comm]
  rw [hregroup, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    softmax_delete_ge lam hlam _ _ (binCountDel_le b i) (b i) (binCountDel_self b i)

/-- **Combined occupation bound** feeding `eq:rough-A-div`: for `λ > 0` and every bin `ℓ₀`,
`∑_i p^{-i}_{ℓ(i)} ≥ e^{-λ} (n_{ℓ₀} - log J / λ)_+`. -/
theorem rough_delete_occupation [Nonempty ι] [DecidableEq ι] {N : ℕ} (b : Fin N → ι)
    (lam : ℝ) (hlam : 0 < lam) (ℓ₀ : ι) :
    Real.exp (-lam) * max (binCount b ℓ₀ - Real.log (Fintype.card ι) / lam) 0 ≤
      ∑ i, softmaxWeight lam (binCountDel b i) (b i) := by
  refine le_trans ?_ (rough_delete_sum b lam hlam.le)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine max_le (softmax_selection lam hlam _ ℓ₀) ?_
  exact Finset.sum_nonneg fun ℓ _ =>
    mul_nonneg (softmaxWeight_nonneg _ _ _) (by unfold binCount; positivity)

end RieszPoincare.Providers.Planar
