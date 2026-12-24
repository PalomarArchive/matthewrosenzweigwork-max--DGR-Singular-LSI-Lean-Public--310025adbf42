module

/-
The cell algebra of `eq:periodic-bulk-grid` (App. A, L4786–L4821): the variance decomposition,
the within-cell term, the discrete Poincaré step and Jensen's inequality for `|f_C - f_{C'}|²`,
written for the cell data `p_C = ν(C)`, `I_C = ∫_C f dν`, `S_C = ∫_C f² dν`.

INTERNAL PROVIDER STATEMENT (no frozen counterpart). For cells `C, C'` put
`Dg(C, C') = p_{C'} S_C - 2 I_C I_{C'} + p_C S_{C'}`, which is
`∫_C ∫_{C'} |f(x) - f(z)|² dν(x) dν(z)` (proved in `GridVariance.lean`). With `f_C = I_C/p_C` and
`V_C = S_C - I_C²/p_C ≥ 0` (Cauchy–Schwarz `I_C² ≤ p_C S_C`):
`Dg(C, C) = 2 p_C V_C`, `Dg(C, C') ≥ p_C p_{C'} (f_C - f_{C'})²`, and, if `∑ p_C = 1`,
`∑ S - (∑ I)² = ∑_C V_C + ½ ∑_{C,C'} p_C p_{C'} (f_C - f_{C'})²` (the variance decomposition).

`grid_algebra`: if `c n^{-d} ≤ p_C ≤ D n^{-d}` on the `n^d` cells of the box grid, then
`∑ S - (∑ I)² ≤ (1/(2c) + 2^d D²/c²) n^{d+2} (∑_C Dg(C,C) + ∑_C ∑_a Dg(C, C + e_a))`, the edge
sum over the non-wrapping neighbours (`grid_poincare`).
-/
public import RieszPoincare.Providers.PeriodicBulk.Assembly4.GridDiscrete

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly4

open Finset

/-- The cell pair quantity `Dg(κ, κ') = p_{κ'} S_κ - 2 I_κ I_{κ'} + p_κ S_{κ'}`. -/
def cellPair {ι : Type*} (p I S : ι → ℝ) (κ κ' : ι) : ℝ :=
  p κ' * S κ - 2 * (I κ * I κ') + p κ * S κ'

/-- The edge-indexed pair sum `∑_x ∑_a 1{x_a + 1 < n} Dg(x, x + e_a)`. -/
noncomputable def edgePair (n : ℕ) {d : ℕ} (p I S : (Fin d → ℕ) → ℝ) (x : Fin d → ℕ) (a : Fin d) :
    ℝ :=
  if x a + 1 < n then cellPair p I S x (Function.update x a (x a + 1)) else 0

lemma cellPair_diag {ι : Type*} (p I S : ι → ℝ) (κ : ι) (hp : 0 < p κ) :
    cellPair p I S κ κ = 2 * p κ * (S κ - I κ ^ 2 / p κ) := by
  unfold cellPair; field_simp; ring

lemma cellPair_ge {ι : Type*} (p I S : ι → ℝ) (κ κ' : ι) (hp : 0 < p κ) (hp' : 0 < p κ')
    (hc : I κ ^ 2 ≤ p κ * S κ) (hc' : I κ' ^ 2 ≤ p κ' * S κ') :
    p κ * p κ' * (I κ / p κ - I κ' / p κ') ^ 2 ≤ cellPair p I S κ κ' := by
  have hV : 0 ≤ S κ - I κ ^ 2 / p κ := by
    rw [sub_nonneg, div_le_iff₀ hp]; linarith
  have hV' : 0 ≤ S κ' - I κ' ^ 2 / p κ' := by
    rw [sub_nonneg, div_le_iff₀ hp']; linarith
  have e : cellPair p I S κ κ' = p κ' * (S κ - I κ ^ 2 / p κ) + p κ * (S κ' - I κ' ^ 2 / p κ') +
      p κ * p κ' * (I κ / p κ - I κ' / p κ') ^ 2 := by
    unfold cellPair; field_simp; ring
  rw [e]
  nlinarith [mul_nonneg hp'.le hV, mul_nonneg hp.le hV']

lemma coe_update_succ {n d : ℕ} (x : Fin d → Fin n) (a : Fin d) (h : (x a : ℕ) + 1 < n) :
    (fun b => ((Function.update x a ⟨(x a : ℕ) + 1, h⟩ : Fin d → Fin n) b : ℕ)) =
      Function.update (fun b => (x b : ℕ)) a ((x a : ℕ) + 1) := by
  funext b
  by_cases hb : b = a
  · subst hb; simp
  · simp [Function.update_of_ne hb]

/-- **Variance decomposition** on a finite index set: if `∑ p = 1`, then
`2 (∑ p f² - (∑ p f)²) = ∑_{x,y} p_x p_y (f_x - f_y)²`. -/
lemma two_var_eq {ι : Type*} [Fintype ι] (p f : ι → ℝ) (hp1 : ∑ x, p x = 1) :
    2 * (∑ x, p x * f x ^ 2 - (∑ x, p x * f x) ^ 2) =
      ∑ x, ∑ y, p x * p y * (f x - f y) ^ 2 := by
  have e1 : ∑ x, p x * f x ^ 2 = ∑ x, ∑ y, p x * f x ^ 2 * p y := by
    simp only [← Finset.mul_sum, hp1, mul_one]
  have e2 : ∑ x, p x * f x ^ 2 = ∑ x, ∑ y, p x * (p y * f y ^ 2) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul]
  have e3 : (∑ x, p x * f x) ^ 2 = ∑ x, ∑ y, p x * f x * (p y * f y) := by
    rw [sq, Finset.sum_mul_sum]
  have e4 : ∑ x, ∑ y, p x * p y * (f x - f y) ^ 2 =
      ∑ x, ∑ y, p x * f x ^ 2 * p y + ∑ x, ∑ y, p x * (p y * f y ^ 2) -
        2 * ∑ x, ∑ y, p x * f x * (p y * f y) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [e4, ← e1, ← e2, ← e3]
  ring

/-- **The grid inequality in cell form** (L4786–L4821). -/
theorem grid_algebra {d n : ℕ} (hn : 1 ≤ n) (p I S : (Fin d → ℕ) → ℝ) {c D : ℝ} (hc : 0 < c)
    (hp : ∀ κ : Fin d → ℕ, (∀ a, κ a < n) → c / (n : ℝ) ^ d ≤ p κ ∧ p κ ≤ D / (n : ℝ) ^ d)
    (hCS : ∀ κ : Fin d → ℕ, (∀ a, κ a < n) → I κ ^ 2 ≤ p κ * S κ)
    (hp1 : ∑ x : Fin d → Fin n, p (fun a => (x a : ℕ)) = 1) :
    ∑ x : Fin d → Fin n, S (fun a => (x a : ℕ)) - (∑ x : Fin d → Fin n, I (fun a => (x a : ℕ))) ^ 2 ≤
      (1 / (2 * c) + 2 ^ d * D ^ 2 / c ^ 2) * (n : ℝ) ^ (d + 2) *
        (∑ x : Fin d → Fin n, cellPair p I S (fun a => (x a : ℕ)) (fun a => (x a : ℕ)) +
          ∑ x : Fin d → Fin n, ∑ a, edgePair n p I S (fun b => (x b : ℕ)) a) := by
  set ι : (Fin d → Fin n) → (Fin d → ℕ) := fun x a => (x a : ℕ) with hι
  have hbox : ∀ x : Fin d → Fin n, ∀ a, ι x a < n := fun x a => (x a).2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  have hpos : ∀ κ : Fin d → ℕ, (∀ a, κ a < n) → 0 < p κ := fun κ hκ =>
    lt_of_lt_of_le (by positivity) (hp κ hκ).1
  set f : (Fin d → ℕ) → ℝ := fun κ => I κ / p κ with hf
  set V : (Fin d → ℕ) → ℝ := fun κ => S κ - I κ ^ 2 / p κ with hV
  have hV0 : ∀ x, 0 ≤ V (ι x) := fun x => by
    have := hpos _ (hbox x)
    simp only [hV]
    rw [sub_nonneg, div_le_iff₀ this]
    linarith [hCS _ (hbox x)]
  -- decomposition
  have hdec : ∑ x, S (ι x) - (∑ x, I (ι x)) ^ 2 =
      ∑ x, V (ι x) + (∑ x, p (ι x) * f (ι x) ^ 2 - (∑ x, p (ι x) * f (ι x)) ^ 2) := by
    have h1 : ∀ x, S (ι x) = V (ι x) + p (ι x) * f (ι x) ^ 2 := fun x => by
      have := hpos _ (hbox x)
      simp only [hV, hf]; field_simp; ring
    have h2 : ∀ x, I (ι x) = p (ι x) * f (ι x) := fun x => by
      have := hpos _ (hbox x)
      simp only [hf]; field_simp
    simp only [h1, h2, Finset.sum_add_distrib]
    ring
  -- the within-cell term
  have hdiag : ∑ x, V (ι x) ≤ (n : ℝ) ^ d / (2 * c) * ∑ x, cellPair p I S (ι x) (ι x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hpx := hpos _ (hbox x)
    rw [cellPair_diag p I S _ hpx]
    have hlow := (hp _ (hbox x)).1
    have hlow' : c ≤ (n : ℝ) ^ d * p (ι x) := by
      rw [div_le_iff₀ hnd] at hlow; linarith
    have := hV0 x
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hlow' this]
  -- the between-cell term, via the discrete Poincaré inequality
  have hbetween : ∑ x, p (ι x) * f (ι x) ^ 2 - (∑ x, p (ι x) * f (ι x)) ^ 2 ≤
      2 ^ d * D ^ 2 / c ^ 2 * (n : ℝ) ^ (d + 2) * ∑ x, ∑ a, edgePair n p I S (ι x) a := by
    have h2v := two_var_eq (fun x => p (ι x)) (fun x => f (ι x)) hp1
    have hpp : ∑ x, ∑ y, p (ι x) * p (ι y) * (f (ι x) - f (ι y)) ^ 2 ≤
        (D / (n : ℝ) ^ d) ^ 2 * ∑ x, ∑ y, (f (ι x) - f (ι y)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hx := hp _ (hbox x)
      have hy := hp _ (hbox y)
      have hxy : p (ι x) * p (ι y) ≤ (D / (n : ℝ) ^ d) ^ 2 := by
        rw [sq]
        exact mul_le_mul hx.2 hy.2 (hpos _ (hbox y)).le (le_trans (hpos _ (hbox x)).le hx.2)
      exact mul_le_mul_of_nonneg_right hxy (sq_nonneg _)
    have hgp := grid_poincare n d f
    have hedge : ∀ x : Fin d → Fin n, ∀ a, edgeSq n f (ι x) a ≤
        ((n : ℝ) ^ d / c) ^ 2 * edgePair n p I S (ι x) a := by
      intro x a
      unfold edgeSq edgePair
      split_ifs with h
      · set y : Fin d → Fin n := Function.update x a ⟨(x a : ℕ) + 1, h⟩
        have hy : ι y = Function.update (ι x) a (ι x a + 1) := coe_update_succ x a h
        rw [← hy]
        have hpx := hpos _ (hbox x)
        have hpy := hpos _ (hbox y)
        have hge := cellPair_ge p I S (ι x) (ι y) hpx hpy (hCS _ (hbox x)) (hCS _ (hbox y))
        have hlx : c / (n : ℝ) ^ d ≤ p (ι x) := (hp _ (hbox x)).1
        have hly : c / (n : ℝ) ^ d ≤ p (ι y) := (hp _ (hbox y)).1
        have hprod : (c / (n : ℝ) ^ d) ^ 2 ≤ p (ι x) * p (ι y) := by
          rw [sq]; exact mul_le_mul hlx hly (by positivity) hpx.le
        have hinv : ((n : ℝ) ^ d / c) ^ 2 * (c / (n : ℝ) ^ d) ^ 2 = 1 := by
          field_simp
        have hsq : 0 ≤ (f (ι x) - f (ι y)) ^ 2 := sq_nonneg _
        calc (f (ι x) - f (ι y)) ^ 2
            = ((n : ℝ) ^ d / c) ^ 2 * ((c / (n : ℝ) ^ d) ^ 2 * (f (ι x) - f (ι y)) ^ 2) := by
              rw [← mul_assoc, hinv, one_mul]
          _ ≤ ((n : ℝ) ^ d / c) ^ 2 * (p (ι x) * p (ι y) * (f (ι x) - f (ι y)) ^ 2) := by
              gcongr
          _ ≤ ((n : ℝ) ^ d / c) ^ 2 * cellPair p I S (ι x) (ι y) := by
              gcongr
      · simp
    have hsum_edge : ∑ x, ∑ a, edgeSq n f (ι x) a ≤
        ((n : ℝ) ^ d / c) ^ 2 * ∑ x, ∑ a, edgePair n p I S (ι x) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => hedge x a
    have hfin : (D / (n : ℝ) ^ d) ^ 2 * (2 ^ d * (n : ℝ) ^ (d + 2)) * ((n : ℝ) ^ d / c) ^ 2 =
        2 ^ d * D ^ 2 / c ^ 2 * (n : ℝ) ^ (d + 2) := by
      field_simp
    have hA : 0 ≤ (D / (n : ℝ) ^ d) ^ 2 := sq_nonneg _
    have hB : 0 ≤ (D / (n : ℝ) ^ d) ^ 2 * (2 ^ d * (n : ℝ) ^ (d + 2)) := by positivity
    have key : ∑ x, ∑ y, p (ι x) * p (ι y) * (f (ι x) - f (ι y)) ^ 2 ≤
        2 ^ d * D ^ 2 / c ^ 2 * (n : ℝ) ^ (d + 2) * ∑ x, ∑ a, edgePair n p I S (ι x) a := by
      calc _ ≤ (D / (n : ℝ) ^ d) ^ 2 * ∑ x, ∑ y, (f (ι x) - f (ι y)) ^ 2 := hpp
        _ ≤ (D / (n : ℝ) ^ d) ^ 2 * (2 ^ d * (n : ℝ) ^ (d + 2) *
              ∑ x, ∑ a, edgeSq n f (ι x) a) := mul_le_mul_of_nonneg_left hgp hA
        _ ≤ (D / (n : ℝ) ^ d) ^ 2 * (2 ^ d * (n : ℝ) ^ (d + 2) *
              (((n : ℝ) ^ d / c) ^ 2 * ∑ x, ∑ a, edgePair n p I S (ι x) a)) := by
            gcongr
        _ = _ := by rw [← hfin]; ring
    have hE0 : 0 ≤ ∑ x, ∑ y, p (ι x) * p (ι y) * (f (ι x) - f (ι y)) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (hpos _ (hbox x)).le (hpos _ (hbox y)).le) (sq_nonneg _)
    have hcoef : (0 : ℝ) ≤ 2 ^ d * D ^ 2 / c ^ 2 * (n : ℝ) ^ (d + 2) := by positivity
    nlinarith [mul_nonneg hcoef (le_trans hE0 key)]
  -- nonnegativity of the right-side sums
  have hdiag0 : 0 ≤ ∑ x, cellPair p I S (ι x) (ι x) := Finset.sum_nonneg fun x _ => by
    rw [cellPair_diag p I S _ (hpos _ (hbox x))]
    exact mul_nonneg (mul_nonneg (by norm_num) (hpos _ (hbox x)).le) (hV0 x)
  have hedge0 : 0 ≤ ∑ x, ∑ a, edgePair n p I S (ι x) a := Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun a _ => by
      unfold edgePair
      split_ifs with h
      · set y : Fin d → Fin n := Function.update x a ⟨(x a : ℕ) + 1, h⟩
        have hy : ι y = Function.update (ι x) a (ι x a + 1) := coe_update_succ x a h
        rw [← hy]
        refine le_trans ?_ (cellPair_ge p I S (ι x) (ι y) (hpos _ (hbox x)) (hpos _ (hbox y))
          (hCS _ (hbox x)) (hCS _ (hbox y)))
        exact mul_nonneg (mul_nonneg (hpos _ (hbox x)).le (hpos _ (hbox y)).le) (sq_nonneg _)
      · exact le_rfl
  have hnn : (n : ℝ) ^ d ≤ (n : ℝ) ^ (d + 2) :=
    pow_le_pow_right₀ (by exact_mod_cast hn) (by omega)
  have hc1 : (n : ℝ) ^ d / (2 * c) ≤ 1 / (2 * c) * (n : ℝ) ^ (d + 2) := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left hnn (by positivity)
  have hc2 : 0 ≤ 2 ^ d * D ^ 2 / c ^ 2 * (n : ℝ) ^ (d + 2) := by positivity
  rw [hdec]
  calc ∑ x, V (ι x) + (∑ x, p (ι x) * f (ι x) ^ 2 - (∑ x, p (ι x) * f (ι x)) ^ 2)
      ≤ (n : ℝ) ^ d / (2 * c) * ∑ x, cellPair p I S (ι x) (ι x) +
          2 ^ d * D ^ 2 / c ^ 2 * (n : ℝ) ^ (d + 2) * ∑ x, ∑ a, edgePair n p I S (ι x) a :=
        add_le_add hdiag hbetween
    _ ≤ 1 / (2 * c) * (n : ℝ) ^ (d + 2) * ∑ x, cellPair p I S (ι x) (ι x) +
          2 ^ d * D ^ 2 / c ^ 2 * (n : ℝ) ^ (d + 2) * ∑ x, ∑ a, edgePair n p I S (ι x) a := by
        gcongr
    _ ≤ _ := by
        have h1 : 0 ≤ 1 / (2 * c) * (n : ℝ) ^ (d + 2) := by positivity
        nlinarith [mul_nonneg h1 hedge0, mul_nonneg hc2 hdiag0]

end RieszPoincare.Providers.PeriodicBulk.Assembly4
