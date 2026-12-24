module

/-
The discrete Poincaré inequality on the grid used in `eq:periodic-bulk-grid` (App. A,
L4797–L4807):

> The discrete Fourier series on the periodic grid gives
> `Var_{(p_C)}(f_C) ≤ D₀ l^d ∑_C |f_C - f̄|² ≤ C l^{d-2} ∑_{C∼C'} |f_C - f_{C'}|²`,
> because the smallest nonzero eigenvalue of the nearest-neighbour Laplacian is
> `4 sin²(π l) ≥ c l²`.

INTERNAL PROVIDER STATEMENT (no frozen counterpart).

PROOF-ROUTE DEVIATION: no Fourier series. We prove the pair form
`∑_{x,y ∈ [0,n)^d} |F_x - F_y|² ≤ 2^d n^{d+2} ∑_{x} ∑_a |F_x - F_{x+e_a}|²` by paths (1-D
telescoping and Cauchy–Schwarz, then induction on `d` through `(a+b)² ≤ 2a² + 2b²`), using only
the non-wrapping edges `x_a + 1 < n`. These are a subset of the periodic nearest-neighbour edges, so
the right side is at most the source's. With `l = 1/n` and `∑_C |f_C - f̄|² = (2n^d)⁻¹ ∑_{C,C'}`,
this is the source's bound with `C = 2^{d-1}`.

Encoding: grid points are `x : Fin d → Fin n`, `F : (Fin d → ℕ) → ℝ` is read at
`fun a => (x a : ℕ)`; the edge in direction `a` is `edgeSq n F x a`.
-/
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk.Assembly4

open Finset

/-- One-dimensional path bound: for `s, t < n`,
`|G_s - G_t|² ≤ n ∑_{k + 1 < n} |G_k - G_{k+1}|²`. -/
lemma sq_sub_le_path (G : ℕ → ℝ) {n s t : ℕ} (hs : s < n) (ht : t < n) :
    (G s - G t) ^ 2 ≤ n * ∑ k ∈ range (n - 1), (G k - G (k + 1)) ^ 2 := by
  have key : ∀ s t : ℕ, s ≤ t → t < n →
      (G s - G t) ^ 2 ≤ n * ∑ k ∈ range (n - 1), (G k - G (k + 1)) ^ 2 := by
    intro s t hst htn
    have h1 : ∑ k ∈ Ico s t, (G k - G (k + 1)) = G s - G t := by
      rw [Finset.sum_Ico_eq_sub _ hst, Finset.sum_range_sub', Finset.sum_range_sub']
      ring
    have hsub : Ico s t ⊆ range (n - 1) := by
      intro k hk
      rw [mem_Ico] at hk
      rw [mem_range]
      omega
    have hnn : ∀ k ∈ range (n - 1), k ∉ Ico s t → 0 ≤ (G k - G (k + 1)) ^ 2 :=
      fun k _ _ => sq_nonneg _
    have hcard : ((Ico s t).card : ℝ) ≤ n := by
      rw [Nat.card_Ico]
      exact_mod_cast (by omega : t - s ≤ n)
    calc (G s - G t) ^ 2 = (∑ k ∈ Ico s t, (G k - G (k + 1))) ^ 2 := by rw [h1]
      _ ≤ (Ico s t).card * ∑ k ∈ Ico s t, (G k - G (k + 1)) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ n * ∑ k ∈ range (n - 1), (G k - G (k + 1)) ^ 2 :=
          mul_le_mul hcard (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn)
            (Finset.sum_nonneg fun k _ => sq_nonneg _) (Nat.cast_nonneg _)
  rcases le_total s t with h | h
  · exact key s t h ht
  · rw [← neg_sub, neg_sq]
    exact key t s h hs

/-- The non-wrapping edges as a sum over `Fin n`. -/
lemma sum_range_pred_eq (φ : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n - 1), φ k = ∑ x : Fin n, if (x : ℕ) + 1 < n then φ x else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k + 1 < n then φ k else 0) n, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [mem_range, mem_filter]
  omega

/-- **One-dimensional pair bound**:
`∑_{s,t < n} |G_s - G_t|² ≤ n³ ∑_{k+1<n} |G_k - G_{k+1}|²`. -/
lemma sum_sq_sub_le_1d (G : ℕ → ℝ) (n : ℕ) :
    ∑ s : Fin n, ∑ t : Fin n, (G s - G t) ^ 2 ≤
      (n : ℝ) ^ 3 * ∑ x : Fin n, if (x : ℕ) + 1 < n then (G x - G (x + 1)) ^ 2 else 0 := by
  rw [← sum_range_pred_eq (fun k => (G k - G (k + 1)) ^ 2) n]
  set E := ∑ k ∈ range (n - 1), (G k - G (k + 1)) ^ 2
  calc ∑ s : Fin n, ∑ t : Fin n, (G s - G t) ^ 2 ≤ ∑ _s : Fin n, ∑ _t : Fin n, (n * E) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => sq_sub_le_path G s.2 t.2
    _ = (n : ℝ) ^ 3 * E := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The squared edge increment in direction `a` at the grid point `x` (zero if `x + e_a` leaves
the box `[0, n)^d`). -/
noncomputable def edgeSq (n : ℕ) {d : ℕ} (F : (Fin d → ℕ) → ℝ) (x : Fin d → ℕ) (a : Fin d) : ℝ :=
  if x a + 1 < n then (F x - F (Function.update x a (x a + 1))) ^ 2 else 0

lemma edgeSq_nonneg (n : ℕ) {d : ℕ} (F : (Fin d → ℕ) → ℝ) (x : Fin d → ℕ) (a : Fin d) :
    0 ≤ edgeSq n F x a := by
  unfold edgeSq; split_ifs <;> positivity

lemma coe_cons {n d : ℕ} (t : Fin n) (x : Fin d → Fin n) :
    (fun a => ((Fin.cons t x : Fin (d + 1) → Fin n) a : ℕ)) =
      Fin.cons (t : ℕ) (fun a => (x a : ℕ)) := by
  funext a
  refine Fin.cases ?_ (fun b => ?_) a <;> simp

lemma sum_fin_succ_pi {n d : ℕ} (φ : (Fin (d + 1) → Fin n) → ℝ) :
    ∑ x, φ x = ∑ t : Fin n, ∑ x' : Fin d → Fin n, φ (Fin.cons t x') := by
  rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
  rfl

lemma edgeSq_cons_zero {n d : ℕ} (F : (Fin (d + 1) → ℕ) → ℝ) (t : ℕ) (x : Fin d → ℕ) :
    edgeSq n F (Fin.cons t x) 0 =
      if t + 1 < n then (F (Fin.cons t x) - F (Fin.cons (t + 1) x)) ^ 2 else 0 := by
  unfold edgeSq
  simp only [Fin.cons_zero, Fin.update_cons_zero]

lemma edgeSq_cons_succ {n d : ℕ} (F : (Fin (d + 1) → ℕ) → ℝ) (t : ℕ) (x : Fin d → ℕ)
    (a : Fin d) :
    edgeSq n F (Fin.cons t x) a.succ = edgeSq n (fun z => F (Fin.cons t z)) x a := by
  unfold edgeSq
  simp only [Fin.cons_succ, ← Fin.cons_update]

/-- **Discrete Poincaré inequality on the grid** (pair form):
`∑_{x,y} |F_x - F_y|² ≤ 2^d n^{d+2} ∑_x ∑_a edgeSq`. -/
theorem grid_poincare (n : ℕ) : ∀ (d : ℕ) (F : (Fin d → ℕ) → ℝ),
    ∑ x : Fin d → Fin n, ∑ y : Fin d → Fin n,
        (F (fun a => (x a : ℕ)) - F (fun a => (y a : ℕ))) ^ 2 ≤
      2 ^ d * (n : ℝ) ^ (d + 2) *
        ∑ x : Fin d → Fin n, ∑ a, edgeSq n F (fun b => (x b : ℕ)) a := by
  intro d
  induction d with
  | zero =>
    intro F
    have h0 : ∀ x y : Fin 0 → Fin n,
        (F (fun a => (x a : ℕ)) - F (fun a => (y a : ℕ))) ^ 2 = 0 := by
      intro x y
      rw [Subsingleton.elim x y, sub_self]
      ring
    simp only [h0, Finset.sum_const_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun a _ => edgeSq_nonneg n F _ a)
  | succ d ih =>
    intro F
    set ι : (Fin d → Fin n) → (Fin d → ℕ) := fun x a => (x a : ℕ) with hι
    -- the two pieces
    set A : Fin n → (Fin d → Fin n) → Fin n → ℝ := fun t x s =>
      (F (Fin.cons (t : ℕ) (ι x)) - F (Fin.cons (s : ℕ) (ι x))) ^ 2 with hA
    set Bq : Fin n → (Fin d → Fin n) → (Fin d → Fin n) → ℝ := fun s x y =>
      (F (Fin.cons (s : ℕ) (ι x)) - F (Fin.cons (s : ℕ) (ι y))) ^ 2 with hBq
    have hpt : ∀ (t : Fin n) (x : Fin d → Fin n) (s : Fin n) (y : Fin d → Fin n),
        (F (Fin.cons (t : ℕ) (ι x)) - F (Fin.cons (s : ℕ) (ι y))) ^ 2 ≤
        2 * A t x s + 2 * Bq s x y := by
      intro t x s y
      simp only [hA, hBq]
      nlinarith [sq_nonneg (F (Fin.cons (t : ℕ) (ι x)) - 2 * F (Fin.cons (s : ℕ) (ι x)) +
        F (Fin.cons (s : ℕ) (ι y)))]
    -- edge parts
    set E0 : (Fin d → Fin n) → ℝ := fun x => ∑ t : Fin n,
      if (t : ℕ) + 1 < n then (F (Fin.cons (t : ℕ) (ι x)) - F (Fin.cons ((t : ℕ) + 1) (ι x))) ^ 2
      else 0 with hE0
    have h1d : ∀ x, ∑ t : Fin n, ∑ s : Fin n, A t x s ≤ (n : ℝ) ^ 3 * E0 x := by
      intro x
      exact sum_sq_sub_le_1d (fun k => F (Fin.cons k (ι x))) n
    have hdd : ∀ s : Fin n, ∑ x, ∑ y, Bq s x y ≤ 2 ^ d * (n : ℝ) ^ (d + 2) *
        ∑ x : Fin d → Fin n, ∑ a, edgeSq n (fun z => F (Fin.cons (s : ℕ) z)) (ι x) a :=
      fun s => ih fun z => F (Fin.cons (s : ℕ) z)
    have hcardd : (Fintype.card (Fin d → Fin n) : ℝ) = (n : ℝ) ^ d := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
    -- rewrite the left side
    have hL : ∑ x : Fin (d + 1) → Fin n, ∑ y : Fin (d + 1) → Fin n,
        (F (fun a => (x a : ℕ)) - F (fun a => (y a : ℕ))) ^ 2 =
        ∑ t : Fin n, ∑ x : Fin d → Fin n, ∑ s : Fin n, ∑ y : Fin d → Fin n,
          (F (Fin.cons (t : ℕ) (ι x)) - F (Fin.cons (s : ℕ) (ι y))) ^ 2 := by
      rw [sum_fin_succ_pi]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
      rw [sum_fin_succ_pi]
      simp only [coe_cons, hι]
    have hR : ∑ x : Fin (d + 1) → Fin n, ∑ a, edgeSq n F (fun b => (x b : ℕ)) a =
        ∑ t : Fin n, ∑ x : Fin d → Fin n,
          ((if (t : ℕ) + 1 < n then
            (F (Fin.cons (t : ℕ) (ι x)) - F (Fin.cons ((t : ℕ) + 1) (ι x))) ^ 2 else 0) +
            ∑ a, edgeSq n (fun z => F (Fin.cons (t : ℕ) z)) (ι x) a) := by
      rw [sum_fin_succ_pi]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
      rw [coe_cons, Fin.sum_univ_succ, edgeSq_cons_zero]
      simp only [edgeSq_cons_succ, hι]
    rw [hL, hR]
    have hE0nn : ∀ x, 0 ≤ E0 x := fun x => Finset.sum_nonneg fun t _ => by
      split_ifs <;> positivity
    have hEnn : ∀ (t : Fin n) (x : Fin d → Fin n),
        0 ≤ ∑ a, edgeSq n (fun z => F (Fin.cons (t : ℕ) z)) (ι x) a :=
      fun t x => Finset.sum_nonneg fun a _ => edgeSq_nonneg n _ _ a
    have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc ∑ t : Fin n, ∑ x : Fin d → Fin n, ∑ s : Fin n, ∑ y : Fin d → Fin n,
          (F (Fin.cons (t : ℕ) (ι x)) - F (Fin.cons (s : ℕ) (ι y))) ^ 2
        ≤ ∑ t : Fin n, ∑ x : Fin d → Fin n, ∑ s : Fin n, ∑ y : Fin d → Fin n,
            (2 * A t x s + 2 * Bq s x y) :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun s _ =>
            Finset.sum_le_sum fun y _ => hpt t x s y
      _ = 2 * (n : ℝ) ^ d * ∑ x : Fin d → Fin n, ∑ t : Fin n, ∑ s : Fin n, A t x s +
            2 * n * ∑ s : Fin n, ∑ x : Fin d → Fin n, ∑ y : Fin d → Fin n, Bq s x y := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, hcardd, Fintype.card_fin]
          rw [Finset.sum_comm (f := fun (t : Fin n) (x : Fin d → Fin n) => ∑ s : Fin n, A t x s),
            Finset.sum_comm
              (f := fun (x : Fin d → Fin n) (s : Fin n) => ∑ y : Fin d → Fin n, Bq s x y)]
          ring
      _ ≤ 2 * (n : ℝ) ^ d * ∑ x : Fin d → Fin n, (n : ℝ) ^ 3 * E0 x +
            2 * n * ∑ s : Fin n, (2 ^ d * (n : ℝ) ^ (d + 2) *
              ∑ x : Fin d → Fin n, ∑ a, edgeSq n (fun z => F (Fin.cons (s : ℕ) z)) (ι x) a) := by
          gcongr with x _ s _
          · exact h1d x
          · exact hdd s
      _ ≤ 2 ^ (d + 1) * (n : ℝ) ^ (d + 1 + 2) * ∑ t : Fin n, ∑ x : Fin d → Fin n,
            ((if (t : ℕ) + 1 < n then
              (F (Fin.cons (t : ℕ) (ι x)) - F (Fin.cons ((t : ℕ) + 1) (ι x))) ^ 2 else 0) +
              ∑ a, edgeSq n (fun z => F (Fin.cons (t : ℕ) z)) (ι x) a) := by
          simp only [Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun (t : Fin n) (x : Fin d → Fin n) => if (t : ℕ) + 1 < n then
              (F (Fin.cons (t : ℕ) (ι x)) - F (Fin.cons ((t : ℕ) + 1) (ι x))) ^ 2 else 0)]
          have e1 : ∑ x : Fin d → Fin n, (n : ℝ) ^ 3 * E0 x = (n : ℝ) ^ 3 * ∑ x, E0 x := by
            rw [Finset.mul_sum]
          have e2 : ∑ s : Fin n, (2 ^ d * (n : ℝ) ^ (d + 2) *
              ∑ x : Fin d → Fin n, ∑ a, edgeSq n (fun z => F (Fin.cons (s : ℕ) z)) (ι x) a) =
              2 ^ d * (n : ℝ) ^ (d + 2) * ∑ s : Fin n, ∑ x : Fin d → Fin n,
                ∑ a, edgeSq n (fun z => F (Fin.cons (s : ℕ) z)) (ι x) a := by
            rw [Finset.mul_sum]
          rw [e1, e2]
          have hS0 : 0 ≤ ∑ x, E0 x := Finset.sum_nonneg fun x _ => hE0nn x
          have hS1 : 0 ≤ ∑ s : Fin n, ∑ x : Fin d → Fin n,
              ∑ a, edgeSq n (fun z => F (Fin.cons (s : ℕ) z)) (ι x) a :=
            Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun x _ => hEnn s x
          have hE0eq : ∑ x, E0 x = ∑ x : Fin d → Fin n, ∑ t : Fin n,
              (if (t : ℕ) + 1 < n then
                (F (Fin.cons (t : ℕ) (ι x)) - F (Fin.cons ((t : ℕ) + 1) (ι x))) ^ 2 else 0) := rfl
          rw [← hE0eq]
          have hnd : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
          have p1 : 2 * (n : ℝ) ^ d * ((n : ℝ) ^ 3 * ∑ x, E0 x) ≤
              2 ^ (d + 1) * (n : ℝ) ^ (d + 1 + 2) * ∑ x, E0 x := by
            have : 2 * (n : ℝ) ^ d * (n : ℝ) ^ 3 ≤ 2 ^ (d + 1) * (n : ℝ) ^ (d + 1 + 2) := by
              rw [pow_succ 2 d, show d + 1 + 2 = d + 3 by ring, pow_add]
              nlinarith [mul_nonneg hnd (pow_nonneg hn0 3)]
            nlinarith
          have p2 : 2 * (n : ℝ) * (2 ^ d * (n : ℝ) ^ (d + 2) * ∑ s : Fin n, ∑ x : Fin d → Fin n,
                ∑ a, edgeSq n (fun z => F (Fin.cons (s : ℕ) z)) (ι x) a) =
              2 ^ (d + 1) * (n : ℝ) ^ (d + 1 + 2) * ∑ s : Fin n, ∑ x : Fin d → Fin n,
                ∑ a, edgeSq n (fun z => F (Fin.cons (s : ℕ) z)) (ι x) a := by
            rw [show d + 1 + 2 = (d + 2) + 1 by ring, pow_succ, pow_succ]
            ring
          rw [mul_add, p2]
          linarith

end RieszPoincare.Providers.PeriodicBulk.Assembly4
