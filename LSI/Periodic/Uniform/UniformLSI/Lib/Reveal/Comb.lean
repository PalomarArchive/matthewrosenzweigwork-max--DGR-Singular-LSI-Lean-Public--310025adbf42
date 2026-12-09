module

public import Mathlib

/-!
# Combinatorics of the random-revelation argument

A set function `h` on subsets of `Fin k` with `h ∅ = 0` satisfying the (multiplied) pair
inequality satisfies `h V ≤ coeff(|V|) * ∑_{i ∈ V} (h V - h (V.erase i))`.  Proved by
induction on `|V|` (averaging over ordered pairs); this is the source's `d_j ≤ (1-2δ)^{-1} d_{j+1}`
argument in closed form.  Also the two elementary coefficient estimates.
Namespace `UniformLSI.Lib.Reveal`.
-/

@[expose] public section

namespace UniformLSI.Lib.Reveal

open Finset

lemma geom_sum_succ (r : ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), r ^ j = 1 + r * ∑ j ∈ range n, r ^ j := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ, pow_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

theorem setfun_bound {k : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (h : Finset (Fin k) → ℝ)
    (h0 : h ∅ = 0)
    (hpair : ∀ (A : Finset (Fin k)) (i j : Fin k), i ∉ A → j ∉ A → i ≠ j →
      (1 - δ) * ((h (insert i A) - h A) + (h (insert j A) - h A)) ≤
        h (insert i (insert j A)) - h A) :
    ∀ (n : ℕ) (V : Finset (Fin k)), V.card = n →
      h V ≤ (1 / (n : ℝ)) * (∑ j ∈ range n, ((1 - 2 * δ)⁻¹) ^ j) *
        ∑ i ∈ V, (h V - h (V.erase i)) := by
  have h12 : 0 < 1 - 2 * δ := by linarith
  set r : ℝ := (1 - 2 * δ)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.mpr h12
  have hrr : (1 - 2 * δ) * r = 1 := mul_inv_cancel₀ h12.ne'
  intro n
  induction n with
  | zero =>
    intro V hV
    rw [Finset.card_eq_zero] at hV
    subst hV
    simp [h0]
  | succ n ih =>
    intro V hV
    have hVe : ∀ i ∈ V, (V.erase i).card = n := fun i hi => by
      rw [Finset.card_erase_of_mem hi, hV]; rfl
    set cf : ℝ := (1 / (n : ℝ)) * ∑ j ∈ range n, r ^ j with hcf
    have hcf0 : 0 ≤ cf := by
      rw [hcf]; have := Finset.sum_nonneg (s := range n) (f := fun j => r ^ j)
        (fun j _ => pow_nonneg hr0.le j)
      positivity
    have hcfn : cf * n = ∑ j ∈ range n, r ^ j := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      · rw [hcf]; field_simp
    set T : ℝ := ∑ i ∈ V, h (V.erase i) with hT
    set D : ℝ := h V with hD
    set Q : ℝ := ∑ i ∈ V, ∑ l ∈ V.erase i, (h (V.erase i) - h ((V.erase i).erase l)) with hQ
    set R : ℝ := ∑ i ∈ V, ∑ l ∈ V.erase i, h ((V.erase i).erase l) with hR
    have hTQ : T ≤ cf * Q := by
      calc T ≤ ∑ i ∈ V, cf * ∑ l ∈ V.erase i, (h (V.erase i) - h ((V.erase i).erase l)) :=
            Finset.sum_le_sum fun i hi => ih (V.erase i) (hVe i hi)
        _ = cf * Q := by rw [hQ, Finset.mul_sum]
    -- the counting identities
    have hX2 : ∑ i ∈ V, ∑ l ∈ V.erase i, h (V.erase i) = n * T := by
      rw [hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem hi, hV]; simp
    have hX1 : ∑ i ∈ V, ∑ l ∈ V.erase i, h (V.erase l) = n * T := by
      rw [Finset.sum_comm' (t' := V) (s' := fun l => V.erase l)
        (fun x y => by simp only [Finset.mem_erase]; tauto)]
      rw [hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem hi, hV]; simp
    have hXD : ∑ i ∈ V, ∑ l ∈ V.erase i, D = ((n : ℝ) + 1) * n * D := by
      have : ∀ i ∈ V, ∑ l ∈ V.erase i, D = n * D := fun i hi => by
        rw [Finset.sum_const, Finset.card_erase_of_mem hi, hV]; simp
      rw [Finset.sum_congr rfl this, Finset.sum_const, hV]; simp; ring
    have hp : ∀ i ∈ V, ∀ l ∈ V.erase i,
        (1 - δ) * ((h (V.erase l) - h ((V.erase i).erase l)) +
          (h (V.erase i) - h ((V.erase i).erase l))) ≤ D - h ((V.erase i).erase l) := by
      intro i hi l hl
      have hli : l ≠ i := (Finset.mem_erase.mp hl).1
      have e2 : insert l ((V.erase i).erase l) = V.erase i := Finset.insert_erase hl
      have e1 : insert i ((V.erase i).erase l) = V.erase l := by
        rw [Finset.erase_right_comm]
        exact Finset.insert_erase (Finset.mem_erase.mpr ⟨hli.symm, hi⟩)
      have := hpair ((V.erase i).erase l) i l
        (fun hh => (Finset.notMem_erase i V) (Finset.mem_of_mem_erase hh))
        (Finset.notMem_erase l _) hli.symm
      rw [e1, e2, Finset.insert_erase hi] at this
      exact this
    have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l hl => hp i hi l hl
    have hL : ∑ i ∈ V, ∑ l ∈ V.erase i, (1 - δ) * ((h (V.erase l) - h ((V.erase i).erase l)) +
          (h (V.erase i) - h ((V.erase i).erase l))) =
        (1 - δ) * (n * T + n * T - 2 * R) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hX1, hX2, ← hR]
      ring
    have hRR : ∑ i ∈ V, ∑ l ∈ V.erase i, (D - h ((V.erase i).erase l)) =
        ((n : ℝ) + 1) * n * D - R := by
      simp only [Finset.sum_sub_distrib, hXD, ← hR]
    rw [hL, hRR] at hsum
    have hQR : Q = n * T - R := by
      rw [hQ]
      simp only [Finset.sum_sub_distrib, ← hR, hX2]
    have hG : ∑ i ∈ V, (D - h (V.erase i)) = ((n : ℝ) + 1) * D - T := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hV]; simp; rfl
    have hQG : (1 - 2 * δ) * Q ≤ n * (((n : ℝ) + 1) * D - T) := by nlinarith
    have hQG' : Q ≤ r * (n * (((n : ℝ) + 1) * D - T)) := by
      have := mul_le_mul_of_nonneg_left hQG hr0.le
      calc Q = r * ((1 - 2 * δ) * Q) := by rw [← mul_assoc, mul_comm r, hrr, one_mul]
        _ ≤ _ := this
    have hT2 : T ≤ r * (∑ j ∈ range n, r ^ j) * (((n : ℝ) + 1) * D - T) := by
      calc T ≤ cf * Q := hTQ
        _ ≤ cf * (r * (n * (((n : ℝ) + 1) * D - T))) := mul_le_mul_of_nonneg_left hQG' hcf0
        _ = r * (cf * n) * (((n : ℝ) + 1) * D - T) := by ring
        _ = _ := by rw [hcfn]
    -- conclude
    have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hG, geom_sum_succ]
    push_cast
    have key : ((n : ℝ) + 1) * D ≤
        (1 + r * ∑ j ∈ range n, r ^ j) * (((n : ℝ) + 1) * D - T) := by nlinarith [hT2]
    calc D = (1 / ((n : ℝ) + 1)) * (((n : ℝ) + 1) * D) := by field_simp
      _ ≤ (1 / ((n : ℝ) + 1)) * ((1 + r * ∑ j ∈ range n, r ^ j) * (((n : ℝ) + 1) * D - T)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by ring

theorem revelation_coeff_le_pow {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, ((1 - 2 * δ)⁻¹) ^ j ≤ ((1 - 2 * δ)⁻¹) ^ (k - 1) := by
  have h12 : 0 < 1 - 2 * δ := by linarith
  have hr1 : 1 ≤ (1 - 2 * δ)⁻¹ := by
    rw [one_le_inv₀ h12]; linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : ∑ j ∈ Finset.range k, ((1 - 2 * δ)⁻¹) ^ j ≤
      ∑ _j ∈ Finset.range k, ((1 - 2 * δ)⁻¹) ^ (k - 1) :=
    Finset.sum_le_sum fun j hj =>
      pow_le_pow_right₀ hr1 (by have := Finset.mem_range.mp hj; omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [one_div, inv_mul_le_iff₀ hk0]
  exact hsum

theorem revelation_coeff_le_exp {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) {k : ℕ} (hk : 1 ≤ k) :
    (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, ((1 - 2 * δ)⁻¹) ^ j ≤ Real.exp (4 * k * δ) := by
  have h12 : 0 < 1 - 2 * δ := by linarith
  refine (revelation_coeff_le_pow hδ0 (by linarith) hk).trans ?_
  have hr : (1 - 2 * δ)⁻¹ ≤ Real.exp (4 * δ) := by
    have h1 : (1 - 2 * δ)⁻¹ ≤ 1 + 4 * δ := by
      rw [inv_le_comm₀ h12 (by linarith)]
      · rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
        nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (4 * δ)])
  have hr0 : 0 ≤ (1 - 2 * δ)⁻¹ := (inv_pos.mpr h12).le
  calc ((1 - 2 * δ)⁻¹) ^ (k - 1) ≤ (Real.exp (4 * δ)) ^ (k - 1) := pow_le_pow_left₀ hr0 hr _
    _ = Real.exp (4 * δ * (k - 1 : ℕ)) := by rw [← Real.exp_nat_mul, mul_comm]
    _ ≤ Real.exp (4 * k * δ) := by
        refine Real.exp_le_exp.mpr ?_
        have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
        nlinarith

end UniformLSI.Lib.Reveal
