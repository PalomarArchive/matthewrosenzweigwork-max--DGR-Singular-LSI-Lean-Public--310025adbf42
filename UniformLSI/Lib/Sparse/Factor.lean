module

public import Mathlib
public import UniformLSI.Lib.Sparse.Fibre

/-!
# Factorization of the augmented density along a two-label fibre

`gibbsWeight(X^{ij→u}) · siteWeight(X^{ij→u}, i, z) = c(X, z) · q_i(u₀) q_j(u₁) e^{-V(u)}` with the
fibre potential `V = fibV`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.ReplGap

noncomputable section

variable {d N : ℕ}

/-- The labels other than `i, j`. -/
def pairO (i j : Fin N) : Finset (Fin N) := (Finset.univ.erase i).erase j

theorem mem_pairO {i j k : Fin N} (hk : k ∈ pairO i j) : k ≠ i ∧ k ≠ j := by
  unfold pairO at hk
  exact ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk), Finset.ne_of_mem_erase hk⟩

theorem sum_erase_left {i j : Fin N} (hij : i ≠ j) (F : Fin N → ℝ) :
    ∑ k ∈ Finset.univ.erase i, F k = F j + ∑ k ∈ pairO i j, F k :=
  (Finset.add_sum_erase _ F (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)).symm

theorem sum_erase_right {i j : Fin N} (hij : i ≠ j) (F : Fin N → ℝ) :
    ∑ k ∈ Finset.univ.erase j, F k = F i + ∑ k ∈ pairO i j, F k := by
  have e : pairO i j = (Finset.univ.erase j).erase i := Finset.erase_right_comm
  rw [e]
  exact (Finset.add_sum_erase _ F (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)).symm

theorem prod_pair {i j : Fin N} (hij : i ≠ j) (F : Fin N → ℝ) :
    ∏ k, F k = F i * F j * ∏ k ∈ pairO i j, F k := by
  rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) F
      (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  rw [pairO, mul_assoc]

/-- The `u`-dependent pair energy on the fibre. -/
def pairT (g : Torus d → ℝ) (X : Config d N) (i j : Fin N) (u : Config d 2) : ℝ :=
  g (u 0 - u 1) + ∑ k ∈ pairO i j, g (u 0 - X k) + ∑ k ∈ pairO i j, g (u 1 - X k)

theorem pairUpd_update_left {i j : Fin N} (hij : i ≠ j) (X : Config d N) (u : Config d 2)
    (a : Torus d) : pairUpd X i j ![a, u 1] = Function.update (pairUpd X i j u) i a := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [pairUpd, hij]
  · by_cases hkj : k = j
    · subst hkj; simp [pairUpd, hki]
    · simp [pairUpd, hki, hkj]

theorem pairUpd_update_right {i j : Fin N} (X : Config d N) (u : Config d 2) (b : Torus d) :
    pairUpd X i j ![u 0, b] = Function.update (pairUpd X i j u) j b := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp [pairUpd]
  · by_cases hki : k = i
    · subst hki; simp [pairUpd, hkj]
    · simp [pairUpd, hki, hkj]

section Energy

variable {g : Torus d → ℝ} (hge : ∀ x, g (-x) = g x)
include hge

theorem pairEnergy_eq_self (i : Fin N) (Z : Config d N) :
    pairEnergy g Z = restPE g i Z + ∑ k ∈ Finset.univ.erase i, g (Z i - Z k) := by
  conv_lhs => rw [← Function.update_eq_self i Z]
  exact pairEnergy_update hge i Z (Z i)

omit hge in
theorem sum_pairUpd_left {i j : Fin N} (hij : i ≠ j) (X : Config d N) (u : Config d 2)
    (w : Torus d) :
    ∑ k ∈ Finset.univ.erase i, g (w - pairUpd X i j u k) =
      g (w - u 1) + ∑ k ∈ pairO i j, g (w - X k) := by
  rw [sum_erase_left hij, pairUpd_apply_right]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [pairUpd_apply_other X (mem_pairO hk).1 (mem_pairO hk).2]

omit hge in
theorem sum_pairUpd_right {i j : Fin N} (hij : i ≠ j) (X : Config d N) (u : Config d 2)
    (w : Torus d) :
    ∑ k ∈ Finset.univ.erase j, g (w - pairUpd X i j u k) =
      g (w - u 0) + ∑ k ∈ pairO i j, g (w - X k) := by
  rw [sum_erase_right hij, pairUpd_apply_left X hij]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [pairUpd_apply_other X (mem_pairO hk).1 (mem_pairO hk).2]

theorem pe_shift_left {i j : Fin N} (hij : i ≠ j) (X : Config d N) (u : Config d 2)
    (a : Torus d) :
    pairEnergy g (pairUpd X i j ![a, u 1]) - pairT g X i j ![a, u 1] =
      pairEnergy g (pairUpd X i j u) - pairT g X i j u := by
  rw [pairUpd_update_left hij, pairEnergy_update hge i, pairEnergy_eq_self hge i (pairUpd X i j u),
    sum_pairUpd_left hij, sum_pairUpd_left hij, pairUpd_apply_left X hij]
  simp only [pairT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem pe_shift_right {i j : Fin N} (hij : i ≠ j) (X : Config d N) (u : Config d 2)
    (b : Torus d) :
    pairEnergy g (pairUpd X i j ![u 0, b]) - pairT g X i j ![u 0, b] =
      pairEnergy g (pairUpd X i j u) - pairT g X i j u := by
  rw [pairUpd_update_right, pairEnergy_update hge j, pairEnergy_eq_self hge j (pairUpd X i j u),
    sum_pairUpd_right hij, sum_pairUpd_right hij, pairUpd_apply_right]
  have e1 : g (b - u 0) = g (u 0 - b) := by rw [← hge, neg_sub]
  have e2 : g (u 1 - u 0) = g (u 0 - u 1) := by rw [← hge, neg_sub]
  simp only [pairT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, e1, e2]
  ring

theorem pairEnergy_pairUpd {i j : Fin N} (hij : i ≠ j) (X : Config d N) (u : Config d 2) :
    pairEnergy g (pairUpd X i j u) =
      pairT g X i j u + (pairEnergy g X - pairT g X i j ![X i, X j]) := by
  have h1 := pe_shift_left hge hij X u (X i)
  have h2 := pe_shift_right hge hij X ![X i, u 1] (X j)
  simp only [Matrix.cons_val_zero] at h2
  rw [pairUpd_self X hij] at h2
  linarith

/-- The `u`-independent factor. -/
def cfac (g : Torus d → ℝ) (β : ℝ) (q : Fin N → Torus d → ℝ) (X : Config d N) (i j : Fin N)
    (z : Torus d) : ℝ :=
  Real.exp (-(β / N) * (pairEnergy g X - pairT g X i j ![X i, X j])) *
    (∏ k ∈ pairO i j, q k (X k)) *
    (q i z * Real.exp (-(β / N * ∑ k ∈ pairO i j, g (z - X k))))

omit hge in
theorem cfac_nonneg (β : ℝ) {q : Fin N → Torus d → ℝ} (hq0 : ∀ i z, 0 ≤ q i z) (X : Config d N)
    (i j : Fin N) (z : Torus d) : 0 ≤ cfac g β q X i j z := by
  unfold cfac
  have := Finset.prod_nonneg fun k (_ : k ∈ pairO i j) => hq0 k (X k)
  have := hq0 i z
  positivity

theorem gibbs_site_fibre (β : ℝ) (q : Fin N → Torus d → ℝ) {i j : Fin N} (hij : i ≠ j)
    (X : Config d N) (z : Torus d) (u : Config d 2) :
    gibbsWeight g β q (pairUpd X i j u) * siteWeight g β q (pairUpd X i j u) i z =
      cfac g β q X i j z *
        (q i (u 0) * q j (u 1) * Real.exp (-fibV g (β / N) (pairO i j) X z u)) := by
  unfold gibbsWeight siteWeight sitePot cfac
  rw [pairEnergy_pairUpd hge hij, prod_pair hij, sum_pairUpd_left hij, fibV_eq,
    pairUpd_apply_left X hij, pairUpd_apply_right]
  have hO : ∏ k ∈ pairO i j, q k (pairUpd X i j u k) = ∏ k ∈ pairO i j, q k (X k) :=
    Finset.prod_congr rfl fun k hk => by
      rw [pairUpd_apply_other X (mem_pairO hk).1 (mem_pairO hk).2]
  rw [hO]
  have e1 : g (z - u 1) = g (u 1 - z) := by rw [← hge, neg_sub]
  rw [e1]
  set C := pairEnergy g X - pairT g X i j ![X i, X j]
  set T := pairT g X i j u with hT
  set SO := ∑ k ∈ pairO i j, g (z - X k)
  set PO := ∏ k ∈ pairO i j, q k (X k)
  have key : -(β / N) * (T + C) + -(β / N * (g (u 1 - z) + SO)) =
      -(β / N) * C + -(β / N * SO) + -(β / N * (g (u 0 - u 1) + ∑ k ∈ pairO i j, g (u 0 - X k) +
        ∑ k ∈ pairO i j, g (u 1 - X k) + g (u 1 - z))) := by
    rw [hT]; unfold pairT; ring
  calc Real.exp (-(β / N) * (T + C)) * (q i (u 0) * q j (u 1) * PO) *
        (q i z * Real.exp (-(β / N * (g (u 1 - z) + SO))))
      = (q i (u 0) * q j (u 1) * PO * q i z) *
          Real.exp (-(β / N) * (T + C) + -(β / N * (g (u 1 - z) + SO))) := by
        rw [Real.exp_add]; ring
    _ = (q i (u 0) * q j (u 1) * PO * q i z) *
          Real.exp (-(β / N) * C + -(β / N * SO) + -(β / N * (g (u 0 - u 1) +
            ∑ k ∈ pairO i j, g (u 0 - X k) + ∑ k ∈ pairO i j, g (u 1 - X k) + g (u 1 - z)))) := by
        rw [key]
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

end Energy

end

end UniformLSI.Lib.Sparse
