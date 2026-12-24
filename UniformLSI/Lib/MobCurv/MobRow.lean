module

public import Mathlib
public import UniformLSI.Lib.MobCurv.GBdd

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

theorem pairEnergy_eq {d m : ℕ} (g : Torus d → ℝ) (X : Config d m) :
    pairEnergy g X = ∑ i, ∑ j ∈ Finset.Ioi i, g (X i - X j) := by
  classical
  rw [← sum_pairs_eq (fun i j => g (X i - X j))]
  simp [pairEnergy, pairs, Finset.sum_filter, Fintype.sum_prod_type]

theorem row_general {m : ℕ} (g : Fin m → Fin m → ℝ) (hg : ∀ i j, 0 ≤ g i j) {p : ℝ} (hp : 1 ≤ p)
    {lam : ℝ} (hl : 0 ≤ lam) :
    ∑ i, (lam * ∑ j ∈ Finset.univ.erase i, g i j) ^ p ≤
      (lam * m) ^ (p - 1) * (lam * ∑ i, ∑ j ∈ Finset.univ.erase i, g i j ^ p) := by
  classical
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hper : ∀ i, (lam * ∑ j ∈ Finset.univ.erase i, g i j) ^ p ≤
      lam ^ p * ((m : ℝ) ^ (p - 1) * ∑ j ∈ Finset.univ.erase i, g i j ^ p) := by
    intro i
    rw [Real.mul_rpow hl (Finset.sum_nonneg fun j _ => hg i j)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hl _)
    have h1 := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ.erase i) (g i) hp
    have e1 : ∑ j ∈ Finset.univ.erase i, |g i j| = ∑ j ∈ Finset.univ.erase i, g i j :=
      Finset.sum_congr rfl fun j _ => abs_of_nonneg (hg i j)
    have e2 : ∑ j ∈ Finset.univ.erase i, |g i j| ^ p = ∑ j ∈ Finset.univ.erase i, g i j ^ p :=
      Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (hg i j)]
    rw [e1, e2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (hg i j) _))
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)
    have : (Finset.univ.erase i).card ≤ m := by
      calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_erase_le
        _ = m := by simp
    exact_mod_cast this
  have hlp : lam ^ p = lam ^ (p - 1) * lam := by
    by_cases h0 : lam = 0
    · subst h0
      rw [Real.zero_rpow (by linarith), mul_zero]
    · rw [Real.rpow_sub_one h0, div_mul_cancel₀ _ h0]
  calc ∑ i, (lam * ∑ j ∈ Finset.univ.erase i, g i j) ^ p
      ≤ ∑ i, lam ^ p * ((m : ℝ) ^ (p - 1) * ∑ j ∈ Finset.univ.erase i, g i j ^ p) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = (lam * m) ^ (p - 1) * (lam * ∑ i, ∑ j ∈ Finset.univ.erase i, g i j ^ p) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Real.mul_rpow hl hm0, hlp]; ring

theorem sum_erase_const_le {m : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, c ≤ (m : ℝ) ^ 2 * c := by
  classical
  have h1 : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, c ≤ (m : ℝ) * c := by
    intro i
    calc ∑ j ∈ Finset.univ.erase i, c ≤ ∑ j : Fin m, c :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hc
      _ = (m : ℝ) * c := by simp
  calc _ ≤ ∑ i : Fin m, (m : ℝ) * c := Finset.sum_le_sum fun i _ => h1 i
    _ = (m : ℝ) ^ 2 * c := by simp; ring

theorem sum_Ioi_le_erase {m : ℕ} (f : Fin m → Fin m → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    ∑ i, ∑ j ∈ Finset.Ioi i, f i j ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, f i j := by
  refine Finset.sum_le_sum fun i _ => ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hf i j
  intro j hj
  exact Finset.mem_erase.2 ⟨ne_of_gt (Finset.mem_Ioi.1 hj), Finset.mem_univ _⟩

theorem M_le_one_add {M p : ℝ} (hM : 0 ≤ M) (hp : 1 ≤ p) : M ≤ 1 + M ^ p := by
  rcases le_total M 1 with h | h
  · have := Real.rpow_nonneg hM p; linarith
  · have := Real.self_le_rpow_of_one_le h hp; linarith

theorem M_rpow_eq_tt (d : ℕ) (hd : 3 ≤ d) (α : ℝ) {m : ℕ} (X : Config d m) (h : ℝ) (i j : Fin m) :
    ((max (torusDist (X i - X j)) h) ^ (-((d : ℝ) - 2))) ^ mcExp d α = tt d α h X i j := by
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : 0 ≤ max (torusDist (X i - X j)) h := le_max_of_le_left (torusDist_nonneg _)
  rw [← Real.rpow_mul h0]
  unfold tt mcExp
  have hne : (d : ℝ) - 2 ≠ 0 := by linarith
  congr 1
  field_simp

end
end UniformLSI.Lib.MobCurv
