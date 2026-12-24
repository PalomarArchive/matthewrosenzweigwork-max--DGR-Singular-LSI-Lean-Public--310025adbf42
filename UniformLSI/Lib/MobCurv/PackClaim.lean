module

public import Mathlib
public import UniformLSI.Lib.MobCurv.Pack

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace UniformLSI.Lib.MobCurv
open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Cluster
noncomputable section

theorem pow_bkt_le' {x : ℝ} (hx : 1 ≤ x) : 2 ^ (bkt x - 1) ≤ x := by
  unfold bkt
  simp only [Nat.add_sub_cancel]
  have hf : ⌊x⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 hx
    omega
  have h1 : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hf
  have h2 : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
  have h3 := Nat.floor_le (by linarith : (0 : ℝ) ≤ x)
  push_cast at h2
  linarith

theorem td_swap {d m : ℕ} (X : Config d m) (i k : Fin m) :
    torusDist (X i - X k) = torusDist (X k - X i) := by
  rw [← neg_sub, torusDist_neg]

/-- the shell sum summand -/
def shellF (d : ℕ) {m : ℕ} (X : Config d m) (δ : Fin m → ℝ) (Λ : ℝ) (i k : Fin m) : ℝ :=
  ((1 + torusDist (X i - X k) / (Λ * δ i)) ^ (d + 1))⁻¹

theorem shell_a (d : ℕ) {C0 : ℝ} (hds : ∀ (m : ℕ) (X : Config d m) (S : Finset (Fin m)) (c : Torus d)
    (t Λ : ℝ), 0 < t → 1 ≤ Λ → (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → t ≤ torusDist (X s - X s')) →
    ∑ s ∈ S, ((1 + torusDist (c - X s) / (Λ * t)) ^ (d + 1))⁻¹ ≤ C0 * Λ ^ (d + 1))
    {τ : ℝ} (m : ℕ) (X : Config d m) (δ : Fin m → ℝ) (A : Finset (Fin m)) (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hδ : ∀ k k', k ≠ k' → δ k ≤ torusDist (X k - X k')) (hpos : ∀ i ∈ A, 0 < δ i) :
    ∑ i ∈ A, δ i ^ (-τ) * ∑ k ∈ (Finset.univ.erase i).filter (fun k => δ i ≤ δ k),
        shellF d X δ Λ i k ≤ C0 * Λ ^ (d + 1) * ∑ i ∈ A, δ i ^ (-τ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := hds m X ((Finset.univ.erase i).filter (fun k => δ i ≤ δ k)) (X i) (δ i) Λ (hpos i hi) hΛ
    (by
      intro s hs s' hs' hss
      simp only [Finset.mem_filter, Finset.mem_erase] at hs hs'
      exact (hs.2).trans ((hδ s s' hss)))
  have : 0 ≤ δ i ^ (-τ) := Real.rpow_nonneg (hpos i hi).le _
  calc δ i ^ (-τ) * ∑ k ∈ (Finset.univ.erase i).filter (fun k => δ i ≤ δ k), shellF d X δ Λ i k
      ≤ δ i ^ (-τ) * (C0 * Λ ^ (d + 1)) := mul_le_mul_of_nonneg_left h this
    _ = _ := by ring

theorem shell_b (d : ℕ) {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hds : ∀ (m : ℕ) (X : Config d m) (S : Finset (Fin m)) (c : Torus d)
    (t Λ : ℝ), 0 < t → 1 ≤ Λ → (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → t ≤ torusDist (X s - X s')) →
    ∑ s ∈ S, ((1 + torusDist (c - X s) / (Λ * t)) ^ (d + 1))⁻¹ ≤ C0 * Λ ^ (d + 1))
    {τ : ℝ} (hτ : 1 ≤ τ) (m : ℕ) (X : Config d m) (δ : Fin m → ℝ) (A : Finset (Fin m)) (h Λ : ℝ)
    (hh : 0 < h) (hΛ : 1 ≤ Λ)
    (hδ : ∀ k k', k ≠ k' → δ k ≤ torusDist (X k - X k')) (hA : ∀ i ∈ A, h ≤ δ i) (k : Fin m) :
    ∑ i ∈ A.filter (fun i => i ≠ k ∧ δ k < δ i), δ i ^ (-τ) * shellF d X δ Λ i k ≤
      4 * C0 * (2 * Λ) ^ (d + 1) * (max (δ k) h) ^ (-τ) := by
  set s := max (δ k) h with hs
  have hs0 : 0 < s := lt_of_lt_of_le hh (le_max_right _ _)
  set T := A.filter (fun i => i ≠ k ∧ δ k < δ i) with hT
  have hTs : ∀ i ∈ T, s ≤ δ i := by
    intro i hi
    simp only [hT, Finset.mem_filter] at hi
    exact max_le hi.2.2.le (hA i hi.1)
  set c : ℝ := 2 * C0 * (2 * Λ) ^ (d + 1) * s ^ (-τ) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ s ^ (-τ) := Real.rpow_nonneg hs0.le _
    positivity
  have key := sum_buckets T (fun i => bkt (δ i / s)) (fun i => δ i ^ (-τ) * shellF d X δ Λ i k)
    (fun n => c * (1 / 2 : ℝ) ^ n) (2 * c) ?_ (fun N => geom_half_le c hc0 N)
  · calc _ ≤ 2 * c := key
      _ = _ := by rw [hc]; ring
  · intro n
    by_cases hn : n = 0
    · subst hn
      have : T.filter (fun i => bkt (δ i / s) = 0) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i _ => ?_
        unfold bkt; omega
      rw [this]; simp only [Finset.sum_empty]; exact mul_nonneg hc0 (pow_nonneg (by norm_num) _)
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      set Sn := T.filter (fun i => bkt (δ i / s) = n'.succ) with hSn
      set t : ℝ := 2 ^ n' * s with ht
      have ht0 : 0 < t := by positivity
      have hmem : ∀ i ∈ Sn, t ≤ δ i ∧ δ i < 2 * t := by
        intro i hi
        simp only [hSn, Finset.mem_filter] at hi
        obtain ⟨hiT, hib⟩ := hi
        have hdi := hTs i hiT
        have h1 : 1 ≤ δ i / s := by rw [le_div_iff₀ hs0]; linarith
        have h2 := pow_bkt_le' h1
        have h3 := lt_pow_bkt (by linarith : (0 : ℝ) ≤ δ i / s)
        rw [hib] at h2 h3
        simp only [Nat.succ_sub_one] at h2
        constructor
        · rw [ht]; rw [le_div_iff₀ hs0] at h2; linarith
        · have : δ i < 2 ^ (n'.succ) * s := by rw [div_lt_iff₀ hs0] at h3; exact h3
          have e : (2 : ℝ) ^ (n'.succ) = 2 * 2 ^ n' := by rw [pow_succ']
          rw [ht]; rw [e] at this; linarith
      have hsep : ∀ i ∈ Sn, ∀ i' ∈ Sn, i ≠ i' → t ≤ torusDist (X i - X i') := by
        intro i hi i' hi' hii
        exact (hmem i hi).1.trans (hδ i i' hii)
      have hdsn := hds m X Sn (X k) t (2 * Λ) ht0 (by linarith) hsep
      have hterm : ∀ i ∈ Sn, δ i ^ (-τ) * shellF d X δ Λ i k ≤
          t ^ (-τ) * ((1 + torusDist (X k - X i) / (2 * Λ * t)) ^ (d + 1))⁻¹ := by
        intro i hi
        obtain ⟨h1, h2⟩ := hmem i hi
        have hdi : 0 < δ i := lt_of_lt_of_le ht0 h1
        have e1 : δ i ^ (-τ) ≤ t ^ (-τ) := Real.rpow_le_rpow_of_nonpos ht0 h1 (by linarith)
        have e2 : shellF d X δ Λ i k ≤ ((1 + torusDist (X k - X i) / (2 * Λ * t)) ^ (d + 1))⁻¹ := by
          unfold shellF
          rw [td_swap X i k]
          have hD := torusDist_nonneg (X k - X i)
          have : torusDist (X k - X i) / (2 * Λ * t) ≤ torusDist (X k - X i) / (Λ * δ i) := by
            apply div_le_div_of_nonneg_left hD (by positivity); nlinarith
          have h3 : 1 + torusDist (X k - X i) / (2 * Λ * t) ≤ 1 + torusDist (X k - X i) / (Λ * δ i) := by linarith
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h3 _)
        have hnn : 0 ≤ shellF d X δ Λ i k := by
          unfold shellF
          have := div_nonneg (torusDist_nonneg (X i - X k)) (by positivity : 0 ≤ Λ * δ i)
          exact inv_nonneg.2 (pow_nonneg (by linarith) _)
        exact mul_le_mul e1 e2 hnn (Real.rpow_nonneg ht0.le _)
      have hsum : ∑ i ∈ Sn, δ i ^ (-τ) * shellF d X δ Λ i k ≤ t ^ (-τ) * (C0 * (2 * Λ) ^ (d + 1)) := by
        calc _ ≤ ∑ i ∈ Sn, t ^ (-τ) * ((1 + torusDist (X k - X i) / (2 * Λ * t)) ^ (d + 1))⁻¹ :=
              Finset.sum_le_sum hterm
          _ = t ^ (-τ) * ∑ i ∈ Sn, ((1 + torusDist (X k - X i) / (2 * Λ * t)) ^ (d + 1))⁻¹ := by
              rw [Finset.mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left hdsn (Real.rpow_nonneg ht0.le _)
      refine hsum.trans ?_
      have hp : ((2 : ℝ) ^ n') ^ (-τ) ≤ 2 * (1 / 2 : ℝ) ^ (n'.succ) := by
        have h1 : (1 : ℝ) ≤ 2 ^ n' := one_le_pow₀ (by norm_num)
        calc ((2 : ℝ) ^ n') ^ (-τ) ≤ ((2 : ℝ) ^ n') ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
          _ = 2 * (1 / 2 : ℝ) ^ (n'.succ) := by
              rw [Real.rpow_neg_one, pow_succ]
              simp only [one_div, inv_pow]
              ring
      have hsn : 0 ≤ s ^ (-τ) * (C0 * (2 * Λ) ^ (d + 1)) := by
        have : 0 ≤ s ^ (-τ) := Real.rpow_nonneg hs0.le _
        positivity
      calc t ^ (-τ) * (C0 * (2 * Λ) ^ (d + 1))
          = ((2 : ℝ) ^ n') ^ (-τ) * (s ^ (-τ) * (C0 * (2 * Λ) ^ (d + 1))) := by
            rw [ht, Real.mul_rpow (by positivity) hs0.le]; ring
        _ ≤ (2 * (1 / 2 : ℝ) ^ (n'.succ)) * (s ^ (-τ) * (C0 * (2 * Λ) ^ (d + 1))) :=
            mul_le_mul_of_nonneg_right hp hsn
        _ = c * (1 / 2 : ℝ) ^ (n'.succ) := by rw [hc]; ring


theorem claim_shell (d : ℕ) {τ : ℝ} (hτ : 1 ≤ τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (X : Config d m) (δ : Fin m → ℝ) (A : Finset (Fin m)) (h Λ : ℝ),
      0 < h → 1 ≤ Λ → (∀ k k', k ≠ k' → δ k ≤ torusDist (X k - X k')) → (∀ i ∈ A, h ≤ δ i) →
      ∑ i ∈ A, δ i ^ (-τ) * ∑ k ∈ Finset.univ.erase i, shellF d X δ Λ i k ≤
        C * Λ ^ (d + 1) * ∑ k, (max (δ k) h) ^ (-τ) := by
  obtain ⟨C0, hC01, hds⟩ := ds_sum d
  have hC0 : 0 ≤ C0 := by linarith
  refine ⟨(1 + 4 * 2 ^ (d + 1)) * C0, by positivity, ?_⟩
  intro m X δ A h Λ hh hΛ hδ hA
  have hpos : ∀ i ∈ A, 0 < δ i := fun i hi => lt_of_lt_of_le hh (hA i hi)
  have hΛ0 : 0 < Λ := by linarith
  have hrho : ∀ k, 0 ≤ (max (δ k) h) ^ (-τ) :=
    fun k => Real.rpow_nonneg (le_trans hh.le (le_max_right _ _)) _
  -- the sum of `δ_i^{-τ}` over `A` is bounded by the full sum
  have hAsum : ∑ i ∈ A, δ i ^ (-τ) ≤ ∑ k, (max (δ k) h) ^ (-τ) := by
    calc ∑ i ∈ A, δ i ^ (-τ) = ∑ i ∈ A, (max (δ i) h) ^ (-τ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [max_eq_left (hA i hi)]
      _ ≤ ∑ k, (max (δ k) h) ^ (-τ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hrho k
  have hsplit : ∀ i, δ i ^ (-τ) * ∑ k ∈ Finset.univ.erase i, shellF d X δ Λ i k =
      δ i ^ (-τ) * ∑ k ∈ (Finset.univ.erase i).filter (fun k => δ i ≤ δ k), shellF d X δ Λ i k +
      δ i ^ (-τ) * ∑ k ∈ (Finset.univ.erase i).filter (fun k => ¬ δ i ≤ δ k), shellF d X δ Λ i k := by
    intro i
    rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
  simp only [hsplit, Finset.sum_add_distrib]
  have ha := shell_a d hds (τ := τ) m X δ A Λ hΛ hδ hpos
  have hb : ∑ i ∈ A, δ i ^ (-τ) * ∑ k ∈ (Finset.univ.erase i).filter (fun k => ¬ δ i ≤ δ k),
      shellF d X δ Λ i k ≤ 4 * C0 * (2 * Λ) ^ (d + 1) * ∑ k, (max (δ k) h) ^ (-τ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun k => A.filter (fun i => i ≠ k ∧ δ k < δ i))]
    · refine Finset.sum_le_sum fun k _ => ?_
      exact shell_b d hC0 hds hτ m X δ A h Λ hh hΛ hδ hA k
    · intro i k
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, not_le]
      constructor
      · rintro ⟨hi, hki, hlt⟩; exact ⟨hi, Ne.symm hki, hlt⟩
      · rintro ⟨hi, hik, hlt⟩; exact ⟨hi, Ne.symm hik, hlt⟩
  have hpowd : (2 * Λ) ^ (d + 1) = 2 ^ (d + 1) * Λ ^ (d + 1) := mul_pow _ _ _
  have hS0 : 0 ≤ ∑ k, (max (δ k) h) ^ (-τ) := Finset.sum_nonneg fun k _ => hrho k
  have h1 : C0 * Λ ^ (d + 1) * ∑ i ∈ A, δ i ^ (-τ) ≤ C0 * Λ ^ (d + 1) * ∑ k, (max (δ k) h) ^ (-τ) :=
    mul_le_mul_of_nonneg_left hAsum (by positivity)
  rw [hpowd] at hb
  nlinarith [mul_nonneg (mul_nonneg hC0 (pow_nonneg hΛ0.le (d + 1))) hS0]

end
end UniformLSI.Lib.MobCurv
