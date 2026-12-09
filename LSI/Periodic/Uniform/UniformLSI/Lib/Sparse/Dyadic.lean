module

public import Mathlib
public import UniformLSI.Lib.Sparse.TestB
public import UniformLSI.Lib.Sparse.Majorant
public import UniformLSI.Lib.Cluster.Ball

/-!
# Dyadic sums and support counting for `prop:sparse-jumps`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.Sparse

open UniformLSI UniformLSI.Lib.Mobile UniformLSI.Lib.PosSplit

noncomputable section

variable {d N : ℕ}

theorem dyad_pow_le {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    dyad L k ^ m ≤ L ^ m * (1 / 2 : ℝ) ^ k := by
  unfold dyad
  rw [div_pow, div_eq_mul_inv, ← pow_mul, one_div, inv_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ?_)
  nlinarith

theorem sum_dyad_pow_le {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) (K : Finset ℕ) :
    ∑ k ∈ K, dyad L k ^ m ≤ 2 * L ^ m := by
  set n := K.sup id + 1
  have hsub : K ⊆ Finset.range n := fun k hk =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  calc ∑ k ∈ K, dyad L k ^ m ≤ ∑ k ∈ Finset.range n, dyad L k ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg (dyad_pos hL k).le _
    _ ≤ ∑ k ∈ Finset.range n, L ^ m * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ => dyad_pow_le hL hm k
    _ = L ^ m * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
    _ ≤ L ^ m * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (by positivity)
    _ = 2 * L ^ m := by ring

theorem rpow_sq_neg {x : ℝ} (hx : 0 < x) (hd : 2 ≤ d) :
    (x ^ 2) ^ (-(((d : ℝ) - 2) / 2)) = (x ^ (d - 2))⁻¹ := by
  rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
  congr 1
  rw [← Real.rpow_natCast]
  congr 1
  rw [Nat.cast_sub hd]
  push_cast
  ring

open Classical in
theorem sum_suppI_jk_le (X : Config d N) (i : Fin N) (b : ℕ) {L : ℝ} (hL : 0 < L)
    (K : Finset ℕ) :
    ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K, suppI X i j b (dyad L k) ≤ 3 * b := by
  set T := (Finset.univ.erase i).filter fun j => ∃ ℓ ∈ K.image (dyad L), supp X i j b ℓ
  have hT : T.card ≤ b := card_supp_j_le X i b _ fun ℓ hℓ => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hℓ
    exact dyad_pos hL k
  have hinner : ∀ j ∈ Finset.univ.erase i, ∑ k ∈ K, suppI X i j b (dyad L k) ≤
      if j ∈ T then 3 else 0 := by
    intro j hj
    have e : ∑ k ∈ K, suppI X i j b (dyad L k) =
        ((K.filter fun k => supp X i j b (dyad L k)).card : ℝ) := by
      unfold suppI
      rw [Finset.sum_boole]
    rw [e]
    split_ifs with hjT
    · set r := torusDist (X i - X j)
      by_cases hr : 0 < r
      · have hsub : (K.filter fun k => supp X i j b (dyad L k)) ⊆
            K.filter fun k => dyad L k / 2 ≤ r ∧ r ≤ 3 * dyad L k := by
          intro k hk
          rw [Finset.mem_filter] at hk ⊢
          exact ⟨hk.1, hk.2.1, hk.2.2.1⟩
        have := (Finset.card_le_card hsub).trans (card_dyad_le L r hL hr K)
        exact_mod_cast this
      · have hE : (K.filter fun k => supp X i j b (dyad L k)) = ∅ := by
          refine Finset.filter_eq_empty_iff.2 fun k _ hs => hr ?_
          exact lt_of_lt_of_le (by have := dyad_pos hL k; linarith) hs.1
        rw [hE]; norm_num
    · have hE : (K.filter fun k => supp X i j b (dyad L k)) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun k hk hs => hjT ?_
        rw [Finset.mem_filter]
        exact ⟨hj, dyad L k, Finset.mem_image_of_mem _ hk, hs⟩
      rw [hE]; norm_num
  calc ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K, suppI X i j b (dyad L k)
      ≤ ∑ j ∈ Finset.univ.erase i, (if j ∈ T then (3 : ℝ) else 0) := Finset.sum_le_sum hinner
    _ = 3 * T.card := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have : (Finset.univ.erase i).filter (fun j => j ∈ T) = T := by
          ext j
          simp only [Finset.mem_filter, T]
          tauto
        rw [this]
    _ ≤ 3 * b := by
        have : (T.card : ℝ) ≤ b := by exact_mod_cast hT
        linarith

open Classical in
theorem sum_suppI_i_le (X : Config d N) (j : Fin N) (b : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∑ i ∈ Finset.univ.erase j, suppI X i j b ℓ ≤ b := by
  unfold suppI
  rw [Finset.sum_boole]
  exact_mod_cast card_supp_i_le X j b hℓ

theorem dyad_anti {L : ℝ} (hL : 0 < L) {k k' : ℕ} (h : k ≤ k') : dyad L k' ≤ dyad L k := by
  unfold dyad
  exact div_le_div_of_nonneg_left hL.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- A dyadic sum is at most twice its largest term. -/
theorem sum_dyad_pow_le_of_le {L c : ℝ} (hL : 0 < L) (hc : 0 ≤ c) {m : ℕ} (hm : 1 ≤ m)
    (K : Finset ℕ) (h : ∀ k ∈ K, dyad L k ^ m ≤ c) :
    ∑ k ∈ K, dyad L k ^ m ≤ 2 * c := by
  rcases K.eq_empty_or_nonempty with hK | hK
  · rw [hK, Finset.sum_empty]; linarith
  set k0 := K.min' hK
  have hk0 : ∀ k ∈ K, k0 ≤ k := fun k hk => K.min'_le k hk
  have e : ∀ k ∈ K, dyad L k = dyad (dyad L k0) (k - k0) := by
    intro k hk
    unfold dyad
    rw [div_div, ← pow_add, Nat.add_sub_cancel' (hk0 k hk)]
  calc ∑ k ∈ K, dyad L k ^ m = ∑ k ∈ K, dyad (dyad L k0) (k - k0) ^ m :=
        Finset.sum_congr rfl fun k hk => by rw [e k hk]
    _ = ∑ k' ∈ K.image (fun k => k - k0), dyad (dyad L k0) k' ^ m := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        have := hk0 x hx; have := hk0 y hy
        simp only at hxy
        omega
    _ ≤ 2 * dyad L k0 ^ m := sum_dyad_pow_le (dyad_pos hL k0) hm _
    _ ≤ 2 * c := by linarith [h k0 (K.min'_mem hK)]

theorem suppI_self (X : Config d N) (i : Fin N) (b : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    suppI X i i b ℓ = 0 := by
  classical
  unfold suppI
  rw [ite_neg']
  rintro ⟨h1, -⟩
  have h0 : torusDist (0 : Torus d) = 0 := by simp [torusDist]
  rw [sub_self, h0] at h1
  linarith

theorem suppI_update_le (X : Config d N) {i j : Fin N} (hij : i ≠ j) (b : ℕ) (ℓ : ℝ)
    (z : Torus d) :
    suppI (Function.update X i z) i j b ℓ ≤ if torusDist (X j - z) ≤ 3 * ℓ then 1 else 0 := by
  classical
  unfold suppI
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    have := h1.2.1
    rw [Function.update_self, Function.update_of_ne hij.symm, torusDist_comm] at this
    exact this
  · norm_num
  · exact le_rfl

theorem integral_ball_le (y : Torus d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ z, (if torusDist (y - z) ≤ ρ then (1 : ℝ) else 0) ∂torusHaar d ≤ (2 * ρ) ^ d := by
  have hmeas : Measurable fun z : Torus d => torusDist (y - z) :=
    continuous_torusDist.measurable.comp (measurable_const.sub measurable_id)
  have hm : Measurable fun z : Torus d => (if torusDist (y - z) ≤ ρ then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le hmeas measurable_const) measurable_const measurable_const
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => by
    simp only [Pi.zero_apply]; split_ifs <;> norm_num) hm.aestronglyMeasurable]
  have e : (fun z : Torus d => ENNReal.ofReal (if torusDist (y - z) ≤ ρ then (1 : ℝ) else 0)) =
      fun z => if torusDist (y - z) ≤ ρ then (1 : ℝ≥0∞) else 0 := by
    funext z; split_ifs <;> simp
  rw [e]
  have h := Cluster.torusHaar_near_le y hρ
  calc (∫⁻ z, (if torusDist (y - z) ≤ ρ then (1 : ℝ≥0∞) else 0) ∂torusHaar d).toReal
      ≤ (ENNReal.ofReal ((2 * ρ) ^ d)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = (2 * ρ) ^ d := ENNReal.toReal_ofReal (by positivity)

/-- `∑_i ∑_{j ≠ i} ∑_k 1{supp} ℓ_k² w_j ≤ 2 b L² ∑_j w_j`. -/
theorem sum_suppI_swap_le (X : Config d N) (b : ℕ) {L : ℝ} (hL : 0 < L) (K : Finset ℕ)
    (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K, suppI X i j b (dyad L k) * dyad L k ^ 2 * w j ≤
      2 * b * L ^ 2 * ∑ j, w j := by
  have e1 : ∀ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ K,
      suppI X i j b (dyad L k) * dyad L k ^ 2 * w j =
      ∑ j, ∑ k ∈ K, suppI X i j b (dyad L k) * dyad L k ^ 2 * w j := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp [suppI_self X i b (dyad_pos hL _)]
  simp_rw [e1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_comm]
  have e2 : ∀ k ∈ K, ∑ i, suppI X i j b (dyad L k) * dyad L k ^ 2 * w j =
      (∑ i ∈ Finset.univ.erase j, suppI X i j b (dyad L k)) * (dyad L k ^ 2 * w j) := by
    intro k _
    rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp [suppI_self X j b (dyad_pos hL _), mul_assoc]
  rw [Finset.sum_congr rfl e2]
  calc ∑ k ∈ K, (∑ i ∈ Finset.univ.erase j, suppI X i j b (dyad L k)) * (dyad L k ^ 2 * w j)
      ≤ ∑ k ∈ K, (b : ℝ) * (dyad L k ^ 2 * w j) := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (sum_suppI_i_le X j b (dyad_pos hL k))
          (mul_nonneg (sq_nonneg _) (hw j))
    _ = b * w j * ∑ k ∈ K, dyad L k ^ 2 := by rw [Finset.mul_sum]; congr 1; ext k; ring
    _ ≤ b * w j * (2 * L ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_dyad_pow_le hL (by norm_num) K)
          (mul_nonneg (Nat.cast_nonneg _) (hw j))
    _ = 2 * b * L ^ 2 * w j := by ring

end

end UniformLSI.Lib.Sparse
