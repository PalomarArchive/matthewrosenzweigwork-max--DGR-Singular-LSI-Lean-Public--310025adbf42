module

public import Mathlib
public import UniformLSI.Lib.Mobile.Weights

/-!
# Neighbour-count lower bound for the weight denominator at a neighbour
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

theorem torusDist_add_le_m {d : ℕ} (x y : Torus d) :
    torusDist (x + y) ≤ torusDist x + torusDist y := by
  have key : ∀ z : Torus d,
      torusDist z = ‖(WithLp.toLp 2 (fun j => ‖z j‖) : EuclideanSpace ℝ (Fin d))‖ := by
    intro z
    rw [EuclideanSpace.norm_eq, torusDist]
    simp
  rw [key, key, key]
  calc ‖(WithLp.toLp 2 (fun j => ‖(x + y) j‖) : EuclideanSpace ℝ (Fin d))‖
      ≤ ‖(WithLp.toLp 2 (fun j => ‖x j‖) : EuclideanSpace ℝ (Fin d)) +
          (WithLp.toLp 2 (fun j => ‖y j‖) : EuclideanSpace ℝ (Fin d))‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
        simp only [Real.norm_eq_abs, abs_norm, PiLp.add_apply]
        have h1 : ‖(x + y) j‖ ≤ ‖x j‖ + ‖y j‖ := norm_add_le _ _
        have h2 : 0 ≤ ‖(x + y) j‖ := norm_nonneg _
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x j‖ + ‖y j‖)]
        exact pow_le_pow_left₀ h2 h1 2
    _ ≤ _ := norm_add_le _ _

theorem torusDist_neg_m {d : ℕ} (x : Torus d) : torusDist (-x) = torusDist x := by
  simp [torusDist]

theorem torusDist_sub_le_m {d : ℕ} (x y : Torus d) :
    torusDist (x - y) ≤ torusDist x + torusDist y := by
  rw [sub_eq_add_neg]
  exact (torusDist_add_le_m x (-y)).trans (by rw [torusDist_neg_m])

theorem nW_lower_nbr (d : ℕ) {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (X : Config d m) (i j : Fin m) (ℓ L : ℝ), 0 < ℓ → ℓ ≤ 1 / 4 →
      1 ≤ L → torusDist (X i - X j) ≤ ℓ →
        c * (1 + ((Finset.univ.erase i).filter fun k => torusDist (X i - X k) ≤ ℓ).card)
          ≤ nW b ℓ L X i j (X j) := by
  classical
  set M : ℝ := max Cb 0 with hM
  set c0 : ℝ := (1 + 4 * M) ^ (-(((d : ℝ) + 1) / 2)) with hc0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hc0pos : 0 < c0 := Real.rpow_pos_of_pos (by linarith) _
  have hc0le : c0 ≤ 1 := by
    rw [hc0]
    refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ?_
    have : (0 : ℝ) ≤ ((d : ℝ) + 1) / 2 := by positivity
    linarith
  refine ⟨c0 / 2, by positivity, fun m X i j ℓ L hℓ hℓ1 hL hij => ?_⟩
  set S := (Finset.univ.erase i).filter fun k => torusDist (X i - X k) ≤ ℓ with hS
  set S' := ((Finset.univ.erase i).erase j).filter fun k => torusDist (X i - X k) ≤ ℓ with hS'
  have hchi : ∀ k ∈ S', c0 ≤ chiW d b ℓ L (X j - X k) := by
    intro k hk
    have hkd : torusDist (X i - X k) ≤ ℓ := (Finset.mem_filter.mp hk).2
    have hjk : torusDist (X j - X k) ≤ 2 * ℓ := by
      have e : X j - X k = (X i - X k) - (X i - X j) := by abel
      rw [e]
      have := torusDist_sub_le_m (X i - X k) (X i - X j)
      linarith
    have hb0 := hb.b_nonneg (X j - X k)
    have hbu : b (X j - X k) ≤ M * (4 * ℓ ^ 2) := by
      have h1 := (hb.comparable (X j - X k)).2
      have h2 : torusDist (X j - X k) ^ 2 ≤ (2 * ℓ) ^ 2 :=
        pow_le_pow_left₀ (torusDist_nonneg' _) hjk 2
      calc b (X j - X k) ≤ Cb * torusDist (X j - X k) ^ 2 := h1
        _ ≤ M * torusDist (X j - X k) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ M * (2 * ℓ) ^ 2 := mul_le_mul_of_nonneg_left h2 hM0
        _ = M * (4 * ℓ ^ 2) := by ring
    have hq : b (X j - X k) / (L * ℓ) ^ 2 ≤ 4 * M := by
      have hLl : ℓ ^ 2 ≤ (L * ℓ) ^ 2 := by
        have : ℓ ≤ L * ℓ := by nlinarith
        exact pow_le_pow_left₀ hℓ.le this 2
      have hpos : 0 < (L * ℓ) ^ 2 := by positivity
      rw [div_le_iff₀ hpos]
      calc b (X j - X k) ≤ M * (4 * ℓ ^ 2) := hbu
        _ = 4 * M * ℓ ^ 2 := by ring
        _ ≤ 4 * M * (L * ℓ) ^ 2 := mul_le_mul_of_nonneg_left hLl (by positivity)
    have hq0 : 0 ≤ b (X j - X k) / (L * ℓ) ^ 2 := div_nonneg hb0 (sq_nonneg _)
    unfold chiW
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
      (by have : (0 : ℝ) ≤ ((d : ℝ) + 1) / 2 := by positivity
          linarith)
  have hsum : (S'.card : ℝ) * c0 ≤ ∑ k ∈ ((Finset.univ.erase i).erase j),
      chiW d b ℓ L (X j - X k) := by
    calc (S'.card : ℝ) * c0 = ∑ k ∈ S', c0 := by simp
      _ ≤ ∑ k ∈ S', chiW d b ℓ L (X j - X k) := Finset.sum_le_sum hchi
      _ ≤ ∑ k ∈ ((Finset.univ.erase i).erase j), chiW d b ℓ L (X j - X k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun k _ _ => chiW_nonneg hb ℓ L _
  have hcard : S.card ≤ S'.card + 1 := by
    have : S ⊆ insert j S' := by
      intro k hk
      rw [hS, Finset.mem_filter, Finset.mem_erase] at hk
      by_cases hkj : k = j
      · exact Finset.mem_insert.mpr (Or.inl hkj)
      · refine Finset.mem_insert_of_mem ?_
        rw [hS', Finset.mem_filter, Finset.mem_erase, Finset.mem_erase]
        exact ⟨⟨hkj, hk.1.1, hk.1.2⟩, hk.2⟩
    exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
  have hnW : nW b ℓ L X i j (X j) = 1 + ∑ k ∈ ((Finset.univ.erase i).erase j),
      chiW d b ℓ L (X j - X k) := rfl
  have hcardR : (S.card : ℝ) ≤ S'.card + 1 := by exact_mod_cast hcard
  rw [hnW]
  have h0 : (0 : ℝ) ≤ S'.card := Nat.cast_nonneg _
  nlinarith [mul_nonneg hc0pos.le h0, mul_nonneg hc0pos.le (sub_nonneg.mpr hcardR)]

end

end UniformLSI.Lib.Mobile
