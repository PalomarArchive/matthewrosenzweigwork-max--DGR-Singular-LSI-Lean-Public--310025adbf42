module

public import Mathlib
public import UniformLSI.Lib.MobCurv.Defs

/-!
# The dyadic scales of the mobile matrix
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

theorem mcScale_pos (k : ℕ) : 0 < mcScale k := by unfold mcScale; positivity

theorem mcScale_le_quarter (k : ℕ) : mcScale k ≤ 1 / 4 := by
  unfold mcScale
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem mcScale_succ (k : ℕ) : mcScale (k + 1) = mcScale k / 2 := by
  unfold mcScale; rw [pow_succ]; ring

theorem mcScale_add (k j : ℕ) : mcScale (k + j) = mcScale k * (1 / 2) ^ j := by
  unfold mcScale; rw [pow_add]; ring

theorem exists_scale_bound (d m : ℕ) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) :
    ∃ N : ℕ, ∀ k, mcScaleOn d m ε k → k < N := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 4 * Real.sqrt ε) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun k hk => ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
  have h2 : Real.sqrt ε ≤ mcScale k := hk.1
  unfold mcScale at h2
  nlinarith

/-- the finite set of dyadic scales in use (empty for `ε ≤ 0`) -/
def scaleSet (d m : ℕ) (ε : ℝ≥0) : Finset ℕ :=
  if h : 0 < (ε : ℝ) then
    ((Set.finite_Iio (exists_scale_bound d m ε h).choose).subset
      (fun k hk => (exists_scale_bound d m ε h).choose_spec k hk) :
        ({k | mcScaleOn d m ε k} : Set ℕ).Finite).toFinset
  else ∅

theorem mem_scaleSet {d m : ℕ} {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) {k : ℕ} :
    k ∈ scaleSet d m ε ↔ mcScaleOn d m ε k := by
  unfold scaleSet
  simp only [hε, ↓reduceDIte]
  simp

open Classical in
theorem tsum_scale {d m : ℕ} {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) (g : ℕ → ℝ) :
    ∑' k, (if mcScaleOn d m ε k then g k else 0) = ∑ k ∈ scaleSet d m ε, g k := by
  classical
  rw [tsum_eq_sum (s := scaleSet d m ε)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [(mem_scaleSet hε).1 hk, ite_true]
  · intro k hk
    have hn : ¬ mcScaleOn d m ε k := fun h => hk ((mem_scaleSet hε).2 h)
    simp only [hn, ite_false]

/-- the weight `w_ℓ = (m^{1/d} ℓ)^α` of the scale `ℓ_k` -/
def wk (d m : ℕ) (α : ℝ) (k : ℕ) : ℝ := ((m : ℝ) ^ (1 / (d : ℝ)) * mcScale k) ^ α

theorem wk_nonneg (d m : ℕ) (α : ℝ) (k : ℕ) : 0 ≤ wk d m α k := by
  unfold wk
  exact Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (mcScale_pos k).le) _

theorem mx_le_one {d m : ℕ} {ε : ℝ≥0} {k : ℕ} (hk : mcScaleOn d m ε k) :
    (m : ℝ) ^ (1 / (d : ℝ)) * mcScale k ≤ 1 := by
  by_cases hm : m = 0
  · subst hm
    by_cases hd : d = 0
    · subst hd
      simp only [Nat.cast_zero, div_zero, Real.rpow_zero, one_mul]
      linarith [mcScale_le_quarter k]
    · have : ((d : ℝ))⁻¹ ≠ 0 := by
        have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
        positivity
      simp [Real.zero_rpow this]
  · have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hx : 0 < (m : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hmpos _
    have h2 := hk.2
    have h3 : mcScale k ≤ (m : ℝ) ^ (-(1 / (d : ℝ))) := (le_min_iff.1 h2).2
    rw [Real.rpow_neg hmpos.le] at h3
    calc (m : ℝ) ^ (1 / (d : ℝ)) * mcScale k ≤ (m : ℝ) ^ (1 / (d : ℝ)) * ((m : ℝ) ^ (1 / (d : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_left h3 hx.le
      _ = 1 := mul_inv_cancel₀ hx.ne'

theorem sum_wk_le {α : ℝ} (hα : 0 < α) (d m : ℕ) (T : Finset ℕ)
    (hT : ∀ k ∈ T, (m : ℝ) ^ (1 / (d : ℝ)) * mcScale k ≤ 1) :
    ∑ k ∈ T, wk d m α k ≤ (1 - (1 / 2 : ℝ) ^ α)⁻¹ := by
  have hr0 : 0 < (1 / 2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : (1 / 2 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  rcases T.eq_empty_or_nonempty with h | hne
  · subst h
    simp only [Finset.sum_empty]
    exact inv_nonneg.2 (by linarith)
  set k0 := T.min' hne with hk0
  set x : ℝ := (m : ℝ) ^ (1 / (d : ℝ)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hk0T : k0 ∈ T := Finset.min'_mem T hne
  have hu0 : x * mcScale k0 ≤ 1 := hT k0 hk0T
  have hterm : ∀ k ∈ T, wk d m α k ≤ ((1 / 2 : ℝ) ^ α) ^ (k - k0) := by
    intro k hk
    have hk1 : k0 ≤ k := Finset.min'_le T k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
    rw [Nat.add_sub_cancel_left]
    unfold wk
    rw [mcScale_add, ← mul_assoc, Real.mul_rpow (mul_nonneg hx0 (mcScale_pos k0).le)
      (by positivity)]
    have h1 : (x * mcScale k0) ^ α ≤ 1 := Real.rpow_le_one (mul_nonneg hx0 (mcScale_pos k0).le) hu0 hα.le
    have h2 : ((1 / 2 : ℝ) ^ j) ^ α = ((1 / 2 : ℝ) ^ α) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
    rw [h2]
    exact mul_le_of_le_one_left (by positivity) h1
  calc ∑ k ∈ T, wk d m α k ≤ ∑ k ∈ T, ((1 / 2 : ℝ) ^ α) ^ (k - k0) := Finset.sum_le_sum hterm
    _ = ∑ j ∈ T.image (· - k0), ((1 / 2 : ℝ) ^ α) ^ j := by
        rw [Finset.sum_image]
        intro a ha b hb hab
        have h1 : k0 ≤ a := Finset.min'_le T a ha
        have h2 : k0 ≤ b := Finset.min'_le T b hb
        simp only at hab
        omega
    _ ≤ ∑' j, ((1 / 2 : ℝ) ^ α) ^ j :=
        (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ (fun j _ => by positivity)
    _ = (1 - (1 / 2 : ℝ) ^ α)⁻¹ := tsum_geometric_of_lt_one hr0.le hr1

end

end UniformLSI.Lib.MobCurv
