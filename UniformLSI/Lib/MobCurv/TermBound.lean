module

public import Mathlib
public import UniformLSI.Lib.MobCurv.TermJJ

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

theorem hk_pair_bound (d : ℕ) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) {m : ℕ} (X : Config d m) (i j : Fin m)
    (hD : torusDist (X i - X j) ≤ 2 * Real.sqrt ε) :
    (4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-1) * (Real.sqrt ε) ^ (-(d : ℝ)) ≤
      hk d (ε : ℝ) (X i - X j) := by
  obtain ⟨hl, hn⟩ := torusRep_spec d (X i - X j)
  have := hk_close d hε (ρ := torusRep d (X i - X j)) (by rw [hn]; exact hD)
  rwa [hl] at this

theorem tt_le_hk (d : ℕ) (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℝ≥0}
    (hε : 0 < (ε : ℝ)) (hε1 : Real.sqrt ε ≤ 1)
    {m : ℕ} (X : Config d m) (i j : Fin m) (hD : torusDist (X i - X j) ≤ 2 * Real.sqrt ε) :
    tt d α (Real.sqrt ε) X i j ≤
      ((4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-1))⁻¹ * hk d (ε : ℝ) (X i - X j) := by
  have hh : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hc0 : 0 < (4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-1) := by positivity
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set h := Real.sqrt ε with hhdef
  have h1 : tt d α h X i j ≤ h ^ (-((d : ℝ) - α)) := by
    unfold tt
    exact Real.rpow_le_rpow_of_nonpos hh (le_max_right _ _) (by linarith)
  have h2 : h ^ (-((d : ℝ) - α)) ≤ h ^ (-(d : ℝ)) := by
    have e : h ^ (-((d : ℝ) - α)) = h ^ α * h ^ (-(d : ℝ)) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    rw [e]
    have : h ^ α ≤ 1 := Real.rpow_le_one hh.le hε1 hα0.le
    have hp : 0 ≤ h ^ (-(d : ℝ)) := Real.rpow_nonneg hh.le _
    nlinarith
  have h3 := hk_pair_bound d hε X i j hD
  rw [inv_mul_eq_div, le_div_iff₀ hc0]
  calc tt d α h X i j * ((4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-1))
      ≤ h ^ (-(d : ℝ)) * ((4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-1)) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hc0.le
    _ = (4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-1) * h ^ (-(d : ℝ)) := by ring
    _ ≤ _ := h3


theorem T_bound (d : ℕ) (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ CT : ℝ, 0 ≤ CT ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (ε : ℝ≥0), 0 < (ε : ℝ) → (ε : ℝ) ≤ 1 / 16 →
      ∀ X : Config d m,
      ∑ i, ∑ j ∈ Finset.univ.erase i, tt d α (Real.sqrt ε) X i j ≤
        CT * ((m : ℝ) ^ (α / (d : ℝ)) * ∑ i, (max (mcNear X i) (Real.sqrt ε)) ^ (-((d : ℝ) - α)) +
          (m : ℝ) ^ 2 + ∑ p ∈ pairs m, hk d (ε : ℝ) (X p.1 - X p.2)) := by
  classical
  obtain ⟨CN, hCN, hNJ⟩ := T_nonJJ d hd hα0 hα1
  obtain ⟨CJ, hCJ, hJF⟩ := JJ_far d hd hα0 hα1
  set c0 : ℝ := (4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-1) with hc0
  have hc0p : 0 < c0 := by positivity
  refine ⟨max CN (2 * c0⁻¹ + 4 * CJ * c0⁻¹), le_trans hCN (le_max_left _ _), ?_⟩
  intro m hm ε hε hε16 X
  have hh : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hh1 : Real.sqrt ε ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  set h : ℝ := Real.sqrt ε with hhdef
  set δ : Fin m → ℝ := mcNear X with hδ
  set J : Finset (Fin m) := Finset.univ.filter (fun i => δ i < h) with hJ
  choose j hj1 hj2 using fun i => exists_near X hm i
  set PH : ℝ := ∑ p ∈ pairs m, hk d (ε : ℝ) (X p.1 - X p.2) with hPH
  have hPH0 : 0 ≤ PH := Finset.sum_nonneg fun p _ => (hk_pos hε _).le
  have hkp : ∀ i k, 0 ≤ hk d (ε : ℝ) (X i - X k) := fun i k => (hk_pos hε _).le
  have hksym : ∀ i k, hk d (ε : ℝ) (X i - X k) = hk d (ε : ℝ) (X k - X i) := fun i k => by
    rw [← neg_sub, hk_neg]
  have hord := sum_ordered_all (fun i k => hk d (ε : ℝ) (X i - X k)) hksym
  -- the three pieces
  have hA := hNJ m X h hh
  -- near pieces
  have hB : ∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun k => torusDist (X i - X k) < 2 * h),
      tt d α h X i j ≤ c0⁻¹ * (2 * PH) := by
    calc _ ≤ ∑ i, ∑ k ∈ Finset.univ.erase i, c0⁻¹ * hk d (ε : ℝ) (X i - X k) := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc _ ≤ ∑ k ∈ (Finset.univ.erase i).filter (fun k => torusDist (X i - X k) < 2 * h),
                c0⁻¹ * hk d (ε : ℝ) (X i - X k) := by
                refine Finset.sum_le_sum fun k hk => ?_
                simp only [Finset.mem_filter] at hk
                exact tt_le_hk d hd hα0 hα1 hε hh1 X i k hk.2.le
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun k _ _ => mul_nonneg (inv_nonneg.2 hc0p.le) (hkp i k)
      _ = c0⁻¹ * ∑ i, ∑ k ∈ Finset.univ.erase i, hk d (ε : ℝ) (X i - X k) := by
          simp only [Finset.mul_sum]
      _ = _ := by rw [hord]
  -- far piece
  have hC0 := hJF m X h hh hh1
  have hW : ∀ i ∈ J, h ^ (-(d : ℝ)) *
      ((Finset.univ.filter (fun i' => torusDist (X i - X i') < 2 * h)).card : ℝ) ≤
      c0⁻¹ * hk d (ε : ℝ) (X i - X (j i)) +
        c0⁻¹ * ∑ k ∈ Finset.univ.erase i, hk d (ε : ℝ) (X i - X k) := by
    intro i hi
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hmem : i ∈ Finset.univ.filter (fun i' => torusDist (X i - X i') < 2 * h) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_self]
      have : torusDist (0 : Torus d) = 0 := by simp [torusDist]
      rw [this]; linarith
    have hcard : ((Finset.univ.filter (fun i' => torusDist (X i - X i') < 2 * h)).card : ℝ) =
        (((Finset.univ.erase i).filter (fun i' => torusDist (X i - X i') < 2 * h)).card : ℝ) + 1 := by
      rw [Finset.filter_erase]
      have := Finset.card_erase_add_one hmem
      rw [← this]; push_cast; ring
    rw [hcard]
    have e1 : h ^ (-(d : ℝ)) ≤ c0⁻¹ * hk d (ε : ℝ) (X i - X (j i)) := by
      have := hk_pair_bound d hε X i (j i) (by rw [← hj2 i]; linarith)
      rw [← hc0] at this
      rw [inv_mul_eq_div, le_div_iff₀ hc0p, mul_comm]; exact this
    have e2 : h ^ (-(d : ℝ)) * (((Finset.univ.erase i).filter
        (fun i' => torusDist (X i - X i') < 2 * h)).card : ℝ) ≤
        c0⁻¹ * ∑ k ∈ Finset.univ.erase i, hk d (ε : ℝ) (X i - X k) := by
      calc h ^ (-(d : ℝ)) * (((Finset.univ.erase i).filter
            (fun i' => torusDist (X i - X i') < 2 * h)).card : ℝ)
          = ∑ k ∈ (Finset.univ.erase i).filter (fun i' => torusDist (X i - X i') < 2 * h),
              h ^ (-(d : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ k ∈ (Finset.univ.erase i).filter (fun i' => torusDist (X i - X i') < 2 * h),
              c0⁻¹ * hk d (ε : ℝ) (X i - X k) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [Finset.mem_filter] at hk
            have := hk_pair_bound d hε X i k hk.2.le
            rw [← hc0] at this
            rw [inv_mul_eq_div, le_div_iff₀ hc0p, mul_comm]; exact this
        _ ≤ ∑ k ∈ Finset.univ.erase i, c0⁻¹ * hk d (ε : ℝ) (X i - X k) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun k _ _ => mul_nonneg (inv_nonneg.2 hc0p.le) (hkp i k)
        _ = _ := by rw [Finset.mul_sum]
    linarith
  have hC : CJ * h ^ (-(d : ℝ)) * ∑ i ∈ J,
      ((Finset.univ.filter (fun i' => torusDist (X i - X i') < 2 * h)).card : ℝ) ≤
      CJ * (c0⁻¹ * (4 * PH)) := by
    have h1 : h ^ (-(d : ℝ)) * ∑ i ∈ J,
        ((Finset.univ.filter (fun i' => torusDist (X i - X i') < 2 * h)).card : ℝ) ≤
        c0⁻¹ * (4 * PH) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ i ∈ J, (c0⁻¹ * hk d (ε : ℝ) (X i - X (j i)) +
            c0⁻¹ * ∑ k ∈ Finset.univ.erase i, hk d (ε : ℝ) (X i - X k)) :=
            Finset.sum_le_sum fun i hi => hW i hi
        _ ≤ ∑ i, (c0⁻¹ * hk d (ε : ℝ) (X i - X (j i)) +
            c0⁻¹ * ∑ k ∈ Finset.univ.erase i, hk d (ε : ℝ) (X i - X k)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
              add_nonneg (mul_nonneg (inv_nonneg.2 hc0p.le) (hkp i _))
                (mul_nonneg (inv_nonneg.2 hc0p.le) (Finset.sum_nonneg fun k _ => hkp i k))
        _ = c0⁻¹ * ∑ i, hk d (ε : ℝ) (X i - X (j i)) +
            c0⁻¹ * ∑ i, ∑ k ∈ Finset.univ.erase i, hk d (ε : ℝ) (X i - X k) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ c0⁻¹ * (2 * PH) + c0⁻¹ * (2 * PH) := by
            have h2 := sum_ordered_le (fun i k => hk d (ε : ℝ) (X i - X k)) hksym hkp j hj1
            have h3 := hord
            have := inv_nonneg.2 hc0p.le
            have h4 : c0⁻¹ * ∑ i, hk d (ε : ℝ) (X i - X (j i)) ≤ c0⁻¹ * (2 * PH) :=
              mul_le_mul_of_nonneg_left h2 this
            rw [h3]; linarith
        _ = _ := by ring
    calc CJ * h ^ (-(d : ℝ)) * ∑ i ∈ J,
          ((Finset.univ.filter (fun i' => torusDist (X i - X i') < 2 * h)).card : ℝ)
        = CJ * (h ^ (-(d : ℝ)) * ∑ i ∈ J,
          ((Finset.univ.filter (fun i' => torusDist (X i - X i') < 2 * h)).card : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hCJ
  -- assemble
  have hnn : ∀ i k, 0 ≤ tt d α h X i k := fun i k => tt_nonneg hh α X i k
  have hsplit : ∀ i, ∑ j ∈ Finset.univ.erase i, tt d α h X i j =
      ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ (δ i < h ∧ δ j < h)), tt d α h X i j +
      ∑ j ∈ (Finset.univ.erase i).filter (fun j => (δ i < h ∧ δ j < h)), tt d α h X i j := by
    intro i
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hJJ : ∀ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => (δ i < h ∧ δ j < h)), tt d α h X i j ≤
      ∑ j ∈ (Finset.univ.erase i).filter (fun k => torusDist (X i - X k) < 2 * h), tt d α h X i j +
      (if i ∈ J then ∑ j ∈ J.filter (fun j => 2 * h ≤ torusDist (X i - X j)), tt d α h X i j else 0) := by
    intro i
    by_cases hi : i ∈ J
    · simp only [hi, ite_true]
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => torusDist (X i - X j) < 2 * h)]
      refine add_le_add ?_ ?_
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hnn i k
        intro k hk
        simp only [Finset.mem_filter] at hk ⊢
        exact ⟨hk.1.1, hk.2⟩
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hnn i k
        intro k hk
        simp only [Finset.mem_filter, hJ, Finset.mem_univ, true_and, not_lt] at hk ⊢
        exact ⟨hk.1.2.2, hk.2⟩
    · simp only [hi, ite_false]
      have : (Finset.univ.erase i).filter (fun j => (δ i < h ∧ δ j < h)) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro j _ hj
        exact hi (by simp [hJ, hj.1])
      rw [this, Finset.sum_empty, add_zero]
      exact Finset.sum_nonneg fun k _ => hnn i k
  have hC' : ∑ i, (if i ∈ J then ∑ j ∈ J.filter (fun j => 2 * h ≤ torusDist (X i - X j)),
      tt d α h X i j else 0) ≤ CJ * (c0⁻¹ * (4 * PH)) := by
    rw [← Finset.sum_filter]
    have : Finset.univ.filter (fun i => i ∈ J) = J := by ext; simp
    rw [this]
    exact hC0.trans hC
  have hfin : ∑ i, ∑ j ∈ Finset.univ.erase i, tt d α h X i j ≤
      CN * (m ^ (α / (d : ℝ)) * ∑ i, (max (mcNear X i) h) ^ (-((d : ℝ) - α))) +
      c0⁻¹ * (2 * PH) + CJ * (c0⁻¹ * (4 * PH)) := by
    calc _ = ∑ i, (∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ (δ i < h ∧ δ j < h)), tt d α h X i j +
          ∑ j ∈ (Finset.univ.erase i).filter (fun j => (δ i < h ∧ δ j < h)), tt d α h X i j) :=
          Finset.sum_congr rfl fun i _ => hsplit i
      _ ≤ ∑ i, (∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ (δ i < h ∧ δ j < h)), tt d α h X i j +
          (∑ j ∈ (Finset.univ.erase i).filter (fun k => torusDist (X i - X k) < 2 * h), tt d α h X i j +
          (if i ∈ J then ∑ j ∈ J.filter (fun j => 2 * h ≤ torusDist (X i - X j)), tt d α h X i j else 0))) :=
          Finset.sum_le_sum fun i _ => add_le_add le_rfl (hJJ i)
      _ = ∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => ¬ (δ i < h ∧ δ j < h)), tt d α h X i j +
          ∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun k => torusDist (X i - X k) < 2 * h), tt d α h X i j +
          ∑ i, (if i ∈ J then ∑ j ∈ J.filter (fun j => 2 * h ≤ torusDist (X i - X j)), tt d α h X i j else 0) := by
          simp only [Finset.sum_add_distrib]; ring
      _ ≤ _ := by linarith [hA, hB, hC']
  have hA0 : 0 ≤ (m : ℝ) ^ (α / (d : ℝ)) * ∑ i, (max (mcNear X i) h) ^ (-((d : ℝ) - α)) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (le_trans hh.le (le_max_right _ _)) _)
  have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
  have hci : 0 ≤ c0⁻¹ := inv_nonneg.2 hc0p.le
  have hmax1 : CN ≤ max CN (2 * c0⁻¹ + 4 * CJ * c0⁻¹) := le_max_left _ _
  have hmax2 : 2 * c0⁻¹ + 4 * CJ * c0⁻¹ ≤ max CN (2 * c0⁻¹ + 4 * CJ * c0⁻¹) := le_max_right _ _
  have e1 : c0⁻¹ * (2 * PH) + CJ * (c0⁻¹ * (4 * PH)) = (2 * c0⁻¹ + 4 * CJ * c0⁻¹) * PH := by ring
  have h5 : (2 * c0⁻¹ + 4 * CJ * c0⁻¹) * PH ≤ max CN (2 * c0⁻¹ + 4 * CJ * c0⁻¹) * PH :=
    mul_le_mul_of_nonneg_right hmax2 hPH0
  have h6 : CN * (↑m ^ (α / (d : ℝ)) * ∑ i, (max (mcNear X i) h) ^ (-((d : ℝ) - α))) ≤
      max CN (2 * c0⁻¹ + 4 * CJ * c0⁻¹) * (↑m ^ (α / (d : ℝ)) * ∑ i, (max (mcNear X i) h) ^ (-((d : ℝ) - α))) :=
    mul_le_mul_of_nonneg_right hmax1 hA0
  have h7 : 0 ≤ max CN (2 * c0⁻¹ + 4 * CJ * c0⁻¹) * (m : ℝ) ^ 2 :=
    mul_nonneg (le_trans hCN hmax1) hm2
  calc _ ≤ _ := hfin
    _ ≤ _ := by nlinarith [e1, h5, h6, h7]

end
end UniformLSI.Lib.MobCurv
