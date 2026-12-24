module

public import Mathlib
public import UniformLSI.Lib.MobCurv.PackNear
public import UniformLSI.Lib.MobCurv.PackClaim

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

theorem sum_ordered_le {m : ℕ} (f : Fin m → Fin m → ℝ) (hsym : ∀ i j, f i j = f j i)
    (hnn : ∀ i j, 0 ≤ f i j) (j : Fin m → Fin m) (hj : ∀ i, j i ≠ i) :
    ∑ i, f i (j i) ≤ 2 * ∑ p ∈ pairs m, f p.1 p.2 := by
  classical
  set F : Fin m × Fin m → ℝ := fun x => f x.1 x.2 with hF
  set O : Finset (Fin m × Fin m) := Finset.univ.filter (fun x => x.1 ≠ x.2) with hO
  have h1 : ∑ i, f i (j i) = ∑ x ∈ Finset.univ.image (fun i => (i, j i)), F x := by
    rw [Finset.sum_image (fun a _ b _ h => by simpa using congrArg Prod.fst h)]
  have h2 : ∑ x ∈ Finset.univ.image (fun i => (i, j i)), F x ≤ ∑ x ∈ O, F x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hnn _ _
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    simp [hO, (hj i).symm]
  have h3 : ∑ x ∈ O, F x = ∑ x ∈ O.filter (fun x => x.1 < x.2), F x +
      ∑ x ∈ O.filter (fun x => ¬ x.1 < x.2), F x := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h4 : O.filter (fun x => x.1 < x.2) = pairs m := by
    ext x; simp [hO, pairs]; intro h; exact h.ne
  have h5 : ∑ x ∈ O.filter (fun x => ¬ x.1 < x.2), F x = ∑ x ∈ pairs m, F x := by
    refine Finset.sum_nbij' (fun x => (x.2, x.1)) (fun x => (x.2, x.1)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [hO, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_of_le_of_ne (not_lt.1 hx.2) (Ne.symm hx.1)
    · intro x hx
      simp only [hO, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.ne', not_lt.2 hx.le⟩
    · intro x _; rfl
    · intro x _; rfl
    · intro x _; exact hsym _ _
  rw [h4] at h3
  rw [h1]
  have : ∑ x ∈ pairs m, F x = ∑ p ∈ pairs m, f p.1 p.2 := rfl
  linarith


/-- far neighbour case: `m^θ t^{-τ} ≤ 16^τ m` for `t > b_m/4` -/
theorem case_I {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 2 ≤ m)
    {t : ℝ} (ht : min (1 / 4) ((m : ℝ) ^ (-(1 / (d : ℝ)))) / 4 < t) :
    (m : ℝ) ^ (α / (d : ℝ)) * t ^ (-((d : ℝ) - α)) ≤ 16 ^ ((d : ℝ) - α) * m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hτ : 0 < (d : ℝ) - α := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hθ : (m : ℝ) ^ (α / (d : ℝ)) ≤ m := by
    calc (m : ℝ) ^ (α / (d : ℝ)) ≤ (m : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm1 (by
            rw [div_le_one hd0]; have : (3 : ℝ) ≤ d := by exact_mod_cast hd
            linarith)
      _ = m := Real.rpow_one _
  rcases le_total (1 / 4) ((m : ℝ) ^ (-(1 / (d : ℝ)))) with h | h
  · rw [min_eq_left h] at ht
    have ht0 : (0 : ℝ) < 1 / 4 / 4 := by norm_num
    have : t ^ (-((d : ℝ) - α)) ≤ (1 / 4 / 4 : ℝ) ^ (-((d : ℝ) - α)) :=
      Real.rpow_le_rpow_of_nonpos ht0 ht.le (by linarith)
    have e : (1 / 4 / 4 : ℝ) ^ (-((d : ℝ) - α)) = 16 ^ ((d : ℝ) - α) := by
      rw [show (1 / 4 / 4 : ℝ) = 16⁻¹ by norm_num, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    rw [e] at this
    have hp : 0 ≤ t ^ (-((d : ℝ) - α)) := Real.rpow_nonneg (by linarith) _
    calc (m : ℝ) ^ (α / (d : ℝ)) * t ^ (-((d : ℝ) - α)) ≤ m * 16 ^ ((d : ℝ) - α) :=
          mul_le_mul hθ this hp hm0.le
      _ = _ := by ring
  · rw [min_eq_right h] at ht
    set u : ℝ := (m : ℝ) ^ (-(1 / (d : ℝ))) with hu
    have hu0 : 0 < u := Real.rpow_pos_of_pos hm0 _
    have ht0 : 0 < u / 4 := by positivity
    have h1 : t ^ (-((d : ℝ) - α)) ≤ (u / 4) ^ (-((d : ℝ) - α)) :=
      Real.rpow_le_rpow_of_nonpos ht0 ht.le (by linarith)
    have h2 : (u / 4) ^ (-((d : ℝ) - α)) = 4 ^ ((d : ℝ) - α) * (m : ℝ) ^ (((d : ℝ) - α) / d) := by
      rw [div_eq_mul_inv, Real.mul_rpow hu0.le (by norm_num), Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv, hu, ← Real.rpow_mul hm0.le]
      rw [show (-(1 / (d : ℝ))) * (-((d : ℝ) - α)) = ((d : ℝ) - α) / d by field_simp]
      ring
    have h3 : (m : ℝ) ^ (α / (d : ℝ)) * (m : ℝ) ^ (((d : ℝ) - α) / d) = m := by
      rw [← Real.rpow_add hm0, show α / (d : ℝ) + ((d : ℝ) - α) / d = 1 by field_simp; ring, Real.rpow_one]
    have h4 : (4 : ℝ) ^ ((d : ℝ) - α) ≤ 16 ^ ((d : ℝ) - α) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) hτ.le
    have hp : 0 ≤ (m : ℝ) ^ (α / (d : ℝ)) := Real.rpow_nonneg hm0.le _
    calc (m : ℝ) ^ (α / (d : ℝ)) * t ^ (-((d : ℝ) - α))
        ≤ (m : ℝ) ^ (α / (d : ℝ)) * (4 ^ ((d : ℝ) - α) * (m : ℝ) ^ (((d : ℝ) - α) / d)) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hp
      _ = 4 ^ ((d : ℝ) - α) * ((m : ℝ) ^ (α / (d : ℝ)) * (m : ℝ) ^ (((d : ℝ) - α) / d)) := by ring
      _ = 4 ^ ((d : ℝ) - α) * m := by rw [h3]
      _ ≤ 16 ^ ((d : ℝ) - α) * m := mul_le_mul_of_nonneg_right h4 hm0.le

/-- close neighbour case: `m^θ h^{-τ} ≤ h^{-d} + m` -/
theorem case_J {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 2 ≤ m) {h : ℝ} (hh : 0 < h) :
    (m : ℝ) ^ (α / (d : ℝ)) * h ^ (-((d : ℝ) - α)) ≤ h ^ (-(d : ℝ)) + m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set u : ℝ := (m : ℝ) ^ (1 / (d : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hm0 _
  have e1 : (m : ℝ) ^ (α / (d : ℝ)) = u ^ α := by
    rw [hu, ← Real.rpow_mul hm0.le]; congr 1; ring
  have e2 : (m : ℝ) = u ^ (d : ℝ) := by
    rw [hu, ← Real.rpow_mul hm0.le, one_div_mul_cancel hd0.ne', Real.rpow_one]
  have e3 : h ^ (-((d : ℝ) - α)) = h ^ α * h ^ (-(d : ℝ)) := by
    rw [← Real.rpow_add hh]; congr 1; ring
  rw [e1, e3]
  by_cases hc : u * h ≤ 1
  · have : u ^ α * h ^ α ≤ 1 := by
      rw [← Real.mul_rpow hu0.le hh.le]
      exact Real.rpow_le_one (by positivity) hc hα0.le
    have hp : 0 ≤ h ^ (-(d : ℝ)) := Real.rpow_nonneg hh.le _
    have : u ^ α * (h ^ α * h ^ (-(d : ℝ))) ≤ h ^ (-(d : ℝ)) := by
      calc _ = (u ^ α * h ^ α) * h ^ (-(d : ℝ)) := by ring
        _ ≤ 1 * h ^ (-(d : ℝ)) := mul_le_mul_of_nonneg_right this hp
        _ = _ := one_mul _
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · have hc' : 1 < u * h := not_le.1 hc
    have hinv : h⁻¹ ≤ u := by
      rw [inv_eq_one_div, div_le_iff₀ hh]; linarith
    have hτ : 0 ≤ (d : ℝ) - α → True := fun _ => trivial
    have e4 : h ^ α * h ^ (-(d : ℝ)) = (h⁻¹) ^ ((d : ℝ) - α) := by
      rw [Real.inv_rpow hh.le, ← Real.rpow_neg hh.le, ← Real.rpow_add hh]; congr 1; ring
    have hdα : 0 ≤ (d : ℝ) - α := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have h5 : (h⁻¹) ^ ((d : ℝ) - α) ≤ u ^ ((d : ℝ) - α) := Real.rpow_le_rpow (by positivity) hinv hdα
    have h6 : u ^ α * u ^ ((d : ℝ) - α) = m := by
      rw [← Real.rpow_add hu0, show α + ((d : ℝ) - α) = d by ring, ← e2]
    rw [e4]
    have : u ^ α * (h⁻¹) ^ ((d : ℝ) - α) ≤ m := by
      calc _ ≤ u ^ α * u ^ ((d : ℝ) - α) := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hu0.le _)
        _ = m := h6
    have : 0 ≤ h ^ (-(d : ℝ)) := Real.rpow_nonneg hh.le _
    linarith


theorem R_bound (d : ℕ) (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ (m : ℕ), 2 ≤ m → ∀ (ε : ℝ≥0), 0 < (ε : ℝ) → ∀ X : Config d m,
      (m : ℝ) ^ (α / (d : ℝ)) *
        ∑ i ∈ Finset.univ.filter (fun i => ¬ (Real.sqrt ε ≤ mcNear X i ∧
            mcNear X i ≤ min (1 / 4) ((m : ℝ) ^ (-(1 / (d : ℝ)))) / 4)),
          (max (mcNear X i) (Real.sqrt ε)) ^ (-((d : ℝ) - α)) ≤
        CR * ((m : ℝ) ^ 2 + ∑ p ∈ pairs m, hk d (ε : ℝ) (X p.1 - X p.2)) := by
  classical
  set c0 : ℝ := (4 * Real.pi) ^ (-((d : ℝ) / 2)) * Real.exp (-1) with hc0
  have hc0p : 0 < c0 := by positivity
  set K : ℝ := 16 ^ ((d : ℝ) - α) + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max K (2 * c0⁻¹), le_trans hK0 (le_max_left _ _), ?_⟩
  intro m hm ε hε X
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hh : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  choose j hj1 hj2 using fun i => exists_near X hm i
  set hkv : Fin m → ℝ := fun i => hk d (ε : ℝ) (X i - X (j i)) with hhkv
  have hkpos : ∀ i, 0 < hkv i := fun i => hk_pos hε _
  have hterm : ∀ i ∈ Finset.univ.filter (fun i => ¬ (Real.sqrt ε ≤ mcNear X i ∧
            mcNear X i ≤ min (1 / 4) ((m : ℝ) ^ (-(1 / (d : ℝ)))) / 4)),
      (m : ℝ) ^ (α / (d : ℝ)) * (max (mcNear X i) (Real.sqrt ε)) ^ (-((d : ℝ) - α)) ≤
        K * m + c0⁻¹ * hkv i := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hi
    have hmk : 0 ≤ (m : ℝ) := hm0.le
    rcases hi with hi | hi
    · -- `δ_i < h`
      rw [max_eq_right hi.le]
      have h1 := case_J hd hα0 hα1 hm hh
      -- `h^{-d} ≤ c0⁻¹ hk`
      set ρ0 := torusRep d (X i - X (j i)) with hρ0
      obtain ⟨hl, hn⟩ := torusRep_spec d (X i - X (j i))
      have hclose := hk_close d hε (ρ := ρ0) (by
        rw [hn, ← hj2 i]; linarith)
      rw [hl] at hclose
      have h2 : Real.sqrt ε ^ (-(d : ℝ)) ≤ c0⁻¹ * hkv i := by
        rw [le_inv_mul_iff₀ hc0p]; rw [hhkv]; simpa [hc0, mul_comm] using hclose
      have h16 : 0 ≤ (16 : ℝ) ^ ((d : ℝ) - α) := by positivity
      have hKm : (1 : ℝ) * m ≤ K * m := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hmk
      linarith
    · -- `δ_i > b_m/4`
      have h1 := case_I hd hα0 hα1 hm (t := max (mcNear X i) (Real.sqrt ε))
        (lt_of_lt_of_le hi (le_max_left _ _))
      have : 0 ≤ c0⁻¹ * hkv i := mul_nonneg (inv_nonneg.2 hc0p.le) (hkpos i).le
      have hKm : 16 ^ ((d : ℝ) - α) * (m : ℝ) ≤ K * m := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hmk
      linarith
  have hsum1 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum1
  have hsum2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ (Real.sqrt ε ≤ mcNear X i ∧
            mcNear X i ≤ min (1 / 4) ((m : ℝ) ^ (-(1 / (d : ℝ)))) / 4)), (K * m + c0⁻¹ * hkv i) ≤
      ∑ i, (K * m + c0⁻¹ * hkv i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      add_nonneg (mul_nonneg hK0 hm0.le) (mul_nonneg (inv_nonneg.2 hc0p.le) (hkpos i).le)
  have hfull : ∑ i, (K * (m : ℝ) + c0⁻¹ * hkv i) = (m : ℝ) * (K * m) + c0⁻¹ * ∑ i, hkv i := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum (s := Finset.univ) (a := c0⁻¹) (f := hkv)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hord := sum_ordered_le (fun i k => hk d (ε : ℝ) (X i - X k))
    (fun i k => by
      show hk d (ε : ℝ) (X i - X k) = hk d (ε : ℝ) (X k - X i)
      rw [← neg_sub, hk_neg])
    (fun i k => (hk_pos hε _).le) j hj1
  have hmm : (m : ℝ) * (K * m) = K * (m : ℝ) ^ 2 := by ring
  have hP : 0 ≤ ∑ p ∈ pairs m, hk d (ε : ℝ) (X p.1 - X p.2) :=
    Finset.sum_nonneg fun p _ => (hk_pos hε _).le
  have hcc : 0 ≤ c0⁻¹ := inv_nonneg.2 hc0p.le
  have h5 : c0⁻¹ * ∑ i, hkv i ≤ c0⁻¹ * (2 * ∑ p ∈ pairs m, hk d (ε : ℝ) (X p.1 - X p.2)) :=
    mul_le_mul_of_nonneg_left hord hcc
  have hmax1 : K ≤ max K (2 * c0⁻¹) := le_max_left _ _
  have hmax2 : 2 * c0⁻¹ ≤ max K (2 * c0⁻¹) := le_max_right _ _
  have hsq : 0 ≤ (m : ℝ) ^ 2 := by positivity
  calc _ ≤ _ := hsum1.trans (hsum2.trans hfull.le)
    _ ≤ K * (m : ℝ) ^ 2 + c0⁻¹ * (2 * ∑ p ∈ pairs m, hk d (ε : ℝ) (X p.1 - X p.2)) := by
        rw [← hmm]; linarith
    _ ≤ max K (2 * c0⁻¹) * (m : ℝ) ^ 2 + max K (2 * c0⁻¹) * ∑ p ∈ pairs m, hk d (ε : ℝ) (X p.1 - X p.2) := by
        have e1 : K * (m : ℝ) ^ 2 ≤ max K (2 * c0⁻¹) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hmax1 hsq
        have e2 : c0⁻¹ * (2 * ∑ p ∈ pairs m, hk d (ε : ℝ) (X p.1 - X p.2)) ≤
            max K (2 * c0⁻¹) * ∑ p ∈ pairs m, hk d (ε : ℝ) (X p.1 - X p.2) := by
          calc _ = (2 * c0⁻¹) * ∑ p ∈ pairs m, hk d (ε : ℝ) (X p.1 - X p.2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hmax2 hP
        linarith
    _ = _ := by ring

end
end UniformLSI.Lib.MobCurv
