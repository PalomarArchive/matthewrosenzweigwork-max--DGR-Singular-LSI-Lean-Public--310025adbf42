module

public import Mathlib
public import UniformLSI.Lib.Mobile.CoverBlock
public import UniformLSI.Lib.Mobile.WeightBounds
public import UniformLSI.Lib.Mobile.WeightNbr

/-!
# The Schur-test norm bound for the pair-block matrix
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
open Matrix

namespace UniformLSI.Lib.Mobile

open UniformLSI UniformLSI.Lib.PosSplit

noncomputable section

theorem quad_form_bound {d m : ℕ} (E : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ)
    (K : Fin m → Fin m → ℝ) (R : ℝ) (hK0 : ∀ i j, 0 ≤ K i j) (hKs : ∀ i j, K i j = K j i)
    (hR : ∀ i, ∑ j, K i j ≤ R) (hE : ∀ I J, |E I J| ≤ K I.1 J.1)
    (ξ : Fin m × Fin d → ℝ) : |ξ ⬝ᵥ E *ᵥ ξ| ≤ d * R * (ξ ⬝ᵥ ξ) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hrow : ∀ I : Fin m × Fin d, ∑ J : Fin m × Fin d, K I.1 J.1 ≤ d * R := by
    intro I
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hR I.1) hd |>.trans_eq (mul_comm _ _) |>.trans_eq rfl
  have hcol : ∀ J : Fin m × Fin d, ∑ I : Fin m × Fin d, K I.1 J.1 ≤ d * R := by
    intro J
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have : ∑ i, K i J.1 = ∑ i, K J.1 i := Finset.sum_congr rfl fun i _ => hKs i J.1
    rw [this]
    exact mul_le_mul_of_nonneg_left (hR J.1) hd
  have hterm : ∀ I J : Fin m × Fin d, |ξ I * (E I J * ξ J)| ≤
      K I.1 J.1 * (ξ I) ^ 2 / 2 + K I.1 J.1 * (ξ J) ^ 2 / 2 := by
    intro I J
    rw [abs_mul, abs_mul]
    have h1 : |E I J| ≤ K I.1 J.1 := hE I J
    have h2 : |E I J| * |ξ J| ≤ K I.1 J.1 * |ξ J| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have h3 : |ξ I| * (|E I J| * |ξ J|) ≤ |ξ I| * (K I.1 J.1 * |ξ J|) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have h4 : 2 * (|ξ I| * |ξ J|) ≤ (ξ I) ^ 2 + (ξ J) ^ 2 := by
      nlinarith [sq_nonneg (|ξ I| - |ξ J|), sq_abs (ξ I), sq_abs (ξ J)]
    have hk := hK0 I.1 J.1
    calc |ξ I| * (|E I J| * |ξ J|) ≤ |ξ I| * (K I.1 J.1 * |ξ J|) := h3
      _ = K I.1 J.1 * (|ξ I| * |ξ J|) := by ring
      _ ≤ K I.1 J.1 * (((ξ I) ^ 2 + (ξ J) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hk
      _ = _ := by ring
  have hdot : ξ ⬝ᵥ E *ᵥ ξ = ∑ I, ∑ J, ξ I * (E I J * ξ J) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [hdot]
  calc |∑ I : Fin m × Fin d, ∑ J : Fin m × Fin d, ξ I * (E I J * ξ J)| ≤ ∑ I : Fin m × Fin d, |∑ J : Fin m × Fin d, ξ I * (E I J * ξ J)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ I : Fin m × Fin d, ∑ J : Fin m × Fin d, |ξ I * (E I J * ξ J)| :=
        Finset.sum_le_sum fun I _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ I : Fin m × Fin d, ∑ J : Fin m × Fin d, (K I.1 J.1 * (ξ I) ^ 2 / 2 + K I.1 J.1 * (ξ J) ^ 2 / 2) :=
        Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => hterm I J
    _ = ∑ I : Fin m × Fin d, ∑ J : Fin m × Fin d, K I.1 J.1 * (ξ I) ^ 2 / 2 + ∑ I : Fin m × Fin d, ∑ J : Fin m × Fin d, K I.1 J.1 * (ξ J) ^ 2 / 2 := by
        simp only [Finset.sum_add_distrib]
    _ ≤ ∑ I : Fin m × Fin d, (ξ I) ^ 2 / 2 * (d * R) + ∑ J : Fin m × Fin d, (ξ J) ^ 2 / 2 * (d * R) := by
        refine add_le_add (Finset.sum_le_sum fun I _ => ?_) ?_
        · have : ∑ J : Fin m × Fin d, K I.1 J.1 * (ξ I) ^ 2 / 2 = (ξ I) ^ 2 / 2 * ∑ J : Fin m × Fin d, K I.1 J.1 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (hrow I) (by positivity)
        · rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun J _ => ?_
          have : ∑ I : Fin m × Fin d, K I.1 J.1 * (ξ J) ^ 2 / 2 = (ξ J) ^ 2 / 2 * ∑ I : Fin m × Fin d, K I.1 J.1 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ => by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (hcol J) (by positivity)
    _ = d * R * (ξ ⬝ᵥ ξ) := by
        simp only [dotProduct]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun I _ => by ring

theorem Eell_norm_bound (d : ℕ) {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (ℓ L : ℝ), 0 < ℓ → ℓ ≤ 1 / 4 → 1 ≤ L →
      ∀ (y : Cover d m) (ξ : Fin m × Fin d → ℝ),
        |ξ ⬝ᵥ (Eell d m b ℓ L y) *ᵥ ξ| ≤ C * (ξ ⬝ᵥ ξ) := by
  classical
  obtain ⟨A0, hA0, hW⟩ := weight_bounds d hb
  obtain ⟨C1, hC1, hB⟩ := Eblk_bound d A0
  obtain ⟨c, hc, hcnt⟩ := nW_lower_count d hb
  obtain ⟨c', hc', hnbr⟩ := nW_lower_nbr d hb
  set B : ℝ := C1 * (1 / c + 1 / c') / 2 with hBdef
  have hB0 : 0 ≤ B := by positivity
  refine ⟨d * B, by positivity, ?_⟩
  intro m ℓ L hℓ hℓ1 hL y ξ
  set X : Config d m := coverProj y with hX
  have haW : ∀ i j z, 0 < aW b ℓ L X i j z := fun i j z =>
    inv_pos.mpr (lt_of_lt_of_le one_pos (nW_ge_one hb ℓ L X i j z))
  set K : Fin m → Fin m → ℝ := fun i j =>
    if i = j then 0 else if torusDist (X i - X j) ≤ ℓ then
      C1 * ((aW b ℓ L X i j (X i) + aW b ℓ L X i j (X j)) / 2) else 0 with hK
  have hK0 : ∀ i j, 0 ≤ K i j := by
    intro i j
    simp only [hK]
    split_ifs
    · exact le_rfl
    · have := haW i j (X i)
      have := haW i j (X j)
      positivity
    · exact le_rfl
  have hKs : ∀ i j, K i j = K j i := by
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · have h' : ¬ j = i := fun e => h e.symm
      have e1 : torusDist (X j - X i) = torusDist (X i - X j) := by
        rw [show X j - X i = -(X i - X j) by abel, torusDist_neg_m]
      have e2 : aW b ℓ L X j i = aW b ℓ L X i j := (aW_symm b ℓ L X i j).symm
      simp only [hK, h, h', e1, e2, ite_false]
      rw [add_comm (aW b ℓ L X i j (X j))]
  have hR : ∀ i, ∑ j, K i j ≤ B := by
    intro i
    set S : Finset (Fin m) := (Finset.univ.erase i).filter fun k => torusDist (X i - X k) ≤ ℓ
      with hS
    set N : ℕ := S.card with hN
    have hN0 : (0 : ℝ) < 1 + N := by positivity
    have hper : ∀ j, K i j ≤ if j ∈ S then B / (1 + N) else 0 := by
      intro j
      by_cases hj : j ∈ S
      · simp only [hj, ite_true]
        rw [hS, Finset.mem_filter, Finset.mem_erase] at hj
        have hij : i ≠ j := fun e => hj.1.1 e.symm
        have hnear : torusDist (X i - X j) ≤ ℓ := hj.2
        have hKij : K i j = C1 * ((aW b ℓ L X i j (X i) + aW b ℓ L X i j (X j)) / 2) := by
          simp only [hK, hij, hnear, ite_true, ite_false]
        rw [hKij]
        have l1 : c * (1 + N) ≤ nW b ℓ L X i j (X i) := hcnt m X i j ℓ L hℓ hℓ1 hL
        have l2 : c' * (1 + N) ≤ nW b ℓ L X i j (X j) := hnbr m X i j ℓ L hℓ hℓ1 hL hnear
        have u1 : aW b ℓ L X i j (X i) ≤ (c * (1 + N))⁻¹ := inv_anti₀ (by positivity) l1
        have u2 : aW b ℓ L X i j (X j) ≤ (c' * (1 + N))⁻¹ := inv_anti₀ (by positivity) l2
        calc C1 * ((aW b ℓ L X i j (X i) + aW b ℓ L X i j (X j)) / 2)
            ≤ C1 * (((c * (1 + N))⁻¹ + (c' * (1 + N))⁻¹) / 2) :=
              mul_le_mul_of_nonneg_left (by linarith) hC1
          _ = B / (1 + N) := by rw [hBdef]; field_simp
      · simp only [hj, ite_false]
        by_cases hij : i = j
        · simp only [hK, hij, ite_true]; exact le_rfl
        · have hnear : ¬ torusDist (X i - X j) ≤ ℓ := fun hn =>
            hj (by rw [hS, Finset.mem_filter, Finset.mem_erase]; exact ⟨⟨fun e => hij e.symm, Finset.mem_univ _⟩, hn⟩)
          simp only [hK, hij, hnear, ite_false]; exact le_rfl
    calc ∑ j, K i j ≤ ∑ j, (if j ∈ S then B / (1 + N) else 0) := Finset.sum_le_sum fun j _ => hper j
      _ = N * (B / (1 + N)) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ B := by
          rw [mul_div_assoc', div_le_iff₀ hN0]
          nlinarith
  have hE : ∀ I J : Fin m × Fin d, |Eell d m b ℓ L y I J| ≤ K I.1 J.1 := by
    intro I J
    by_cases h : I.1 = J.1
    · simp only [Eell, h, ite_true, hK, abs_zero]; exact le_rfl
    · simp only [Eell, h, ite_false]
      by_cases hn : torusDist (X I.1 - X J.1) ≤ ℓ
      · have hKij : K I.1 J.1 = C1 * ((aW b ℓ L X I.1 J.1 (X I.1) + aW b ℓ L X I.1 J.1 (X J.1)) / 2) := by
          simp only [hK, h, hn, ite_true, ite_false]
        rw [hKij]
        exact hB ℓ L (aW b ℓ L X I.1 J.1) hℓ hℓ1 hL (hW m X I.1 J.1 ℓ L hℓ hL) _ _ I.2 J.2
      · have hz : Eblock d m b ℓ L y I.1 J.1 = 0 := by
          unfold Eblock
          refine Eblk_zero_of_far hℓ hℓ1 (isSmoothTorus_aW hb ℓ L y I.1 J.1) _ _ ?_
          rw [liftE_sub, ← coverProj_eq_liftE, ← coverProj_eq_liftE]
          exact (not_le.mp hn).le
        rw [hz]
        simp only [hK, h, hn, ite_false, Matrix.zero_apply, abs_zero]; exact le_rfl
  exact quad_form_bound (Eell d m b ℓ L y) K B hK0 hKs hR hE ξ

end

end UniformLSI.Lib.Mobile
