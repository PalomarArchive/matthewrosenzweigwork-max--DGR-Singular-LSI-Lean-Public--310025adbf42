module

public import Mathlib
public import UniformLSI.Lib.MobCurv.HessLower
public import UniformLSI.Lib.MobCurv.Pack

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

theorem mcNear_le {d m : ℕ} (X : Config d m) {i j : Fin m} (hij : j ≠ i) :
    mcNear X i ≤ torusDist (X i - X j) := by
  unfold mcNear
  exact ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact torusDist_nonneg _⟩ (⟨j, hij⟩ : {j : Fin m // j ≠ i})

theorem mcNear_nonneg {d m : ℕ} (X : Config d m) (i : Fin m) : 0 ≤ mcNear X i := by
  unfold mcNear
  exact Real.iInf_nonneg fun k => torusDist_nonneg _

theorem exists_near {d m : ℕ} (X : Config d m) (hm : 2 ≤ m) (i : Fin m) :
    ∃ j, j ≠ i ∧ mcNear X i = torusDist (X i - X j) := by
  have hne : Nonempty {j : Fin m // j ≠ i} := by
    by_cases h : i = ⟨0, by omega⟩
    · exact ⟨⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩⟩
    · exact ⟨⟨⟨0, by omega⟩, fun e => h e.symm⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j : {j : Fin m // j ≠ i} => torusDist (X i - X j))
  exact ⟨j.1, j.2, by unfold mcNear; exact hj.symm⟩

theorem exists_scale {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 16) :
    ∃ k : ℕ, 2 * δ ≤ mcScale k ∧ mcScale k < 4 * δ := by
  have hex : ∃ k : ℕ, mcScale k < 4 * δ := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 16 * δ by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨k, ?_⟩
    unfold mcScale; nlinarith
  classical
  set k0 := Nat.find hex with hk0
  have hk0s : mcScale k0 < 4 * δ := Nat.find_spec hex
  have hk0pos : k0 ≠ 0 := by
    intro h0
    rw [h0] at hk0s
    unfold mcScale at hk0s; norm_num at hk0s; linarith
  obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero hk0pos
  have hnot : ¬ mcScale k1 < 4 * δ := Nat.find_min hex (by omega)
  refine ⟨k0, ?_, hk0s⟩
  rw [hk1, mcScale_succ]
  linarith [not_lt.1 hnot]


theorem pairGain_ge {d m : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) {L α cg : ℝ}
    (hα : 0 < α) (hcg : 0 < cg) (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (X : Config d m) (i j : Fin m)
    {δ : ℝ} (hδ : 0 < δ) (hr : torusDist (X i - X j) = δ) (hh : Real.sqrt ε ≤ δ) (k : ℕ)
    (hk1 : 2 * δ ≤ mcScale k) (hk2 : mcScale k < 4 * δ) (hkon : mcScaleOn d m ε k) :
    cg * 2 ^ (α - 1) * (m : ℝ) ^ (α / (d : ℝ)) * δ ^ (-((d : ℝ) - α)) /
        nW b (mcScale k) L X i j (X i) ≤ pairGain d m b L α cg ε X i j := by
  have hkS : k ∈ scaleSet d m ε := (mem_scaleSet hε).2 hkon
  have hnn : ∀ k' ∈ scaleSet d m ε, 0 ≤ wk d m α k' *
      (if mcScale k' / 4 ≤ torusDist (X i - X j) ∧ torusDist (X i - X j) ≤ mcScale k' / 2 ∧
        Real.sqrt ε ≤ torusDist (X i - X j) then
      cg * ((aW b (mcScale k') L X i j (X i) + aW b (mcScale k') L X i j (X j)) / 2) *
        torusDist (X i - X j) ^ (-(d : ℝ)) else 0) := by
    intro k' _
    refine mul_nonneg (wk_nonneg d m α k') ?_
    split_ifs
    · have h1 : 0 ≤ aW b (mcScale k') L X i j (X i) :=
        inv_nonneg.2 (by linarith [nW_ge_one hb (mcScale k') L X i j (X i)])
      have h2 : 0 ≤ aW b (mcScale k') L X i j (X j) :=
        inv_nonneg.2 (by linarith [nW_ge_one hb (mcScale k') L X i j (X j)])
      have : 0 ≤ torusDist (X i - X j) ^ (-(d : ℝ)) := Real.rpow_nonneg (torusDist_nonneg _) _
      positivity
    · exact le_rfl
  refine le_trans ?_ (Finset.single_le_sum hnn hkS)
  have hcond : mcScale k / 4 ≤ torusDist (X i - X j) ∧ torusDist (X i - X j) ≤ mcScale k / 2 ∧
      Real.sqrt ε ≤ torusDist (X i - X j) := by
    rw [hr]; exact ⟨by linarith, by linarith, hh⟩
  simp only [hcond, and_self, ite_true]
  rw [hr]
  set n := nW b (mcScale k) L X i j (X i) with hn
  have hn1 : 1 ≤ n := nW_ge_one hb _ _ _ _ _ _
  have hn0 : 0 < n := by linarith
  have hA : 1 / (2 * n) ≤ (aW b (mcScale k) L X i j (X i) + aW b (mcScale k) L X i j (X j)) / 2 := by
    have h2 : 0 ≤ aW b (mcScale k) L X i j (X j) :=
      inv_nonneg.2 (by linarith [nW_ge_one hb (mcScale k) L X i j (X j)])
    have : aW b (mcScale k) L X i j (X i) = n⁻¹ := rfl
    rw [this]
    rw [show 1 / (2 * n) = n⁻¹ / 2 by field_simp]
    linarith
  have hw : (m : ℝ) ^ (α / (d : ℝ)) * 2 ^ α * δ ^ α ≤ wk d m α k := by
    unfold wk
    have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg m) _
    calc (m : ℝ) ^ (α / (d : ℝ)) * 2 ^ α * δ ^ α
        = ((m : ℝ) ^ (1 / (d : ℝ)) * (2 * δ)) ^ α := by
          have e : (m : ℝ) ^ (α / (d : ℝ)) = ((m : ℝ) ^ (1 / (d : ℝ))) ^ α := by
            rw [← Real.rpow_mul (Nat.cast_nonneg m)]; congr 1; ring
          rw [e, Real.mul_rpow hm0 (by positivity), Real.mul_rpow (by norm_num) hδ.le]
          ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by nlinarith [hk1]) hα.le
  have hr0 : 0 ≤ δ ^ (-(d : ℝ)) := Real.rpow_nonneg hδ.le _
  have hcA : 0 ≤ cg * ((aW b (mcScale k) L X i j (X i) + aW b (mcScale k) L X i j (X j)) / 2) *
      δ ^ (-(d : ℝ)) := by
    have h1 : 0 ≤ aW b (mcScale k) L X i j (X i) :=
      inv_nonneg.2 (by linarith [nW_ge_one hb (mcScale k) L X i j (X i)])
    have h2 : 0 ≤ aW b (mcScale k) L X i j (X j) :=
      inv_nonneg.2 (by linarith [nW_ge_one hb (mcScale k) L X i j (X j)])
    positivity
  have hid : cg * 2 ^ (α - 1) * (m : ℝ) ^ (α / (d : ℝ)) * δ ^ (-((d : ℝ) - α)) / n =
      ((m : ℝ) ^ (α / (d : ℝ)) * 2 ^ α * δ ^ α) * (cg * (1 / (2 * n)) * δ ^ (-(d : ℝ))) := by
    have e1 : (2 : ℝ) ^ (α - 1) = 2 ^ α / 2 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    have e2 : δ ^ (-((d : ℝ) - α)) = δ ^ α * δ ^ (-(d : ℝ)) := by
      rw [← Real.rpow_add hδ]; congr 1; ring
    rw [e1, e2]
    field_simp
  rw [hid]
  calc _ ≤ wk d m α k * (cg * (1 / (2 * n)) * δ ^ (-(d : ℝ))) := by
        apply mul_le_mul_of_nonneg_right hw (by positivity)
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (wk_nonneg d m α k)
        have : cg * (1 / (2 * n)) * δ ^ (-(d : ℝ)) ≤
            cg * ((aW b (mcScale k) L X i j (X i) + aW b (mcScale k) L X i j (X j)) / 2) *
              δ ^ (-(d : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hcg.le) hr0
        exact this


theorem rpow_quad_aux {y e : ℝ} (hy : 0 ≤ y) (he : 0 ≤ e) :
    (1 + y ^ 2) ^ (-e) ≤ 2 ^ e * ((1 + y) ^ (-(2 * e))) := by
  have h1 : (1 + y) ^ 2 / 2 ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (1 - y)]
  have h0 : 0 < (1 + y) ^ 2 / 2 := by positivity
  have h2 : (1 + y ^ 2) ^ (-e) ≤ ((1 + y) ^ 2 / 2) ^ (-e) :=
    Real.rpow_le_rpow_of_nonpos h0 h1 (by linarith)
  refine h2.trans (le_of_eq ?_)
  have h3 : ((1 + y) ^ 2 / 2) ^ (-e) = ((1 + y) ^ 2) ^ (-e) * (2 : ℝ) ^ e := by
    rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg _) (by norm_num), Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  rw [h3]
  have h4 : ((1 + y) ^ 2) ^ (-e) = (1 + y) ^ (-(2 * e)) := by
    rw [show ((1 + y) ^ 2 : ℝ) = (1 + y) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [h4]; ring

theorem chiW_le_shell {d : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (hCb : 1 ≤ Cb)
    {ℓ L δ : ℝ} (hL : 1 ≤ L) (hℓ : 0 < ℓ) (hδ : 0 < δ) (hℓδ : ℓ ≤ 4 * δ) (z : Torus d) :
    chiW d b ℓ L z ≤ 2 ^ (((d : ℝ) + 1) / 2) *
      ((1 + torusDist z / (4 * L * Real.sqrt Cb * δ)) ^ (d + 1))⁻¹ := by
  have hsC : 1 ≤ Real.sqrt Cb := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hCb
  have hsC0 : 0 < Real.sqrt Cb := by linarith
  have hCb0 : 0 < Cb := by linarith
  set D := torusDist z with hD
  have hD0 : 0 ≤ D := torusDist_nonneg _
  set y0 := D / (4 * L * Real.sqrt Cb * δ) with hy0
  have hy00 : 0 ≤ y0 := by positivity
  have hLℓ : 0 < L * ℓ := by positivity
  -- `b z/(Lℓ)² ≥ y0²`
  have hbz : D ^ 2 / Cb ≤ b z := (hb.comparable z).1
  have hy1 : y0 ^ 2 ≤ b z / (L * ℓ) ^ 2 := by
    have h1 : y0 ≤ D / (L * Real.sqrt Cb * ℓ) := by
      rw [hy0]
      apply div_le_div_of_nonneg_left hD0 (by positivity)
      nlinarith [mul_pos (by linarith : (0 : ℝ) < L) hsC0]
    have h2 : (D / (L * Real.sqrt Cb * ℓ)) ^ 2 = D ^ 2 / Cb / (L * ℓ) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hCb0.le]; field_simp
    calc y0 ^ 2 ≤ (D / (L * Real.sqrt Cb * ℓ)) ^ 2 := pow_le_pow_left₀ hy00 h1 2
      _ = D ^ 2 / Cb / (L * ℓ) ^ 2 := h2
      _ ≤ b z / (L * ℓ) ^ 2 := div_le_div_of_nonneg_right hbz (by positivity)
  unfold chiW
  have e : (0 : ℝ) ≤ ((d : ℝ) + 1) / 2 := by positivity
  calc (1 + b z / (L * ℓ) ^ 2) ^ (-(((d : ℝ) + 1) / 2)) ≤ (1 + y0 ^ 2) ^ (-(((d : ℝ) + 1) / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ ≤ 2 ^ (((d : ℝ) + 1) / 2) * ((1 + y0) ^ (-(2 * (((d : ℝ) + 1) / 2)))) :=
        rpow_quad_aux hy00 e
    _ = _ := by
        rw [show 2 * (((d : ℝ) + 1) / 2) = ((d + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg (by positivity), Real.rpow_natCast]

end
end UniformLSI.Lib.MobCurv
