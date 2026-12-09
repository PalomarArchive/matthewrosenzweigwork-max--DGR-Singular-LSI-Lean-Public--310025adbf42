module

public import Mathlib
public import UniformLSI.Lib.MobCurv.Defs
public import UniformLSI.Lib.MobCurv.HessLower
public import UniformLSI.Lib.MobCurv.PackMain

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

theorem chartQuad_one_le {d : ℕ} (hd : 1 ≤ d) {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) :
    1 ≤ Cb := by
  have hCb0 : 0 ≤ Cb := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ fun z => b (liftE d z)) 0)) (hb.hess 0)
  set y : Eucl d := EuclideanSpace.single ⟨0, by omega⟩ (1 / 4 : ℝ) with hy
  have hyn : ‖y‖ = 1 / 4 := by
    rw [hy, PiLp.norm_single]; norm_num
  have hbx : b (liftE d y) = 1 / 16 := by
    rw [hb.chart y (by rw [hyn]), hyn]; norm_num
  obtain ⟨h1, h2⟩ := hb.comparable (liftE d y)
  rw [hbx] at h1 h2
  set D := torusDist (liftE d y) with hD
  have hCb : 0 < Cb := by
    rcases hCb0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at h2; linarith [sq_nonneg D]
  have h3 : D ^ 2 ≤ Cb / 16 := by
    rw [div_le_iff₀ hCb] at h1; linarith
  have h4 : 1 / 16 ≤ Cb * (Cb / 16) := h2.trans (mul_le_mul_of_nonneg_left h3 hCb.le)
  by_contra hc
  have : Cb < 1 := not_le.1 hc
  nlinarith

theorem sum_pairs_eq {m : ℕ} (f : Fin m → Fin m → ℝ) :
    ∑ p ∈ pairs m, f p.1 p.2 = ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  classical
  unfold pairs
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp


theorem mobile_smearing_packing (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α < 1) {w : Torus d → ℝ} (hw : IsSmoothTorus w) (hwe : ∀ x, w (-x) = w x)
    (hG : ∀ x : Torus d, x ≠ 0 → 0 ≤ gKernel d hd a ha 0 x + w x)
    {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) (qlo qhi : ℝ) (hqlo : 0 < qlo)
    (hqq : qlo ≤ qhi) (M0 : ℝ) :
    ∃ L M c C : ℝ, 1 ≤ L ∧ M0 ≤ M ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ (m : ℕ) (ε : ℝ≥0), 0 < ε → ∀ q : Fin m → Torus d → ℝ, MeasRef m qlo qhi q →
        ∀ (lam : ℝ), 0 ≤ lam → ∀ X : Config d m,
          c * mcTheta d α m lam ε X - C * (lam * (m : ℝ) ^ 2) ≤
            -(∑ c, ∑ c', mcBq d m b L M α ε q X c c' *
              hessEntry (mcEnergy d hd a ha w ε m lam) X c c') := by
  have _ := hwe
  have _ := hG
  have hCb : 1 ≤ Cb := chartQuad_one_le (by omega) hb
  obtain ⟨L0, cg, K, C2, Cw, hL0, hcg, hK, hC2, hCw, H⟩ := hess_lower d hd a ha hα0 hw hb hqlo hqq
  obtain ⟨Cp, hCp, hpack⟩ := pack_main d hd hα0 hα1 hb hCb hL0 hcg
  have hqhi : 0 < qhi := lt_of_lt_of_le hqlo hqq
  have hCa := Ca_nonneg hα0
  set Cp1 : ℝ := Cp + 1 with hCp1
  have hCp1p : 0 < Cp1 := by linarith
  set c : ℝ := min 1 (2 * (qhi ^ 2)⁻¹ / Cp1) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hcCp : c * Cp1 ≤ 2 * (qhi ^ 2)⁻¹ := by
    have : c ≤ 2 * (qhi ^ 2)⁻¹ / Cp1 := min_le_right _ _
    rw [le_div_iff₀ hCp1p] at this; exact this
  set M1 : ℝ := qhi / (2 * a) * (c * Cp1 + 2 * Ca α * K / qlo ^ 2) with hM1
  set M : ℝ := max M0 (max M1 0) with hM
  have hMnn : 0 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMM1 : M1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  set Cc : ℝ := 2 * M * (a + d * Cw) / qlo + 2 * Ca α * C2 / qlo ^ 2 with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  set C : ℝ := c * Cp + Cc with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨L0, M, c, C, hL0, le_max_left _ _, hc0, hC0, ?_⟩
  intro m ε hε q hq lam hlam X
  have hε' : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
  have hqX : ∀ i, qlo ≤ q i (X i) ∧ q i (X i) ≤ qhi := fun i => hq.2 i (X i)
  have hhl := H L0 M le_rfl hMnn m ε hε' q X hqX lam hlam
  set chk : ℝ := 2 * M * a / qhi - 2 * Ca α * K / qlo ^ 2 with hchk
  have hchk1 : c * Cp1 ≤ chk := by
    have h1 : 2 * M1 * a / qhi = c * Cp1 + 2 * Ca α * K / qlo ^ 2 := by
      rw [hM1]; field_simp
    have h2 : 2 * M1 * a / qhi ≤ 2 * M * a / qhi := by
      apply div_le_div_of_nonneg_right _ hqhi.le
      nlinarith
    rw [hchk]; linarith
  set PG : ℝ := ∑ p ∈ pairs m, pairGain d m b L0 α cg ε X p.1 p.2 with hPG
  set PH : ℝ := ∑ p ∈ pairs m, hk d (ε : ℝ) (X p.1 - X p.2) with hPH
  have hPG0 : 0 ≤ PG := Finset.sum_nonneg fun p _ => pairGain_nonneg hb hcg.le ε X p.1 p.2
  have hPH0 : 0 ≤ PH := Finset.sum_nonneg fun p _ => (hk_pos hε' _).le
  have hsplit : ∑ p ∈ pairs m, (chk * hk d (ε : ℝ) (X p.1 - X p.2) +
      2 * (qhi ^ 2)⁻¹ * pairGain d m b L0 α cg ε X p.1 p.2) = chk * PH + 2 * (qhi ^ 2)⁻¹ * PG := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplit] at hhl
  have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
  by_cases hm : 2 ≤ m
  · simp only [mcTheta, hm, ↓reduceIte]
    have hP := hpack m hm ε hε' X
    have hPH' : lam * ∑ i, ∑ j ∈ Finset.Ioi i, hk d (ε : ℝ) (X i - X j) = lam * PH := by
      rw [hPH, sum_pairs_eq (fun i j => hk d (ε : ℝ) (X i - X j))]
    rw [hPH']
    set θE : ℝ := (m : ℝ) ^ (α / (d : ℝ)) *
      ∑ i, (max (mcNear X i) (Real.sqrt ε)) ^ (-((d : ℝ) - α)) with hθE
    have e0 : lam * (m : ℝ) ^ (α / (d : ℝ)) *
        ∑ i, (max (mcNear X i) (Real.sqrt ε)) ^ (-((d : ℝ) - α)) = lam * θE := by rw [hθE]; ring
    rw [e0]
    have hA1 : c * (lam * θE) ≤ c * (lam * (Cp * (PG + (m : ℝ) ^ 2 + PH))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP hlam) hc0.le
    have hA2 : lam * (c * Cp * PG) ≤ lam * (2 * (qhi ^ 2)⁻¹ * PG) := by
      apply mul_le_mul_of_nonneg_left _ hlam
      apply mul_le_mul_of_nonneg_right _ hPG0
      nlinarith
    have hA3 : lam * (c * Cp1 * PH) ≤ lam * (chk * PH) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hchk1 hPH0) hlam
    have hr : (lam * (c * (Cp * (PG + (m : ℝ) ^ 2 + PH)))) = lam * (c * Cp * PG) + lam * (c * Cp * (m : ℝ) ^ 2) + lam * (c * Cp * PH) := by ring
    have hr2 : lam * (c * Cp1 * PH) = lam * (c * Cp * PH) + lam * (c * PH) := by rw [hCp1]; ring
    have hr3 : C * (lam * (m : ℝ) ^ 2) = lam * (c * Cp * (m : ℝ) ^ 2) + lam * (m : ℝ) ^ 2 * Cc := by
      rw [hCdef]; ring
    have hr4 : c * (lam * (Cp * (PG + (m : ℝ) ^ 2 + PH))) = lam * (c * (Cp * (PG + (m : ℝ) ^ 2 + PH))) := by ring
    have hr5 : c * (lam * PH) = lam * (c * PH) := by ring
    have hr6 : lam * (2 * (qhi ^ 2)⁻¹ * PG) = lam * (2 * (qhi ^ 2)⁻¹ * PG) := rfl
    have hr7 : lam * ((m : ℝ) ^ 2 * Cc) = lam * (m : ℝ) ^ 2 * Cc := by ring
    have hr8 : lam * (chk * PH + 2 * (qhi ^ 2)⁻¹ * PG) = lam * (chk * PH) + lam * (2 * (qhi ^ 2)⁻¹ * PG) := by ring
    rw [mul_add, hr3, hr5]
    rw [hr7, hr8] at hhl
    linarith
  · simp only [mcTheta, hm, ↓reduceIte, mul_zero, zero_sub]
    have hchkp : 0 ≤ chk := le_trans (by positivity) hchk1
    have h1 : 0 ≤ lam * (chk * PH + 2 * (qhi ^ 2)⁻¹ * PG) :=
      mul_nonneg hlam (add_nonneg (mul_nonneg hchkp hPH0) (by positivity))
    have h2 : lam * (m : ℝ) ^ 2 * Cc ≤ C * (lam * (m : ℝ) ^ 2) := by
      have : lam * (m : ℝ) ^ 2 * Cc ≤ lam * (m : ℝ) ^ 2 * C := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hCdef]; have := mul_nonneg hc0.le hCp; linarith
      linarith
    have hr7 : lam * ((m : ℝ) ^ 2 * Cc) = lam * (m : ℝ) ^ 2 * Cc := by ring
    rw [hr7] at hhl
    linarith

end
end UniformLSI.Lib.MobCurv
