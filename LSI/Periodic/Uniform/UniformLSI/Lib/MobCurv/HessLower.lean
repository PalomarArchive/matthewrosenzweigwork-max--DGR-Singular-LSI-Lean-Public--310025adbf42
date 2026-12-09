module

public import Mathlib
public import UniformLSI.Lib.MobCurv.PairScale
public import UniformLSI.Lib.MobCurv.DivFree
public import UniformLSI.Lib.MobCurv.Assembly
public import UniformLSI.Lib.MobCurv.Scales

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix

namespace UniformLSI.Lib.MobCurv

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.Mobile UniformLSI.Lib.CondPI
  UniformLSI.Lib.Kernel

noncomputable section

open Classical in
theorem pair_term (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb)
    (ε : ℝ≥0) (hε : 0 < (ε : ℝ)) (m : ℕ) (L M α : ℝ) (q : Fin m → Torus d → ℝ) (X : Config d m)
    (i j : Fin m) (hij : i ≠ j) :
    ∑ r, ∑ s, fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) (posE (coverRep X) i - posE (coverRep X) j)
          (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) *
        (mcBq d m b L M α ε q X (i, r) (i, s) - mcBq d m b L M α ε q X (i, r) (j, s) -
          mcBq d m b L M α ε q X (j, r) (i, s) + mcBq d m b L M α ε q X (j, r) (j, s)) =
      (M / q i (X i) + M / q j (X j)) *
          ∑ r, fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) (posE (coverRep X) i - posE (coverRep X) j)
            (EuclideanSpace.single r 1) (EuclideanSpace.single r 1) -
        2 * (q i (X i) * q j (X j))⁻¹ * ∑ k ∈ scaleSet d m ε, wk d m α k *
          ∑ r, ∑ s, Eblock d m b (mcScale k) L (coverRep X) i j r s *
            fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) (posE (coverRep X) i - posE (coverRep X) j)
              (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) := by
  set z := posE (coverRep X) i - posE (coverRep X) j with hz
  set D : Fin d → Fin d → ℝ := fun r s => fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) z
    (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) with hD
  have hDs : ∀ r s, D r s = D s r := fun r s => D2Gc_symm d hd a ha hw ε hε z _ _
  set y := coverRep X with hy
  set S := scaleSet d m ε with hS
  set c := (q i (X i) * q j (X j))⁻¹ with hc
  set E : ℕ → Fin d → Fin d → ℝ := fun k r s => Eblock d m b (mcScale k) L y i j r s with hE
  have hji : j ≠ i := hij.symm
  have e1 : ∀ r s, mcBq d m b L M α ε q X (i, r) (i, s) = if r = s then M / q i (X i) else 0 :=
    fun r s => mcBq_diag_block d m b L M α ε q X i r s
  have e2 : ∀ r s, mcBq d m b L M α ε q X (j, r) (j, s) = if r = s then M / q j (X j) else 0 :=
    fun r s => mcBq_diag_block d m b L M α ε q X j r s
  have e3 : ∀ r s, mcBq d m b L M α ε q X (i, r) (j, s) = c * ∑ k ∈ S, wk d m α k * E k r s := by
    intro r s
    rw [mcBq_off_entry d m b L M α ε hε q X (i, r) (j, s) hij]
    simp only [Eell, hij, ite_false, hE, hc, hy, hS]
  have e4 : ∀ r s, mcBq d m b L M α ε q X (j, r) (i, s) = c * ∑ k ∈ S, wk d m α k * E k s r := by
    intro r s
    rw [mcBq_off_entry d m b L M α ε hε q X (j, r) (i, s) hji]
    have hsy : ∀ k, Eblock d m b (mcScale k) L y j i r s = Eblock d m b (mcScale k) L y i j s r := by
      intro k
      rw [Eblock_symm hb m (mcScale_pos k) (mcScale_le_quarter k) y i j]
      rfl
    simp only [Eell, hji, ite_false, hE, hc]
    rw [mul_comm (q j (X j)) (q i (X i))]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hsy k]
  simp only [e1, e2, e3, e4, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have t1 : ∑ r, ∑ s, D r s * (if r = s then M / q i (X i) else 0) = M / q i (X i) * ∑ r, D r r := by
    simp [mul_comm, Finset.mul_sum]
  have t2 : ∑ r, ∑ s, D r s * (if r = s then M / q j (X j) else 0) = M / q j (X j) * ∑ r, D r r := by
    simp [mul_comm, Finset.mul_sum]
  have t3 : ∑ r, ∑ s, D r s * (c * ∑ k ∈ S, wk d m α k * E k r s) =
      c * ∑ k ∈ S, wk d m α k * ∑ r, ∑ s, E k r s * D r s := by
    have h1 : ∀ r s, D r s * (c * ∑ k ∈ S, wk d m α k * E k r s) =
        c * ∑ k ∈ S, wk d m α k * (E k r s * D r s) := by
      intro r s
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [h1]
    simp only [← Finset.mul_sum]
    rw [sum_comm3 S (fun r s k => wk d m α k * (E k r s * D r s))]
    simp only [← Finset.mul_sum]
  have t4 : ∑ r, ∑ s, D r s * (c * ∑ k ∈ S, wk d m α k * E k s r) =
      c * ∑ k ∈ S, wk d m α k * ∑ r, ∑ s, E k r s * D r s := by
    rw [← t3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hDs r s]
  rw [t1, t2, t3, t4]
  ring


/-- the curvature gain of a pair over the scales used -/
def pairGain (d m : ℕ) (b : Torus d → ℝ) (L α cg : ℝ) (ε : ℝ≥0) (X : Config d m)
    (i j : Fin m) : ℝ :=
  ∑ k ∈ scaleSet d m ε, wk d m α k *
    (if mcScale k / 4 ≤ torusDist (X i - X j) ∧ torusDist (X i - X j) ≤ mcScale k / 2 ∧
        Real.sqrt ε ≤ torusDist (X i - X j) then
      cg * ((aW b (mcScale k) L X i j (X i) + aW b (mcScale k) L X i j (X j)) / 2) *
        torusDist (X i - X j) ^ (-(d : ℝ)) else 0)

/-- the constant `∑ w_k` bound -/
def Ca (α : ℝ) : ℝ := (1 - (1 / 2 : ℝ) ^ α)⁻¹

theorem Ca_nonneg {α : ℝ} (hα : 0 < α) : 0 ≤ Ca α := by
  have hr1 : (1 / 2 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  unfold Ca
  exact inv_nonneg.2 (by linarith)

theorem pairGain_nonneg {d m : ℕ} {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb) {L α cg : ℝ}
    (hcg : 0 ≤ cg) (ε : ℝ≥0) (X : Config d m) (i j : Fin m) :
    0 ≤ pairGain d m b L α cg ε X i j := by
  unfold pairGain
  refine Finset.sum_nonneg fun k _ => mul_nonneg (wk_nonneg d m α k) ?_
  split_ifs
  · have h1 : 0 ≤ aW b (mcScale k) L X i j (X i) := inv_nonneg.2 (by linarith [nW_ge_one hb (mcScale k) L X i j (X i)])
    have h2 : 0 ≤ aW b (mcScale k) L X i j (X j) := inv_nonneg.2 (by linarith [nW_ge_one hb (mcScale k) L X i j (X j)])
    have : 0 ≤ torusDist (X i - X j) ^ (-(d : ℝ)) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    positivity
  · exact le_rfl


open Classical in
theorem pair_lower (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {α : ℝ} (hα : 0 < α) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb)
    {qlo qhi : ℝ} (hqlo : 0 < qlo) (hqq : qlo ≤ qhi) :
    ∃ L0 cg K C2 Cw : ℝ, 1 ≤ L0 ∧ 0 < cg ∧ 0 ≤ K ∧ 0 ≤ C2 ∧ 0 ≤ Cw ∧
      ∀ (L M : ℝ), L0 ≤ L → 0 ≤ M → ∀ (m : ℕ) (ε : ℝ≥0), 0 < (ε : ℝ) →
        ∀ (q : Fin m → Torus d → ℝ) (X : Config d m),
          (∀ i, qlo ≤ q i (X i) ∧ q i (X i) ≤ qhi) → ∀ i j : Fin m, i ≠ j →
          (2 * M * a / qhi - 2 * Ca α * K / qlo ^ 2) * hk d (ε : ℝ) (X i - X j) +
            2 * (qhi ^ 2)⁻¹ * pairGain d m b L α cg ε X i j -
            (2 * M * (a + d * Cw) / qlo + 2 * Ca α * C2 / qlo ^ 2) ≤
          -(∑ r, ∑ s, fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε))
              (posE (coverRep X) i - posE (coverRep X) j)
              (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) *
            (mcBq d m b L M α ε q X (i, r) (i, s) - mcBq d m b L M α ε q X (i, r) (j, s) -
              mcBq d m b L M α ε q X (j, r) (i, s) + mcBq d m b L M α ε q X (j, r) (j, s))) := by
  obtain ⟨L0, cg, K, C2, hL0, hcg, hK, hC2, hP⟩ := pair_scale d hd a ha hw hb
  obtain ⟨Cw, hCw, hWh⟩ := W_hess_bound hw
  refine ⟨L0, cg, K, C2, Cw, hL0, hcg, hK, hC2, hCw, ?_⟩
  intro L M hL hM m ε hε q X hq i j hij
  rw [pair_term d hd a ha hw hb ε hε m L M α q X i j hij]
  set z := posE (coverRep X) i - posE (coverRep X) j with hz
  have hlz : liftE d z = X i - X j := by
    rw [hz, liftE_sub, liftE_posE, liftE_posE, UniformLSI.Lib.Calculus.coverProj_coverRep]
  set hkv := hk d (ε : ℝ) (X i - X j) with hhk
  have hkpos : 0 ≤ hkv := (hk_pos hε _).le
  set T := ∑ r, fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) z (EuclideanSpace.single r 1)
    (EuclideanSpace.single r 1) with hT
  have hTr := Gc_trace d hd a ha hw ε hε z
  rw [hlz] at hTr
  have hWtr : |∑ p, fderiv ℝ (fderiv ℝ (Wc d w ε)) z (EuclideanSpace.single p 1)
        (EuclideanSpace.single p 1)| ≤ d * Cw := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _p : Fin d, Cw := Finset.sum_le_sum fun p _ => by
            have := hWh ε z (EuclideanSpace.single p 1) (EuclideanSpace.single p 1)
            rw [norm_single_one, mul_one, mul_one] at this; exact this
      _ = d * Cw := by simp
  have hT1 : a * hkv - a - d * Cw ≤ -T := by
    rw [hT, hTr]
    have := (abs_le.1 hWtr).2
    linarith
  -- bounds on the `q`
  obtain ⟨hqi1, hqi2⟩ := hq i
  obtain ⟨hqj1, hqj2⟩ := hq j
  have hqi0 : 0 < q i (X i) := lt_of_lt_of_le hqlo hqi1
  have hqj0 : 0 < q j (X j) := lt_of_lt_of_le hqlo hqj1
  have hqhi : 0 < qhi := lt_of_lt_of_le hqlo hqq
  set P := M / q i (X i) + M / q j (X j) with hPdef
  have hP1 : 2 * M / qhi ≤ P := by
    have h1 : M / qhi ≤ M / q i (X i) := div_le_div_of_nonneg_left hM hqi0 hqi2
    have h2 : M / qhi ≤ M / q j (X j) := div_le_div_of_nonneg_left hM hqj0 hqj2
    rw [hPdef]; have : 2 * M / qhi = M / qhi + M / qhi := by ring
    linarith
  have hP2 : P ≤ 2 * M / qlo := by
    have h1 : M / q i (X i) ≤ M / qlo := div_le_div_of_nonneg_left hM hqlo hqi1
    have h2 : M / q j (X j) ≤ M / qlo := div_le_div_of_nonneg_left hM hqlo hqj1
    rw [hPdef]; have : 2 * M / qlo = M / qlo + M / qlo := by ring
    linarith
  have hP0 : 0 ≤ P := le_trans (by positivity) hP1
  have hdCw : 0 ≤ a + d * Cw := by positivity
  have f1 : 2 * M / qhi * (a * hkv) ≤ P * (a * hkv) :=
    mul_le_mul_of_nonneg_right hP1 (by positivity)
  have f2 : P * (a + d * Cw) ≤ 2 * M / qlo * (a + d * Cw) := mul_le_mul_of_nonneg_right hP2 hdCw
  have hPT : P * (a * hkv - a - d * Cw) ≤ P * (-T) := mul_le_mul_of_nonneg_left hT1 hP0
  -- the `Q` part
  set c := (q i (X i) * q j (X j))⁻¹ with hc
  have hcpos : 0 < c := by positivity
  have hc1 : (qhi ^ 2)⁻¹ ≤ c := by
    rw [hc]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [mul_le_mul hqi2 hqj2 hqj0.le hqhi.le]
  have hc2 : c ≤ (qlo ^ 2)⁻¹ := by
    rw [hc]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [mul_le_mul hqi1 hqj1 hqlo.le hqi0.le]
  have hN0 : 0 ≤ K * hkv + C2 := by positivity
  set Gn := pairGain d m b L α cg ε X i j with hGn
  have hGn0 : 0 ≤ Gn := pairGain_nonneg hb hcg.le ε X i j
  have hQ : -(Ca α * (K * hkv + C2)) + Gn ≤ ∑ k ∈ scaleSet d m ε, wk d m α k *
      ∑ r, ∑ s, Eblock d m b (mcScale k) L (coverRep X) i j r s *
        fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) z (EuclideanSpace.single r 1)
          (EuclideanSpace.single s 1) := by
    have hSk : ∀ k ∈ scaleSet d m ε, mcScaleOn d m ε k := fun k hk => (mem_scaleSet hε).1 hk
    have pk : ∀ k ∈ scaleSet d m ε, wk d m α k * (-(K * hkv + C2) + (if mcScale k / 4 ≤ torusDist (X i - X j) ∧
        torusDist (X i - X j) ≤ mcScale k / 2 ∧ Real.sqrt ε ≤ torusDist (X i - X j) then
      cg * ((aW b (mcScale k) L X i j (X i) + aW b (mcScale k) L X i j (X j)) / 2) *
        torusDist (X i - X j) ^ (-(d : ℝ)) else 0)) ≤ wk d m α k *
      ∑ r, ∑ s, Eblock d m b (mcScale k) L (coverRep X) i j r s *
        fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) z (EuclideanSpace.single r 1)
          (EuclideanSpace.single s 1) := by
      intro k hk
      refine mul_le_mul_of_nonneg_left ?_ (wk_nonneg d m α k)
      obtain ⟨hk1, hk2⟩ := hSk k hk
      have hε1 : (ε : ℝ) ≤ 1 := by
        have h4 : Real.sqrt ε ≤ 1 / 4 := hk1.trans (mcScale_le_quarter k)
        calc (ε : ℝ) = Real.sqrt ε ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg ε)).symm
          _ ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
          _ ≤ 1 := by norm_num
      have := hP m (mcScale k) L ε hε hε1 (mcScale_pos k) (mcScale_le_quarter k) hL (coverRep X) i j hij
      simp only [UniformLSI.Lib.Calculus.coverProj_coverRep] at this
      exact this
    have hsum := Finset.sum_le_sum pk
    have hw1 : ∑ k ∈ scaleSet d m ε, wk d m α k ≤ Ca α :=
      sum_wk_le hα d m _ fun k hk => mx_le_one ((mem_scaleSet hε).1 hk)
    have hexp : ∑ k ∈ scaleSet d m ε, wk d m α k * (-(K * hkv + C2) + (if mcScale k / 4 ≤ torusDist (X i - X j) ∧
        torusDist (X i - X j) ≤ mcScale k / 2 ∧ Real.sqrt ε ≤ torusDist (X i - X j) then
      cg * ((aW b (mcScale k) L X i j (X i) + aW b (mcScale k) L X i j (X j)) / 2) *
        torusDist (X i - X j) ^ (-(d : ℝ)) else 0)) =
        -((K * hkv + C2) * ∑ k ∈ scaleSet d m ε, wk d m α k) + Gn := by
      rw [hGn, pairGain, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have := mul_le_mul_of_nonneg_left hw1 hN0
    linarith
  have f3 : (qhi ^ 2)⁻¹ * Gn ≤ c * Gn := mul_le_mul_of_nonneg_right hc1 hGn0
  have f4 : c * (Ca α * (K * hkv + C2)) ≤ (qlo ^ 2)⁻¹ * (Ca α * (K * hkv + C2)) :=
    mul_le_mul_of_nonneg_right hc2 (mul_nonneg (Ca_nonneg hα) hN0)
  have f5 : c * (-(Ca α * (K * hkv + C2)) + Gn) ≤ c * ∑ k ∈ scaleSet d m ε, wk d m α k *
      ∑ r, ∑ s, Eblock d m b (mcScale k) L (coverRep X) i j r s *
        fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) z (EuclideanSpace.single r 1)
          (EuclideanSpace.single s 1) := mul_le_mul_of_nonneg_left hQ hcpos.le
  have e1 : 2 * M * a / qhi = 2 * M / qhi * a := by ring
  have e2 : 2 * M * (a + d * Cw) / qlo = 2 * M / qlo * (a + d * Cw) := by ring
  have e3 : 2 * Ca α * K / qlo ^ 2 = 2 * (qlo ^ 2)⁻¹ * (Ca α * K) := by ring
  have e4 : 2 * Ca α * C2 / qlo ^ 2 = 2 * (qlo ^ 2)⁻¹ * (Ca α * C2) := by ring
  rw [e1, e2, e3, e4]
  linarith


theorem card_pairs_le (m : ℕ) : ((pairs m).card : ℝ) ≤ (m : ℝ) ^ 2 := by
  have : (pairs m).card ≤ m * m := by
    calc (pairs m).card ≤ (Finset.univ : Finset (Fin m × Fin m)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = m * m := by simp
  have h : ((pairs m).card : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast this
  nlinarith

theorem hess_lower (d : ℕ) (hd : 3 ≤ d) (a : ℝ) (ha : 0 < a) {α : ℝ} (hα : 0 < α) {w : Torus d → ℝ}
    (hw : IsSmoothTorus w) {b : Torus d → ℝ} {Cb : ℝ} (hb : ChartQuad d b Cb)
    {qlo qhi : ℝ} (hqlo : 0 < qlo) (hqq : qlo ≤ qhi) :
    ∃ L0 cg K C2 Cw : ℝ, 1 ≤ L0 ∧ 0 < cg ∧ 0 ≤ K ∧ 0 ≤ C2 ∧ 0 ≤ Cw ∧
      ∀ (L M : ℝ), L0 ≤ L → 0 ≤ M → ∀ (m : ℕ) (ε : ℝ≥0), 0 < (ε : ℝ) →
        ∀ (q : Fin m → Torus d → ℝ) (X : Config d m),
          (∀ i, qlo ≤ q i (X i) ∧ q i (X i) ≤ qhi) → ∀ lam : ℝ, 0 ≤ lam →
          lam * ∑ p ∈ pairs m, ((2 * M * a / qhi - 2 * Ca α * K / qlo ^ 2) *
              hk d (ε : ℝ) (X p.1 - X p.2) +
              2 * (qhi ^ 2)⁻¹ * pairGain d m b L α cg ε X p.1 p.2) -
            lam * ((m : ℝ) ^ 2 * (2 * M * (a + d * Cw) / qlo + 2 * Ca α * C2 / qlo ^ 2)) ≤
          -(∑ c, ∑ c', mcBq d m b L M α ε q X c c' *
              hessEntry (mcEnergy d hd a ha w ε m lam) X c c') := by
  obtain ⟨L0, cg, K, C2, Cw, hL0, hcg, hK, hC2, hCw, H⟩ := pair_lower d hd a ha hα hw hb hqlo hqq
  refine ⟨L0, cg, K, C2, Cw, hL0, hcg, hK, hC2, hCw, ?_⟩
  intro L M hL hM m ε hε q X hq lam hlam
  rw [hess_contraction d hd a ha hw ε hε m lam X]
  set Cc := 2 * M * (a + d * Cw) / qlo + 2 * Ca α * C2 / qlo ^ 2 with hCc
  have hCc0 : 0 ≤ Cc := by
    have := Ca_nonneg hα
    positivity
  have hp : ∀ p ∈ pairs m, ((2 * M * a / qhi - 2 * Ca α * K / qlo ^ 2) *
              hk d (ε : ℝ) (X p.1 - X p.2) +
              2 * (qhi ^ 2)⁻¹ * pairGain d m b L α cg ε X p.1 p.2) - Cc ≤
      -(∑ r, ∑ s, fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) (Lp d m p (coverRep X))
          (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) *
        (mcBq d m b L M α ε q X (p.1, r) (p.1, s) - mcBq d m b L M α ε q X (p.1, r) (p.2, s) -
          mcBq d m b L M α ε q X (p.2, r) (p.1, s) + mcBq d m b L M α ε q X (p.2, r) (p.2, s))) := by
    intro p hpm
    have hlt : p.1 < p.2 := by simpa [pairs] using hpm
    have := H L M hL hM m ε hε q X hq p.1 p.2 hlt.ne
    have hLp : Lp d m p (coverRep X) = posE (coverRep X) p.1 - posE (coverRep X) p.2 := by
      simp [Lp, posL_apply]
    rw [hLp]
    exact this
  have hsum := Finset.sum_le_sum hp
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_neg_distrib] at hsum
  have hcard := card_pairs_le m
  have h2 : ((pairs m).card : ℝ) * Cc ≤ (m : ℝ) ^ 2 * Cc := mul_le_mul_of_nonneg_right hcard hCc0
  have h3 : lam * (∑ p ∈ pairs m, ((2 * M * a / qhi - 2 * Ca α * K / qlo ^ 2) *
              hk d (ε : ℝ) (X p.1 - X p.2) + 2 * (qhi ^ 2)⁻¹ * pairGain d m b L α cg ε X p.1 p.2)
        - (pairs m).card * Cc) ≤ lam * -∑ p ∈ pairs m, ∑ r, ∑ s, fderiv ℝ (fderiv ℝ (Gc d hd a ha w ε)) (Lp d m p (coverRep X))
          (EuclideanSpace.single r 1) (EuclideanSpace.single s 1) *
        (mcBq d m b L M α ε q X (p.1, r) (p.1, s) - mcBq d m b L M α ε q X (p.1, r) (p.2, s) -
          mcBq d m b L M α ε q X (p.2, r) (p.1, s) + mcBq d m b L M α ε q X (p.2, r) (p.2, s)) :=
    mul_le_mul_of_nonneg_left hsum hlam
  have h4 : lam * (m ^ 2 * Cc) ≥ lam * ((pairs m).card * Cc) := mul_le_mul_of_nonneg_left h2 hlam
  rw [mul_neg, mul_sub] at h3
  linarith

end
end UniformLSI.Lib.MobCurv
