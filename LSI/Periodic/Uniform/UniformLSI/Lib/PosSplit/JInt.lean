module

public import Mathlib
public import UniformLSI.Lib.PosSplit.WBar

/-!
# The tail integral `J(V) = ∫_V^∞ t^{-s/2-1} w̄_R(t) dt`

Integrability, the doubling lower bound `V^{-s/2} w̄(V) ≲ J(V)`, and the upper bounds in the two
regimes `s > 0` and `s = 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

noncomputable section

/-- `J(V) = ∫_V^∞ t^{-s/2-1} w̄_R(t) dt`. -/
def Jint (s : ℝ) (p : ℕ) (R V : ℝ) : ℝ :=
  ∫ t in Set.Ioi V, t ^ (-s / 2 - 1) * wbar p R t

variable {s : ℝ} {p : ℕ} {R V : ℝ}

theorem integrableOn_Jint (hs : 0 ≤ s) (hp : 1 ≤ p) (hR : 0 < R) (hV : 0 < V) :
    IntegrableOn (fun t : ℝ => t ^ (-s / 2 - 1) * wbar p R t) (Set.Ioi V) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hg : IntegrableOn (fun t : ℝ => (R ^ 2) ^ p * t ^ (-s / 2 - 1 - (p : ℝ))) (Set.Ioi V) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hV).const_mul _
  refine Integrable.mono' hg ?_ ?_
  · exact ((measurable_id.pow_const _).mul measurable_wbar).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans hV ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos ht0 _).le (wbar_nonneg hR ht0)),
      ← rpow_mul_pow_div ht0]
    exact mul_le_mul_of_nonneg_left (wbar_le_pow hR ht0) (Real.rpow_pos_of_pos ht0 _).le

theorem Jint_nonneg (hR : 0 < R) (hV : 0 < V) : 0 ≤ Jint s p R V :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht =>
    mul_nonneg (Real.rpow_pos_of_pos (lt_trans hV ht) _).le (wbar_nonneg hR (lt_trans hV ht))

/-- doubling lower bound: `V^{-s/2} w̄(V) ≲ J(V)`. -/
theorem Jint_lower_window (hs : 0 ≤ s) (hp : 1 ≤ p) (hR : 0 < R) (hV : 0 < V) :
    V ^ (-s / 2) * wbar p R V ≤ 2 ^ (s / 2 + 1) * 2 ^ p * Jint s p R V := by
  have hI := integrableOn_Jint hs hp hR hV
  set c : ℝ := (2 * V) ^ (-s / 2 - 1) * wbar p R (2 * V) with hc
  have h1 : ∫ t in Set.Ioc V (2 * V), c ≤
      ∫ t in Set.Ioc V (2 * V), t ^ (-s / 2 - 1) * wbar p R t := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (hI.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := lt_trans hV ht.1
    refine mul_le_mul ?_ (wbar_anti hR ht0 ht.2) (wbar_nonneg hR (by linarith [ht.2]))
      (Real.rpow_pos_of_pos ht0 _).le
    exact Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by linarith)
  have h2 : ∫ t in Set.Ioc V (2 * V), t ^ (-s / 2 - 1) * wbar p R t ≤ Jint s p R V := by
    refine setIntegral_mono_set hI ?_ (Set.Ioc_subset_Ioi_self.eventuallyLE)
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.rpow_pos_of_pos (lt_trans hV ht) _).le (wbar_nonneg hR (lt_trans hV ht))
  have hvol : ∫ _t in Set.Ioc V (2 * V), c = V * c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
    have : 2 * V - V = V := by ring
    rw [this]
  rw [hvol] at h1
  have e1 : V * (2 * V) ^ (-s / 2 - 1) = 2 ^ (-s / 2 - 1) * V ^ (-s / 2) := by
    rw [Real.mul_rpow (by norm_num) hV.le]
    have : V ^ (-s / 2) = V * V ^ (-s / 2 - 1) := by
      have h := Real.rpow_add hV 1 (-s / 2 - 1)
      rw [Real.rpow_one] at h
      rw [← h]; congr 1; ring
    rw [this]; ring
  have e2 : (2 : ℝ) ^ (s / 2 + 1) * 2 ^ (-s / 2 - 1) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    have : s / 2 + 1 + (-s / 2 - 1) = 0 := by ring
    rw [this, Real.rpow_zero]
  have h3 := wbar_le_two_pow (p := p) hR hV (K := 2) (by norm_num)
  have h4 : 0 ≤ V ^ (-s / 2) := (Real.rpow_pos_of_pos hV _).le
  have h5 : V * c = 2 ^ (-s / 2 - 1) * (V ^ (-s / 2) * wbar p R (2 * V)) := by
    rw [hc, ← mul_assoc, e1]; ring
  calc V ^ (-s / 2) * wbar p R V ≤ V ^ (-s / 2) * (2 ^ p * wbar p R (2 * V)) :=
        mul_le_mul_of_nonneg_left h3 h4
    _ = 2 ^ (s / 2 + 1) * 2 ^ p * (V * c) := by
        rw [h5]
        have : (2 : ℝ) ^ (s / 2 + 1) * 2 ^ (-s / 2 - 1) = 1 := e2
        calc V ^ (-s / 2) * (2 ^ p * wbar p R (2 * V))
            = ((2 : ℝ) ^ (s / 2 + 1) * 2 ^ (-s / 2 - 1)) * 2 ^ p *
              (V ^ (-s / 2) * wbar p R (2 * V)) := by rw [this]; ring
          _ = _ := by ring
    _ ≤ 2 ^ (s / 2 + 1) * 2 ^ p * Jint s p R V := by
        gcongr
        exact h1.trans h2

/-- `s > 0`: `J(V) ≲ V^{-s/2} w̄(V)`. -/
theorem Jint_upper_pos (hs : 0 < s) (hp : 1 ≤ p) (hR : 0 < R) (hV : 0 < V) :
    Jint s p R V ≤ (2 / s + 1 / (s / 2 + p)) * (V ^ (-s / 2) * wbar p R V) := by
  have hI := integrableOn_Jint hs.le hp hR hV
  have hpos : 0 < V ^ (-s / 2) * wbar p R V :=
    mul_pos (Real.rpow_pos_of_pos hV _) (wbar_pos hR hV)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hA : 0 ≤ 2 / s := by positivity
  have hB : 0 ≤ 1 / (s / 2 + p) := by positivity
  rcases le_or_gt (R ^ 2) V with h | h
  · have hg : IntegrableOn (fun t : ℝ => (R ^ 2) ^ p * t ^ (-s / 2 - 1 - (p : ℝ))) (Set.Ioi V) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hV).const_mul _
    calc Jint s p R V ≤ ∫ t in Set.Ioi V, (R ^ 2) ^ p * t ^ (-s / 2 - 1 - (p : ℝ)) := by
          refine setIntegral_mono_on hI hg measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := lt_trans hV ht
          rw [← rpow_mul_pow_div ht0]
          exact mul_le_mul_of_nonneg_left (wbar_le_pow hR ht0) (Real.rpow_pos_of_pos ht0 _).le
      _ = (R ^ 2) ^ p * (-V ^ (-s / 2 - 1 - (p : ℝ) + 1) / (-s / 2 - 1 - (p : ℝ) + 1)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hV]
      _ = 1 / (s / 2 + p) * (V ^ (-s / 2) * wbar p R V) := by
          have e : -s / 2 - 1 - (p : ℝ) + 1 = -s / 2 - p := by ring
          rw [e, Real.rpow_sub hV, Real.rpow_natCast, wbar_eq_pow_of_ge h hV, div_pow]
          have h1 : V ^ p ≠ 0 := by positivity
          have h2 : s / 2 + p ≠ 0 := by positivity
          have h3 : -s / 2 - p ≠ 0 := by intro h; apply h2; linarith
          have hne : s + 2 * (p : ℝ) ≠ 0 := by positivity
          field_simp
          rw [show (-s - 2 * (p : ℝ)) = -(s + 2 * p) by ring, div_neg, neg_neg, div_self hne]
      _ ≤ (2 / s + 1 / (s / 2 + p)) * (V ^ (-s / 2) * wbar p R V) := by
          gcongr
          linarith
  · have hg : IntegrableOn (fun t : ℝ => t ^ (-s / 2 - 1)) (Set.Ioi V) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hV
    have hw : wbar p R V = 1 := wbar_eq_one_of_le hV h.le
    calc Jint s p R V ≤ ∫ t in Set.Ioi V, t ^ (-s / 2 - 1) := by
          refine setIntegral_mono_on hI hg measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := lt_trans hV ht
          calc t ^ (-s / 2 - 1) * wbar p R t ≤ t ^ (-s / 2 - 1) * 1 :=
                mul_le_mul_of_nonneg_left (wbar_le_one hR ht0) (Real.rpow_pos_of_pos ht0 _).le
            _ = _ := mul_one _
      _ = -V ^ (-s / 2 - 1 + 1) / (-s / 2 - 1 + 1) := integral_Ioi_rpow_of_lt (by linarith) hV
      _ = 2 / s * (V ^ (-s / 2) * wbar p R V) := by
          have e : -s / 2 - 1 + 1 = -s / 2 := by ring
          have h3 : -s / 2 ≠ 0 := by intro h; linarith
          rw [e, hw]
          field_simp
      _ ≤ (2 / s + 1 / (s / 2 + p)) * (V ^ (-s / 2) * wbar p R V) := by
          gcongr
          linarith

end

end UniformLSI.Lib.PosSplit
