module

public import Mathlib
public import UniformLSI.Lib.PosSplit.WBar
public import UniformLSI.Lib.PosSplit.UpperPoint
public import UniformLSI.Lib.PosSplit.JInt

/-!
# Integrals of the majorants

Integrals of `t^γ w̄(t)` over `(0, V]` and the resulting bound `∫_{(0,V]} F₁ ≲ V^{-s/2} w̄(V)`,
using `ε ≤ R²` through `(ε/V)^p ≤ w̄(V)`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.Port

noncomputable section

section wint

variable {p : ℕ} {R V : ℝ}

theorem rpow_mul_div_pow {t : ℝ} (ht : 0 < t) (γ c : ℝ) (p : ℕ) :
    t ^ γ * (c / t) ^ p = c ^ p * t ^ (γ - p) := by
  rw [div_pow, Real.rpow_sub ht, Real.rpow_natCast]
  have : t ^ p ≠ 0 := by positivity
  field_simp

theorem integrableOn_Ioc_rpow_wbar {γ : ℝ} (hγ : -1 < γ) (hR : 0 < R) (V : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ γ * wbar p R t) (Set.Ioc 0 V) := by
  refine (integrableOn_Ioc_rpow hγ V).mono' ?_ ?_
  · exact ((measurable_id.pow_const _).mul measurable_wbar).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos ht.1 _).le (wbar_nonneg hR ht.1))]
    calc t ^ γ * wbar p R t ≤ t ^ γ * 1 :=
          mul_le_mul_of_nonneg_left (wbar_le_one hR ht.1) (Real.rpow_pos_of_pos ht.1 _).le
      _ = t ^ γ := mul_one _

/-- `∫_{(0,V]} t^γ w̄ ≤ V^{γ+1}/(γ+1)` (use `w̄ ≤ 1`). -/
theorem integral_Ioc_rpow_wbar_le_one {γ : ℝ} (hγ : -1 < γ) (hR : 0 < R) (hV : 0 < V) :
    ∫ t in Set.Ioc 0 V, t ^ γ * wbar p R t ≤ V ^ (γ + 1) / (γ + 1) := by
  rw [← integral_Ioc_rpow hγ hV]
  refine setIntegral_mono_on (integrableOn_Ioc_rpow_wbar hγ hR V) (integrableOn_Ioc_rpow hγ V)
    measurableSet_Ioc fun t ht => ?_
  calc t ^ γ * wbar p R t ≤ t ^ γ * 1 :=
        mul_le_mul_of_nonneg_left (wbar_le_one hR ht.1) (Real.rpow_pos_of_pos ht.1 _).le
    _ = t ^ γ := mul_one _

/-- `∫_{(0,V]} t^γ w̄ ≤ w̄(V) V^p ∫ t^{γ-p}`. -/
theorem integral_Ioc_rpow_wbar_le_pow {γ : ℝ} (hγ : -1 < γ) (hγp : -1 < γ - p) (hR : 0 < R)
    (hV : 0 < V) :
    ∫ t in Set.Ioc 0 V, t ^ γ * wbar p R t ≤
      wbar p R V * V ^ p * (V ^ (γ - p + 1) / (γ - p + 1)) := by
  have key : ∫ t in Set.Ioc 0 V, (wbar p R V * V ^ p) * t ^ (γ - p) =
      wbar p R V * V ^ p * (V ^ (γ - p + 1) / (γ - p + 1)) := by
    rw [integral_const_mul, integral_Ioc_rpow hγp hV]
  rw [← key]
  refine setIntegral_mono_on (integrableOn_Ioc_rpow_wbar hγ hR V)
    ((integrableOn_Ioc_rpow hγp V).const_mul _) measurableSet_Ioc fun t ht => ?_
  have ht0 : 0 < t := ht.1
  calc t ^ γ * wbar p R t ≤ t ^ γ * ((V / t) ^ p * wbar p R V) :=
        mul_le_mul_of_nonneg_left (wbar_le_mul hR ht0 ht.2) (Real.rpow_pos_of_pos ht0 _).le
    _ = wbar p R V * V ^ p * t ^ (γ - p) := by
        rw [← mul_assoc, rpow_mul_div_pow ht0]; ring

end wint

section F1

variable {d : ℕ} {s : ℝ} {p : ℕ} {R V : ℝ} {ε : ℝ≥0}

/-- the first majorant. -/
def F1 (d : ℕ) (s : ℝ) (p : ℕ) (R V : ℝ) (ε : ℝ≥0) (t : ℝ) : ℝ :=
  (CBconst d p * 2 ^ ((p : ℝ) + d / 2)) * V ^ (-(((p + d : ℕ)) : ℝ)) *
    (t ^ (((d : ℝ) - s) / 2 - 1 + ((p : ℝ) + d / 2)) * wbar p R t +
      (ε : ℝ) ^ ((p : ℝ) + d / 2) * (t ^ (((d : ℝ) - s) / 2 - 1) * wbar p R t))

theorem integrableOn_F1 (hsd : s < d) (hR : 0 < R) (V : ℝ) :
    IntegrableOn (F1 d s p R V ε) (Set.Ioc 0 V) := by
  have h1 : -1 < ((d : ℝ) - s) / 2 - 1 := by linarith
  have h2 : -1 < ((d : ℝ) - s) / 2 - 1 + ((p : ℝ) + d / 2) := by
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  unfold F1
  exact (((integrableOn_Ioc_rpow_wbar h2 hR V).add
    ((integrableOn_Ioc_rpow_wbar h1 hR V).const_mul _))).const_mul _

theorem integral_F1_le (hsd : s < d) (hs : 0 ≤ s) (hR : 0 < R) (hV : 0 < V)
    (hεR : (ε : ℝ) ≤ R ^ 2) (hεV : (ε : ℝ) ≤ V) :
    ∫ t in Set.Ioc 0 V, F1 d s p R V ε t ≤
      (CBconst d p * 2 ^ ((p : ℝ) + d / 2)) *
        (1 / (((d : ℝ) - s) / 2 - 1 + ((p : ℝ) + d / 2) - p + 1) + 1 / (((d : ℝ) - s) / 2)) *
        (V ^ (-s / 2) * wbar p R V) := by
  set β : ℝ := ((d : ℝ) - s) / 2 - 1 with hβ
  set aa : ℝ := (p : ℝ) + d / 2 with haa
  set m : ℝ := ((p + d : ℕ) : ℝ) with hm
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ1 : -1 < β := by rw [hβ]; linarith
  have hβ2 : -1 < β + aa := by rw [haa]; linarith
  have hβ3 : -1 < β + aa - p := by rw [haa, hβ]; linarith
  have hD1 : 0 < β + aa - p + 1 := by linarith
  have hD2 : 0 < β + 1 := by linarith
  have hA0 : 0 ≤ CBconst d p * 2 ^ aa := mul_nonneg (CBconst_pos d p).le (by positivity)
  have hVm : 0 < V ^ (-m) := Real.rpow_pos_of_pos hV _
  have hint1 := integrableOn_Ioc_rpow_wbar (p := p) hβ2 hR V
  have hint2 := integrableOn_Ioc_rpow_wbar (p := p) hβ1 hR V
  have hI1 := integral_Ioc_rpow_wbar_le_pow (p := p) hβ2 hβ3 hR hV
  have hI2 := integral_Ioc_rpow_wbar_le_one (p := p) hβ1 hR hV
  have hε0 : (0 : ℝ) ≤ ε := ε.2
  have hεaa : 0 ≤ (ε : ℝ) ^ aa := Real.rpow_nonneg hε0 _
  unfold F1
  rw [integral_const_mul, integral_add hint1 (hint2.const_mul _), integral_const_mul]
  have hE1 : V ^ (-m) * (V ^ p * V ^ (β + aa - p + 1)) = V ^ (-s / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hV, ← Real.rpow_add hV]
    congr 1
    rw [hm, haa, hβ]; push_cast; ring
  have hE2 : V ^ (-m) * V ^ (β + 1) = V ^ (-s / 2) / V ^ aa := by
    rw [← Real.rpow_add hV, ← Real.rpow_sub hV]
    congr 1
    rw [hm, haa, hβ]; push_cast; ring
  have hwb := wbar_nonneg (p := p) hR hV
  have hratio : (ε / V) ^ aa ≤ wbar p R V := by
    have hq0 : 0 ≤ (ε : ℝ) / V := by positivity
    have hq1 : (ε : ℝ) / V ≤ 1 := by rw [div_le_one hV]; exact hεV
    have := Real.rpow_le_rpow_of_exponent_ge' hq0 hq1 hp0 (by rw [haa]; linarith : (p : ℝ) ≤ aa)
    rw [Real.rpow_natCast] at this
    exact this.trans (pow_div_le_wbar hV hε0 hεR hεV)
  have hmain : V ^ (-m) * ((ε : ℝ) ^ aa * (V ^ (β + 1) / (β + 1))) ≤
      V ^ (-s / 2) * wbar p R V / (β + 1) := by
    have e : V ^ (-m) * ((ε : ℝ) ^ aa * (V ^ (β + 1) / (β + 1))) =
        V ^ (-s / 2) * (ε / V) ^ aa / (β + 1) := by
      rw [Real.div_rpow hε0 hV.le]
      calc V ^ (-m) * ((ε : ℝ) ^ aa * (V ^ (β + 1) / (β + 1)))
          = (ε : ℝ) ^ aa * (V ^ (-m) * V ^ (β + 1)) / (β + 1) := by ring
        _ = (ε : ℝ) ^ aa * (V ^ (-s / 2) / V ^ aa) / (β + 1) := by rw [hE2]
        _ = _ := by ring
    rw [e]
    gcongr
  have hβ1' : ((d : ℝ) - s) / 2 = β + 1 := by rw [hβ]; ring
  rw [hβ1']
  calc CBconst d p * 2 ^ aa * V ^ (-m) *
        ((∫ t in Set.Ioc 0 V, t ^ (β + aa) * wbar p R t) +
          (ε : ℝ) ^ aa * ∫ t in Set.Ioc 0 V, t ^ β * wbar p R t)
      ≤ CBconst d p * 2 ^ aa * V ^ (-m) *
        (wbar p R V * V ^ p * (V ^ (β + aa - p + 1) / (β + aa - p + 1)) +
          (ε : ℝ) ^ aa * (V ^ (β + 1) / (β + 1))) := by
        gcongr
    _ = CBconst d p * 2 ^ aa * ((V ^ (-m) * (V ^ p * V ^ (β + aa - p + 1))) * wbar p R V /
          (β + aa - p + 1) + V ^ (-m) * ((ε : ℝ) ^ aa * (V ^ (β + 1) / (β + 1)))) := by ring
    _ ≤ CBconst d p * 2 ^ aa * (V ^ (-s / 2) * wbar p R V / (β + aa - p + 1) +
          V ^ (-s / 2) * wbar p R V / (β + 1)) := by
        rw [hE1]
        gcongr
    _ = _ := by ring

end F1

end

end UniformLSI.Lib.PosSplit
