module

public import Mathlib
public import UniformLSI.Lib.PosSplit.Gauss
public import UniformLSI.Lib.PosSplit.WBar
public import UniformLSI.Lib.PosSplit.ShortBasic

/-!
# Pointwise majorants for the short-kernel integrand

For `f(t) = t^β w_R(t) p_{t+ε}(x)` with `V = r² + ε`, `ε ≤ R²`, `R ≤ 1/16`:

* `t ≤ min(1, V)`: `f ≤ F₁(t) = A₁ V^{-m} (t^{β+a} w̄(t) + ε^a t^β w̄(t))`;
* `V < t ≤ 1`: `f ≤ F₂(t) = C t^{-s/2-1} w̄(t)`;
* `1 < t`: `f ≤ F₃(t) = (1 + T) (R²)^p t^{β-p}`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.Port

noncomputable section

variable {d : ℕ}

/-- polynomial-in-`τ/V` Gaussian bound. -/
theorem hk_poly {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ ≤ 2) (x : Torus d) {ε V : ℝ}
    (hετ : ε ≤ τ) (hV : V = torusDist x ^ 2 + ε) (hVpos : 0 < V) (m : ℕ) :
    hk d τ x ≤ gaussC d * (Real.exp 1 * m.factorial * 8 ^ m) *
      (τ ^ (-((d : ℝ) / 2)) * (τ / V) ^ m) := by
  have h1 := hk_upper hτ hτ2 x
  set x0 : ℝ := torusDist x ^ 2 / (8 * τ) with hx0
  have hx00 : 0 ≤ x0 := by positivity
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h2 := Real.pow_div_factorial_le_exp (1 + x0) (by linarith) m
  have hVle : V / (8 * τ) ≤ 1 + x0 := by
    have e : 1 + x0 = (8 * τ + torusDist x ^ 2) / (8 * τ) := by
      rw [hx0]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by rw [hV]; linarith) (by positivity)
  have hq : 0 < (V / (8 * τ)) ^ m := by positivity
  have h3 : (V / (8 * τ)) ^ m ≤ m.factorial * Real.exp 1 * Real.exp x0 := by
    have h4 : (V / (8 * τ)) ^ m ≤ (1 + x0) ^ m := pow_le_pow_left₀ (by positivity) hVle m
    have h5 : (1 + x0) ^ m ≤ m.factorial * Real.exp (1 + x0) := by
      rwa [div_le_iff₀ hfac, mul_comm] at h2
    rw [Real.exp_add] at h5
    linarith
  have h6 : Real.exp (-x0) ≤ Real.exp 1 * m.factorial / (V / (8 * τ)) ^ m := by
    rw [le_div_iff₀ hq]
    calc Real.exp (-x0) * (V / (8 * τ)) ^ m
        ≤ Real.exp (-x0) * (m.factorial * Real.exp 1 * Real.exp x0) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp 1 * m.factorial := by
          have : Real.exp (-x0) * Real.exp x0 = 1 := by rw [← Real.exp_add]; simp
          calc Real.exp (-x0) * (m.factorial * Real.exp 1 * Real.exp x0)
              = (Real.exp (-x0) * Real.exp x0) * (m.factorial * Real.exp 1) := by ring
            _ = _ := by rw [this]; ring
  have h7 : Real.exp 1 * m.factorial / (V / (8 * τ)) ^ m =
      Real.exp 1 * m.factorial * 8 ^ m * (τ / V) ^ m := by
    rw [div_pow, div_pow, mul_pow]
    have : V ^ m ≠ 0 := by positivity
    have : τ ^ m ≠ 0 := by positivity
    field_simp
  rw [h7] at h6
  have hpos : 0 ≤ gaussC d * τ ^ (-((d : ℝ) / 2)) :=
    mul_nonneg (gaussC_pos d).le (Real.rpow_pos_of_pos hτ _).le
  calc hk d τ x ≤ gaussC d * τ ^ (-((d : ℝ) / 2)) * Real.exp (-x0) := h1
    _ ≤ gaussC d * τ ^ (-((d : ℝ) / 2)) * (Real.exp 1 * m.factorial * 8 ^ m * (τ / V) ^ m) :=
        mul_le_mul_of_nonneg_left h6 hpos
    _ = _ := by ring

/-- the constant `C_B` of the polynomial Gaussian bound. -/
def CBconst (d p : ℕ) : ℝ := gaussC d * (Real.exp 1 * (p + d).factorial * 8 ^ (p + d))

theorem CBconst_pos (d p : ℕ) : 0 < CBconst d p := by
  unfold CBconst
  have := gaussC_pos d
  positivity

section pointwise

variable {s : ℝ} {p : ℕ} {R : ℝ} {ε : ℝ≥0} {x : Torus d}

theorem rpow_two_max_le {t e : ℝ} (ht : 0 < t) (he : 0 ≤ e) {a : ℝ} (ha : 0 ≤ a) :
    (t + e) ^ a ≤ 2 ^ a * (t ^ a + e ^ a) := by
  have h1 : t + e ≤ 2 * max t e := by
    rcases le_total t e with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (t + e) ^ a ≤ (2 * max t e) ^ a := Real.rpow_le_rpow (by positivity) h1 ha
    _ = 2 ^ a * max t e ^ a := Real.mul_rpow (by norm_num) (le_max_of_le_left ht.le)
    _ ≤ 2 ^ a * (t ^ a + e ^ a) := by
        gcongr
        rcases le_total t e with h | h
        · rw [max_eq_right h]
          have := Real.rpow_nonneg ht.le a
          linarith
        · rw [max_eq_left h]
          have := Real.rpow_nonneg he a
          linarith

theorem integrand_le_F1 (hR : 0 < R) {V : ℝ} (hV : V = torusDist x ^ 2 + ε) (hVpos : 0 < V)
    {t : ℝ} (ht : 0 < t) (ht1 : t + ε ≤ 2) :
    shortIntegrand d s p R ε x t ≤
      (CBconst d p * 2 ^ ((p : ℝ) + d / 2)) * V ^ (-(((p + d : ℕ)) : ℝ)) *
        (t ^ (((d : ℝ) - s) / 2 - 1 + ((p : ℝ) + d / 2)) * wbar p R t +
          (ε : ℝ) ^ ((p : ℝ) + d / 2) * (t ^ (((d : ℝ) - s) / 2 - 1) * wbar p R t)) := by
  have hε0 : (0 : ℝ) ≤ ε := ε.2
  have hτ : 0 < t + ε := by positivity
  have hkb := hk_poly hτ ht1 x (ε := ε) (V := V) (by linarith) hV hVpos (p + d)
  have hkpos : 0 ≤ hk d (t + ε) x := (hk_pos hτ x).le
  set aa : ℝ := (p : ℝ) + d / 2 with haa
  have haa0 : 0 ≤ aa := by positivity
  have e1 : (t + ε) ^ (-((d : ℝ) / 2)) * ((t + ε) / V) ^ (p + d) =
      (t + ε) ^ aa * V ^ (-(((p + d : ℕ)) : ℝ)) := by
    have h2 : (t + ε) ^ aa = (t + ε) ^ (-((d : ℝ) / 2)) * (t + ε) ^ (((p + d : ℕ)) : ℝ) := by
      rw [← Real.rpow_add hτ]; congr 1; rw [haa]; push_cast; ring
    rw [h2, Real.rpow_natCast, div_pow, Real.rpow_neg hVpos.le, Real.rpow_natCast]
    ring
  have e2 := rpow_two_max_le ht hε0 haa0
  have hVm : 0 ≤ V ^ (-(((p + d : ℕ)) : ℝ)) := (Real.rpow_pos_of_pos hVpos _).le
  have hCB := CBconst_pos d p
  have hw := wR_le_wbar (p := p) hR ht
  have hwb := wbar_nonneg (p := p) hR ht
  have htβ : 0 ≤ t ^ (((d : ℝ) - s) / 2 - 1) := (Real.rpow_pos_of_pos ht _).le
  have hrewr : t ^ (((d : ℝ) - s) / 2 - 1 + aa) = t ^ (((d : ℝ) - s) / 2 - 1) * t ^ aa :=
    Real.rpow_add ht _ _
  unfold shortIntegrand
  calc t ^ (((d : ℝ) - s) / 2 - 1) * wR p R t * hk d (t + ε) x
      ≤ t ^ (((d : ℝ) - s) / 2 - 1) * wbar p R t *
          (CBconst d p * ((t + ε) ^ (-((d : ℝ) / 2)) * ((t + ε) / V) ^ (p + d))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hw htβ) ?_ hkpos (mul_nonneg htβ hwb)
        exact hkb
    _ = t ^ (((d : ℝ) - s) / 2 - 1) * wbar p R t * (CBconst d p * ((t + ε) ^ aa *
          V ^ (-(((p + d : ℕ)) : ℝ)))) := by rw [e1]
    _ ≤ t ^ (((d : ℝ) - s) / 2 - 1) * wbar p R t * (CBconst d p *
          (2 ^ aa * (t ^ aa + (ε : ℝ) ^ aa) * V ^ (-(((p + d : ℕ)) : ℝ)))) := by
        gcongr
    _ = _ := by rw [hrewr]; ring

theorem integrand_le_F2 (hR : 0 < R) {t : ℝ} (ht : 0 < t) (ht1 : t + ε ≤ 2) :
    shortIntegrand d s p R ε x t ≤ gaussC d * (t ^ (-s / 2 - 1) * wbar p R t) := by
  have hε0 : (0 : ℝ) ≤ ε := ε.2
  have hτ : 0 < t + ε := by positivity
  have hup := hk_upper hτ ht1 x
  have hexp : Real.exp (-(torusDist x ^ 2 / (8 * (t + ε)))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ torusDist x ^ 2 / (8 * (t + ε)) := by positivity
    linarith
  have hg := gaussC_pos d
  have hτd : (t + ε) ^ (-((d : ℝ) / 2)) ≤ t ^ (-((d : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos ht (by linarith) (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
  have hkb : hk d (t + ε) x ≤ gaussC d * t ^ (-((d : ℝ) / 2)) := by
    calc hk d (t + ε) x ≤ gaussC d * (t + ε) ^ (-((d : ℝ) / 2)) *
          Real.exp (-(torusDist x ^ 2 / (8 * (t + ε)))) := hup
      _ ≤ gaussC d * (t + ε) ^ (-((d : ℝ) / 2)) * 1 :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hg.le (Real.rpow_pos_of_pos hτ _).le)
      _ ≤ gaussC d * t ^ (-((d : ℝ) / 2)) := by rw [mul_one]; gcongr
  have hkpos : 0 ≤ hk d (t + ε) x := (hk_pos hτ x).le
  have htβ : 0 ≤ t ^ (((d : ℝ) - s) / 2 - 1) := (Real.rpow_pos_of_pos ht _).le
  have hw := wR_le_wbar (p := p) hR ht
  have hwb := wbar_nonneg (p := p) hR ht
  have hexpo : t ^ (-s / 2 - 1) = t ^ (((d : ℝ) - s) / 2 - 1) * t ^ (-((d : ℝ) / 2)) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  unfold shortIntegrand
  calc t ^ (((d : ℝ) - s) / 2 - 1) * wR p R t * hk d (t + ε) x
      ≤ t ^ (((d : ℝ) - s) / 2 - 1) * wbar p R t * (gaussC d * t ^ (-((d : ℝ) / 2))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw htβ) hkb hkpos (mul_nonneg htβ hwb)
    _ = _ := by rw [hexpo]; ring

theorem integrand_le_F3 (hR : 0 < R) {t : ℝ} (ht : 1 < t) :
    shortIntegrand d s p R ε x t ≤
      (1 + ∑' k, tailCoeff (d := d) 1 k) * ((R ^ 2) ^ p * t ^ (((d : ℝ) - s) / 2 - 1 - p)) := by
  have hε0 : (0 : ℝ) ≤ ε := ε.2
  have ht0 : 0 < t := by linarith
  have hτ : 0 < t + ε := by positivity
  have hkb := hk_le_large (d := d) (by linarith : 1 ≤ t + ε) x
  have hkpos : 0 ≤ hk d (t + ε) x := (hk_pos hτ x).le
  have htβ : 0 ≤ t ^ (((d : ℝ) - s) / 2 - 1) := (Real.rpow_pos_of_pos ht0 _).le
  have hw := wR_le_pow (p := p) (R := R) ht0
  have hwn := wR_nonneg (p := p) (R := R) ht0
  unfold shortIntegrand
  calc t ^ (((d : ℝ) - s) / 2 - 1) * wR p R t * hk d (t + ε) x
      ≤ t ^ (((d : ℝ) - s) / 2 - 1) * (R ^ 2 / t) ^ p * (1 + ∑' k, tailCoeff (d := d) 1 k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw htβ) hkb hkpos
          (mul_nonneg htβ (by positivity))
    _ = _ := by rw [rpow_mul_pow_div ht0]; ring

end pointwise

end

end UniformLSI.Lib.PosSplit
