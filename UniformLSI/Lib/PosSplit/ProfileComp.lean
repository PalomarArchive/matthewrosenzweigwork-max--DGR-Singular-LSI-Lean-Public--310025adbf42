module

public import Mathlib
public import UniformLSI.Lib.PosSplit.ShortLower

/-!
# Comparison of `J(V)` with the profile and of the time integral with `J(V)`
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.Port

noncomputable section

variable {d : ℕ} {s : ℝ} {p : ℕ} {R V : ℝ} {ε : ℝ≥0} {x : Torus d}

theorem sqrt_div_pow (hV : 0 < V) (p : ℕ) :
    (R / Real.sqrt V) ^ (2 * p) = (R ^ 2 / V) ^ p := by
  rw [pow_mul, div_pow, Real.sq_sqrt hV.le]

theorem min_one_pow {y : ℝ} (hy : 0 ≤ y) (p : ℕ) : min 1 (y ^ p) = (min 1 y) ^ p := by
  rcases le_total 1 y with h | h
  · rw [min_eq_left h, one_pow, min_eq_left (one_le_pow₀ h)]
  · rw [min_eq_right h, min_eq_right (pow_le_one₀ hy h)]

theorem profile_pos_eq (hs : 0 < s) (hR : 0 < R) (hV : 0 < V) :
    profile s p R (Real.sqrt V) = V ^ (-s / 2) * wbar p R V := by
  unfold profile wbar
  simp only [hs, ↓reduceIte]
  rw [sqrt_div_pow hV, min_one_pow (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hV.le]
  congr 2
  ring

theorem profile_zero_eq (hs : ¬ 0 < s) (hV : 0 < V) :
    profile s p R (Real.sqrt V) = Real.log (1 + (R ^ 2 / V) ^ p) := by
  unfold profile
  simp only [hs, ↓reduceIte]
  rw [sqrt_div_pow hV]

/-- `J(V) ≍ Φ(√V)`. -/
theorem Jint_comp_profile (hs : 0 ≤ s) (hp1 : 1 ≤ p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (R V : ℝ), 0 < R → 0 < V →
      c * profile s p R (Real.sqrt V) ≤ Jint s p R V ∧
        Jint s p R V ≤ C * profile s p R (Real.sqrt V) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  rcases hs.lt_or_eq with hs' | hs'
  · refine ⟨1 / (2 ^ (s / 2 + 1) * 2 ^ p), 2 / s + 1 / (s / 2 + p), by positivity,
      by positivity, fun R V hR hV => ⟨?_, ?_⟩⟩
    · rw [profile_pos_eq hs' hR hV]
      have h := Jint_lower_window (p := p) hs hp1 hR hV
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    · rw [profile_pos_eq hs' hR hV]
      exact Jint_upper_pos hs' hp1 hR hV
  · subst hs'
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨1 / (2 * 2 ^ p + p), 1 / p * (1 + 1 / Real.log 2), by positivity,
      by positivity, fun R V hR hV => ⟨?_, ?_⟩⟩
    · rw [profile_zero_eq (by norm_num) hV]
      have h := Jint_zero_lower hp1 hR hV
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    · rw [profile_zero_eq (by norm_num) hV]
      exact Jint_zero_upper hp1 hR hV

/-- `R^{2p} ≲ V^{-s/2} w̄(V)` on the torus (`V ≤ d/4 + 1`). -/
theorem pow_le_X (hs : 0 ≤ s) (hR : 0 < R) (hR16 : R ≤ 1 / 16) (hV : 0 < V)
    (hVmax : V ≤ (d : ℝ) / 4 + 1) :
    (R ^ 2) ^ p ≤ ((d : ℝ) / 4 + 1) ^ ((p : ℝ) + s / 2) * (V ^ (-s / 2) * wbar p R V) := by
  set M : ℝ := (d : ℝ) / 4 + 1 with hM
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  have hM0 : 0 < M := by linarith
  have hR2 : R ^ 2 ≤ 1 := by nlinarith
  have hR2M : R ^ 2 ≤ M := by linarith
  have h1 : R ^ 2 / M ≤ min 1 (R ^ 2 / V) := by
    refine le_min ?_ ?_
    · rw [div_le_one hM0]; exact hR2M
    · exact div_le_div_of_nonneg_left (by positivity) hV hVmax
  have h2 : (R ^ 2 / M) ^ p ≤ wbar p R V := pow_le_pow_left₀ (by positivity) h1 p
  have h3 : M ^ (-s / 2) ≤ V ^ (-s / 2) := by
    refine Real.rpow_le_rpow_of_nonpos hV hVmax (by linarith)
  have h4 : (R ^ 2) ^ p = M ^ p * (R ^ 2 / M) ^ p := by
    rw [← mul_pow]; congr 1; field_simp
  have h5 : M ^ ((p : ℝ) + s / 2) * M ^ (-s / 2) = M ^ p := by
    rw [← Real.rpow_add hM0, ← Real.rpow_natCast]; congr 1; ring
  have hX : 0 ≤ V ^ (-s / 2) := (Real.rpow_pos_of_pos hV _).le
  have hMp : 0 ≤ M ^ ((p : ℝ) + s / 2) := by positivity
  calc (R ^ 2) ^ p = M ^ p * (R ^ 2 / M) ^ p := h4
    _ = M ^ ((p : ℝ) + s / 2) * (M ^ (-s / 2) * (R ^ 2 / M) ^ p) := by rw [← h5]; ring
    _ ≤ M ^ ((p : ℝ) + s / 2) * (V ^ (-s / 2) * wbar p R V) := by
        gcongr

/-- the time integral is comparable to `J(V)`, uniformly. -/
theorem integral_comp (hs : 0 ≤ s) (hsd : s < d) (hp : ((d : ℝ) - s) / 2 < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (R : ℝ) (ε : ℝ≥0) (x : Torus d), 0 < R → R ≤ 1 / 16 →
      (ε : ℝ) ≤ R ^ 2 → 0 < torusDist x ^ 2 + ε →
      c * Jint s p R (torusDist x ^ 2 + ε) ≤ ∫ t in Set.Ioi 0, shortIntegrand d s p R ε x t ∧
        ∫ t in Set.Ioi 0, shortIntegrand d s p R ε x t ≤ C * Jint s p R (torusDist x ^ 2 + ε) := by
  have hp0 : (0 : ℝ) < p := lt_trans (by linarith) hp
  have hp1 : 1 ≤ p := by exact_mod_cast hp0
  obtain ⟨c₁, hc₁, hlow⟩ := short_lower (d := d) (p := p) hs hsd hp
  obtain ⟨C₂, hC₂, hup⟩ := short_upper (d := d) (p := p) hs hsd hp
  set K₁ : ℝ := 2 ^ (s / 2 + 1) * 2 ^ p with hK₁
  set K₂ : ℝ := ((d : ℝ) / 4 + 1) ^ ((p : ℝ) + s / 2) with hK₂
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by
    have : (0 : ℝ) < (d : ℝ) / 4 + 1 := by have := Nat.cast_nonneg (α := ℝ) d; linarith
    positivity
  refine ⟨c₁, C₂ * (K₁ + 1 + K₂ * K₁), hc₁, by positivity, ?_⟩
  intro R ε x hR hR16 hεR hVpos
  set V : ℝ := torusDist x ^ 2 + ε with hV
  have h2 : (ε : ℝ) ≤ 1 := by
    have : R ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ hR.le hR16 2
    nlinarith
  refine ⟨hlow R ε x hR h2 hεR hVpos, ?_⟩
  obtain ⟨-, hu⟩ := hup R ε x hR h2 hεR hVpos
  have hVmax : V ≤ (d : ℝ) / 4 + 1 := by
    have h1 := torusDist_sq_le x
    rw [hV]; linarith
  have hX := Jint_lower_window (s := s) (p := p) hs hp1 hR hVpos
  have hP := pow_le_X (d := d) (s := s) (p := p) hs hR hR16 hVpos hVmax
  have hJ := Jint_nonneg (s := s) (p := p) hR hVpos
  have hXn : 0 ≤ V ^ (-s / 2) * wbar p R V :=
    mul_nonneg (Real.rpow_pos_of_pos hVpos _).le (wbar_nonneg hR hVpos)
  have hR2 : 0 ≤ (R ^ 2) ^ p := by positivity
  calc ∫ t in Set.Ioi 0, shortIntegrand d s p R ε x t
      ≤ C₂ * (V ^ (-s / 2) * wbar p R V + Jint s p R V + (R ^ 2) ^ p) := hu
    _ ≤ C₂ * (K₁ * Jint s p R V + Jint s p R V + K₂ * (K₁ * Jint s p R V)) := by
        gcongr
        calc (R ^ 2) ^ p ≤ K₂ * (V ^ (-s / 2) * wbar p R V) := hP
          _ ≤ K₂ * (K₁ * Jint s p R V) := by gcongr
    _ = _ := by ring

end

end UniformLSI.Lib.PosSplit
