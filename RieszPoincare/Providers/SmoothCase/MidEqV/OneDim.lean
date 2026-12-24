module

public import RieszPoincare.Providers.SmoothCase.Middle.Smooth

@[expose] public section

set_option autoImplicit false

/-!
# One-dimensional profiles for the construction of the field of `eq:V`

INTERNAL PROVIDER LEMMAS (no frozen counterpart), for `eq:V` (source §2.5, L989–L1016).

**Route deviation.** The source builds `V = ∇Δ^{-1}(ψ_Q - c_ψ r^d)` from the torus Green function
(`eq:middle#torus-green-bounds`).  We build instead an explicit multiscale solution of
`div V = ψ_Q - ∫ψ_Q` from one-dimensional periodic profiles; it has the same bounds
`|V| ≤ C R_x χ`, `|∇V| ≤ C χ` (proved in `MidEqV/Bounds.lean`).

For each level `i` we use the 1-periodic profile `f_i(t) = φ(sin²(πt)/sin²(π/2^{i+1}))` (the
one-dimensional factor of `ψ_Q`, `fP`), its mass `m_i = ∫_0^1 f_i` (`mP`), the normalized profile
`a_i = f_i/m_i` (`aP`, `∫_0^1 a_i = 1`, `a_0 = 1`), and the periodic antiderivative
`A_i(t) = ∫_{-1/2}^t (a_{i+1} - a_i)` (`AP`).  All of them vanish (with their derivatives) where
`‖t‖_{𝕋} > 3/2^{i+1}`, and `|a_i| ≤ 2^i`, `|a_i'| ≤ 4πB 4^i`, `|A_i| ≤ 1`, `|A_i'| ≤ 2^{i+1}`.
-/

open Real MeasureTheory Set Filter
open scoped ContDiff Topology

namespace RieszPoincare.Providers.SmoothCase.MidEqV

open RieszPoincare.Providers.SmoothCase.Middle

/-! ### The scale `sin(π/2^{i+1})` -/

/-- `s_i = sin(π/2^{i+1})`. -/
noncomputable def sw (i : ℕ) : ℝ := Real.sin (π / 2 ^ (i + 1))

lemma sw_pos (i : ℕ) : 0 < sw i := sin_half_cell_pos i

lemma sw_le (i : ℕ) : sw i ≤ π / 2 ^ (i + 1) := Real.sin_le (by positivity)

lemma two_le_two_pow_succ (i : ℕ) : (2 : ℝ) ≤ 2 ^ (i + 1) := by
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

lemma sw_ge (i : ℕ) : 1 / 2 ^ i ≤ sw i := by
  have hle : π / 2 ^ (i + 1) ≤ π / 2 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) (two_le_two_pow_succ i)
  have h := Real.mul_le_sin (x := π / 2 ^ (i + 1)) (by positivity) hle
  unfold sw
  calc 1 / 2 ^ i = 2 / π * (π / 2 ^ (i + 1)) := by
        rw [pow_succ]; field_simp
    _ ≤ _ := h

lemma one_le_two_pow_mul_sw (i : ℕ) : 1 ≤ 2 ^ i * sw i := by
  have h := sw_ge i
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  rw [div_le_iff₀ h2] at h
  linarith

/-! ### The profile `f_i` -/

/-- `f_i(t) = φ(sin²(πt)/sin²(π/2^{i+1}))`. -/
noncomputable def fP (i : ℕ) (t : ℝ) : ℝ := bumpProfile (Real.sin (π * t) ^ 2 / sw i ^ 2)

lemma fP_periodic (i : ℕ) : Function.Periodic (fP i) 1 := by
  intro t
  simp only [fP, mul_add, mul_one, Real.sin_add_pi, neg_sq]

lemma contDiff_fP (i : ℕ) : ContDiff ℝ ∞ (fP i) :=
  contDiff_bumpProfile.comp
    (((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2).div_const _)

lemma continuous_fP (i : ℕ) : Continuous (fP i) := (contDiff_fP i).continuous

lemma fP_nonneg (i : ℕ) (t : ℝ) : 0 ≤ fP i t := bumpProfile_nonneg _

lemma fP_le_one (i : ℕ) (t : ℝ) : fP i t ≤ 1 := bumpProfile_le_one _

lemma sin_sq_pi_abs (t : ℝ) : Real.sin (π * t) ^ 2 = Real.sin (π * |t|) ^ 2 := by
  rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  rw [mul_neg, Real.sin_neg, neg_sq]

lemma fP_eq_one (i : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 2 ^ (i + 1)) : fP i t = 1 := by
  apply bumpProfile_eq_one
  have hs := sw_pos i
  have hq2 : (1 : ℝ) / 2 ^ (i + 1) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (two_le_two_pow_succ i)
  have ha := abs_nonneg t
  have h0 : 0 ≤ Real.sin (π * |t|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
  have h2 : Real.sin (π * |t|) ≤ sw i := by
    unfold sw
    apply Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos])
    · exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) (two_le_two_pow_succ i)
    · calc π * |t| ≤ π * (1 / 2 ^ (i + 1)) := by gcongr
        _ = π / 2 ^ (i + 1) := by ring
  have h3 : Real.sin (π * t) ^ 2 ≤ sw i ^ 2 := by
    rw [sin_sq_pi_abs]; exact pow_le_pow_left₀ h0 h2 2
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact (div_le_one (by positivity)).2 h3

lemma norm_coe_le_half (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ 1 / 2 := by
  have := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := (t : UnitAddCircle)) one_ne_zero
  simpa using this

lemma fP_eq_zero (i : ℕ) {t : ℝ} (ht : 3 / 2 ^ (i + 1) ≤ ‖(t : UnitAddCircle)‖) :
    fP i t = 0 := by
  apply bumpProfile_eq_zero
  set n := ‖(t : UnitAddCircle)‖ with hn
  have hn2 : n ≤ 1 / 2 := norm_coe_le_half t
  have hn0 : 0 ≤ n := norm_nonneg _
  have hq : (0 : ℝ) < 2 ^ (i + 1) := by positivity
  have hsin : 2 * n ≤ Real.sin (π * n) := by
    have := Real.mul_le_sin (x := π * n) (by positivity) (by nlinarith [pi_pos])
    calc 2 * n = 2 / π * (π * n) := by field_simp
      _ ≤ _ := this
  have hsw := sw_le i
  have hswp := sw_pos i
  have hpi : π < 3.15 := pi_lt_d2
  rw [← sin_sq_pi_norm_coe t, ← hn]
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)), le_div_iff₀ (by positivity)]
  have h6 : 6 / 2 ^ (i + 1) ≤ Real.sin (π * n) := by
    have : (6 : ℝ) / 2 ^ (i + 1) = 2 * (3 / 2 ^ (i + 1)) := by ring
    rw [this]; linarith
  have h6' : (0 : ℝ) ≤ 6 / 2 ^ (i + 1) := by positivity
  calc 2 * sw i ^ 2 ≤ 2 * (π / 2 ^ (i + 1)) ^ 2 := by gcongr
    _ ≤ (6 / 2 ^ (i + 1)) ^ 2 := by
        rw [div_pow, div_pow, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [pi_pos]
    _ ≤ Real.sin (π * n) ^ 2 := pow_le_pow_left₀ h6' h6 2

lemma fP_zero_of_abs (i : ℕ) {t : ℝ} (h1 : |t| ≤ 1 / 2) (h2 : 3 / 2 ^ (i + 1) ≤ |t|) :
    fP i t = 0 := by
  apply fP_eq_zero
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using h1)]
  exact h2

lemma fP_zero_level (t : ℝ) : fP 0 t = 1 := by
  apply bumpProfile_eq_one
  have h : sw 0 = 1 := by simp [sw]
  rw [h, one_pow, div_one, abs_of_nonneg (sq_nonneg _)]
  have := Real.sin_sq_le_one (π * t)
  exact this

/-! ### Mass and normalized profile -/

/-- `m_i = ∫_0^1 f_i`. -/
noncomputable def mP (i : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, fP i t

lemma integral_symm_of_periodic {f : ℝ → ℝ} (hf : Function.Periodic f 1) :
    ∫ t in (-(1 / 2) : ℝ)..(1 / 2), f t = ∫ t in (0 : ℝ)..1, f t := by
  have := hf.intervalIntegral_add_eq (-(1 / 2)) 0
  norm_num at this
  exact this

lemma mP_ge (i : ℕ) : 1 / 2 ^ i ≤ mP i := by
  unfold mP
  rw [← integral_symm_of_periodic (fP_periodic i)]
  set q : ℝ := 1 / 2 ^ (i + 1) with hq
  have hq0 : 0 < q := by positivity
  have hq2 : q ≤ 1 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (two_le_two_pow_succ i)
  have h1 : ∫ t in (-q)..q, fP i t = 2 * q := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp; ring
    · intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      exact fP_eq_one i (abs_le.2 ⟨ht.1, ht.2⟩)
  have h2 : ∫ t in (-q)..q, fP i t ≤ ∫ t in (-(1 / 2) : ℝ)..(1 / 2), fP i t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun t => fP_nonneg i t)
      ((continuous_fP i).intervalIntegrable _ _)
  have h3 : (1 : ℝ) / 2 ^ i = 2 * q := by rw [hq, pow_succ]; field_simp
  linarith

lemma mP_pos (i : ℕ) : 0 < mP i := lt_of_lt_of_le (by positivity) (mP_ge i)

lemma integral_le_of_le_one {f : ℝ → ℝ} (hf : Continuous f) (h1 : ∀ t, f t ≤ 1) {a b : ℝ}
    (hab : a ≤ b) : ∫ t in a..b, f t ≤ b - a := by
  have := intervalIntegral.integral_mono_on (μ := volume) (f := f) (g := fun _ => (1 : ℝ)) hab
    (hf.intervalIntegrable a b) (continuous_const.intervalIntegrable a b) (fun t _ => h1 t)
  simpa using this

lemma mP_le (i : ℕ) : mP i ≤ 3 / 2 ^ i := by
  unfold mP
  rw [← integral_symm_of_periodic (fP_periodic i)]
  set q : ℝ := 3 / 2 ^ (i + 1) with hq
  have hq0 : 0 < q := by positivity
  have h3 : (3 : ℝ) / 2 ^ i = 2 * q := by rw [hq, pow_succ]; field_simp
  rw [h3]
  have hc := continuous_fP i
  by_cases hq2 : 1 / 2 ≤ q
  · have := integral_le_of_le_one hc (fP_le_one i) (a := -(1 / 2)) (b := 1 / 2) (by norm_num)
    linarith
  · push Not at hq2
    have hii : ∀ a b : ℝ, IntervalIntegrable (fP i) volume a b := fun a b =>
      hc.intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii _ (-q)) (hii (-q) _),
      ← intervalIntegral.integral_add_adjacent_intervals (hii (-q) q) (hii q _)]
    have hz1 : ∫ t in (-(1 / 2) : ℝ)..(-q), fP i t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        exact fP_zero_of_abs i (abs_le.2 ⟨ht.1, by linarith [ht.2]⟩)
          (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
    have hz2 : ∫ t in q..(1 / 2), fP i t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        exact fP_zero_of_abs i (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)
          (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
    have hm := integral_le_of_le_one hc (fP_le_one i) (a := -q) (b := q) (by linarith)
    rw [hz1, hz2]
    linarith

/-- The normalized profile `a_i = f_i / m_i`. -/
noncomputable def aP (i : ℕ) (t : ℝ) : ℝ := fP i t / mP i

lemma aP_periodic (i : ℕ) : Function.Periodic (aP i) 1 := fun t => by
  simp only [aP, fP_periodic i t]

lemma contDiff_aP (i : ℕ) : ContDiff ℝ ∞ (aP i) := (contDiff_fP i).div_const _

lemma continuous_aP (i : ℕ) : Continuous (aP i) := (contDiff_aP i).continuous

lemma aP_nonneg (i : ℕ) (t : ℝ) : 0 ≤ aP i t := div_nonneg (fP_nonneg i t) (mP_pos i).le

lemma aP_le (i : ℕ) (t : ℝ) : aP i t ≤ 2 ^ i := by
  rw [aP, div_le_iff₀ (mP_pos i)]
  have h := mP_ge i
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  rw [div_le_iff₀ h2] at h
  linarith [fP_le_one i t]

lemma aP_zero_level (t : ℝ) : aP 0 t = 1 := by
  have hm : mP 0 = 1 := by
    unfold mP; simp [fP_zero_level]
  rw [aP, fP_zero_level, hm, div_one]

lemma integral_aP (i : ℕ) : ∫ t in (0 : ℝ)..1, aP i t = 1 := by
  simp only [aP, intervalIntegral.integral_div]
  exact div_self (mP_pos i).ne'

lemma integral_aP_symm (i : ℕ) : ∫ t in (-(1 / 2) : ℝ)..(1 / 2), aP i t = 1 := by
  rw [integral_symm_of_periodic (aP_periodic i), integral_aP]

lemma aP_eq_zero (i : ℕ) {t : ℝ} (ht : 3 / 2 ^ (i + 1) ≤ ‖(t : UnitAddCircle)‖) :
    aP i t = 0 := by
  rw [aP, fP_eq_zero i ht, zero_div]

lemma aP_zero_of_abs (i : ℕ) {t : ℝ} (h1 : |t| ≤ 1 / 2) (h2 : 3 / 2 ^ (i + 1) ≤ |t|) :
    aP i t = 0 := by
  rw [aP, fP_zero_of_abs i h1 h2, zero_div]

/-! ### Derivative bounds -/

lemma exists_bump_deriv_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |deriv bumpProfile u| ≤ B := by
  have hc : HasCompactSupport bumpProfile := bumpBase.hasCompactSupport
  have hd : HasCompactSupport (deriv bumpProfile) := hc.deriv
  have hcont : Continuous (deriv bumpProfile) :=
    (contDiff_bumpProfile (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hd
  exact ⟨max C 0, le_max_right _ _, fun u =>
    le_trans (by simpa [Real.norm_eq_abs] using hC u : |deriv bumpProfile u| ≤ C)
      (le_max_left _ _)⟩

lemma deriv_bump_eq_zero {u : ℝ} (hu : 2 < u) : deriv bumpProfile u = 0 := by
  have h : bumpProfile =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [lt_mem_nhds hu] with v hv
    exact bumpProfile_eq_zero (by rw [abs_of_pos (by linarith)]; exact hv.le)
  rw [h.deriv_eq]
  simp

lemma fP_hasDerivAt (i : ℕ) (t : ℝ) :
    HasDerivAt (fP i) (deriv bumpProfile (Real.sin (π * t) ^ 2 / sw i ^ 2) *
      (2 * Real.sin (π * t) * (Real.cos (π * t) * π) / sw i ^ 2)) t := by
  have h1 : HasDerivAt (fun t => Real.sin (π * t)) (Real.cos (π * t) * π) t := by
    have := ((hasDerivAt_id t).const_mul π).sin
    simpa using this
  have h2 := (h1.pow 2).div_const (sw i ^ 2)
  have h3 : HasDerivAt bumpProfile (deriv bumpProfile (Real.sin (π * t) ^ 2 / sw i ^ 2))
      (Real.sin (π * t) ^ 2 / sw i ^ 2) :=
    ((contDiff_bumpProfile (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h4 := h3.comp t h2
  have hfun : (bumpProfile ∘ fun x => ((fun t => Real.sin (π * t)) ^ 2) x / sw i ^ 2) = fP i :=
    rfl
  rw [hfun] at h4
  exact h4.congr_deriv (by norm_num)

lemma abs_deriv_fP_le {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u, |deriv bumpProfile u| ≤ B) (i : ℕ)
    (t : ℝ) : |deriv (fP i) t| ≤ 4 * π * B * 2 ^ i := by
  rw [(fP_hasDerivAt i t).deriv]
  have hsw := sw_pos i
  by_cases hu : 2 < Real.sin (π * t) ^ 2 / sw i ^ 2
  · rw [deriv_bump_eq_zero hu, zero_mul, abs_zero]; positivity
  · push Not at hu
    have hs2 : Real.sin (π * t) ^ 2 ≤ 2 * sw i ^ 2 := by
      rwa [div_le_iff₀ (by positivity)] at hu
    have hsabs : |Real.sin (π * t)| ≤ 2 * sw i := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      nlinarith
    have hcos := Real.abs_cos_le_one (π * t)
    have hY : |2 * Real.sin (π * t) * (Real.cos (π * t) * π) / sw i ^ 2| ≤ 4 * π / sw i := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < sw i ^ 2), div_le_div_iff₀
        (by positivity) hsw]
      have : |2 * Real.sin (π * t) * (Real.cos (π * t) * π)| =
          2 * |Real.sin (π * t)| * (|Real.cos (π * t)| * π) := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos pi_pos]
      rw [this]
      have hp := pi_pos
      calc 2 * |Real.sin (π * t)| * (|Real.cos (π * t)| * π) * sw i ≤
          2 * (2 * sw i) * (1 * π) * sw i := by gcongr
        _ = 4 * π * sw i ^ 2 := by ring
    have hY2 : 4 * π / sw i ≤ 4 * π * 2 ^ i := by
      rw [div_le_iff₀ hsw]
      have := one_le_two_pow_mul_sw i
      have hp := pi_pos
      nlinarith
    rw [abs_mul]
    calc |deriv bumpProfile (Real.sin (π * t) ^ 2 / sw i ^ 2)| *
          |2 * Real.sin (π * t) * (Real.cos (π * t) * π) / sw i ^ 2| ≤ B * (4 * π * 2 ^ i) :=
          mul_le_mul (hB _) (hY.trans hY2) (abs_nonneg _) hB0
      _ = 4 * π * B * 2 ^ i := by ring

lemma aP_hasDerivAt (i : ℕ) (t : ℝ) : HasDerivAt (aP i) (deriv (fP i) t / mP i) t :=
  ((contDiff_fP i).differentiable (by simp) t).hasDerivAt.div_const _

lemma abs_deriv_aP_le {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u, |deriv bumpProfile u| ≤ B) (i : ℕ)
    (t : ℝ) : |deriv (aP i) t| ≤ 4 * π * B * 4 ^ i := by
  rw [(aP_hasDerivAt i t).deriv, abs_div, abs_of_pos (mP_pos i), div_le_iff₀ (mP_pos i)]
  have h1 := abs_deriv_fP_le hB0 hB i t
  have h2 := mP_ge i
  have h3 : (0 : ℝ) < 2 ^ i := by positivity
  rw [div_le_iff₀ h3] at h2
  have h4 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  rw [h4]
  have hp := pi_pos
  calc |deriv (fP i) t| ≤ 4 * π * B * 2 ^ i := h1
    _ = 4 * π * B * 2 ^ i * 1 := by ring
    _ ≤ 4 * π * B * 2 ^ i * (mP i * 2 ^ i) := by gcongr
    _ = 4 * π * B * (2 ^ i * 2 ^ i) * mP i := by ring

lemma isOpen_norm_gt (c : ℝ) : IsOpen {t : ℝ | c < ‖(t : UnitAddCircle)‖} :=
  isOpen_lt continuous_const (continuous_norm.comp (AddCircle.continuous_mk' (p := (1 : ℝ))))

lemma deriv_eq_zero_of_vanish {f : ℝ → ℝ} {c t : ℝ}
    (hf : ∀ s : ℝ, c ≤ ‖(s : UnitAddCircle)‖ → f s = 0) (ht : c < ‖(t : UnitAddCircle)‖) :
    deriv f t = 0 := by
  have h : f =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_norm_gt c).mem_nhds ht] with s hs
    exact hf s (le_of_lt hs)
  rw [h.deriv_eq]
  simp

/-! ### The antiderivative `A_i` -/

/-- `g_i = a_{i+1} - a_i`. -/
noncomputable def gP (i : ℕ) (t : ℝ) : ℝ := aP (i + 1) t - aP i t

lemma continuous_gP (i : ℕ) : Continuous (gP i) := (continuous_aP _).sub (continuous_aP _)

lemma contDiff_gP (i : ℕ) : ContDiff ℝ ∞ (gP i) := (contDiff_aP _).sub (contDiff_aP _)

lemma gP_periodic (i : ℕ) : Function.Periodic (gP i) 1 := fun t => by
  simp only [gP, aP_periodic _ t]

lemma abs_gP_le (i : ℕ) (t : ℝ) : |gP i t| ≤ 2 ^ (i + 1) := by
  have h1 := aP_nonneg (i + 1) t
  have h2 := aP_le (i + 1) t
  have h3 := aP_nonneg i t
  have h4 := aP_le i t
  have h5 : (2 : ℝ) ^ i ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [gP, abs_le]
  constructor <;> linarith

/-- `A_i(t) = ∫_{-1/2}^t (a_{i+1} - a_i)`. -/
noncomputable def AP (i : ℕ) (t : ℝ) : ℝ := ∫ s in (-(1 / 2) : ℝ)..t, gP i s

lemma AP_hasDerivAt (i : ℕ) (t : ℝ) : HasDerivAt (AP i) (gP i t) t :=
  ((continuous_gP i).integral_hasStrictDerivAt _ t).hasDerivAt

lemma deriv_AP (i : ℕ) : deriv (AP i) = gP i := funext fun t => (AP_hasDerivAt i t).deriv

lemma contDiff_AP (i : ℕ) : ContDiff ℝ ∞ (AP i) := by
  rw [contDiff_infty_iff_deriv, deriv_AP]
  exact ⟨fun t => (AP_hasDerivAt i t).differentiableAt, contDiff_gP i⟩

lemma integral_gP_symm (i : ℕ) : ∫ t in (-(1 / 2) : ℝ)..(1 / 2), gP i t = 0 := by
  unfold gP
  rw [intervalIntegral.integral_sub ((continuous_aP _).intervalIntegrable _ _)
    ((continuous_aP _).intervalIntegrable _ _), integral_aP_symm, integral_aP_symm, sub_self]

lemma AP_periodic (i : ℕ) : Function.Periodic (AP i) 1 := by
  intro t
  unfold AP
  have hii : ∀ a b : ℝ, IntervalIntegrable (gP i) volume a b := fun a b =>
    (continuous_gP i).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii _ t) (hii t _)]
  have h := (gP_periodic i).intervalIntegral_add_eq t (-(1 / 2))
  have h2 : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h, h2, integral_gP_symm, add_zero]

lemma AP_reduce (i : ℕ) (t : ℝ) : AP i t = AP i (t - round t) := by
  have := (AP_periodic i).sub_int_mul_eq (x := t) (round t)
  rw [mul_one] at this
  exact this.symm

lemma abs_AP_le_of_mem (i : ℕ) {t : ℝ} (h1 : -(1 / 2) ≤ t) (h2 : t ≤ 1 / 2) :
    |AP i t| ≤ 1 := by
  unfold AP gP
  have hii : ∀ (k : ℕ) (a b : ℝ), IntervalIntegrable (aP k) volume a b := fun k a b =>
    (continuous_aP k).intervalIntegrable a b
  rw [intervalIntegral.integral_sub (hii _ _ _) (hii _ _ _)]
  have hb : ∀ k : ℕ, 0 ≤ ∫ s in (-(1 / 2) : ℝ)..t, aP k s ∧
      ∫ s in (-(1 / 2) : ℝ)..t, aP k s ≤ 1 := fun k =>
    ⟨intervalIntegral.integral_nonneg h1 fun s _ => aP_nonneg k s, by
      calc ∫ s in (-(1 / 2) : ℝ)..t, aP k s ≤ ∫ s in (-(1 / 2) : ℝ)..(1 / 2), aP k s :=
            intervalIntegral.integral_mono_interval le_rfl h1 h2
              (Filter.Eventually.of_forall fun s => aP_nonneg k s) (hii _ _ _)
        _ = 1 := integral_aP_symm k⟩
  obtain ⟨a1, a2⟩ := hb (i + 1)
  obtain ⟨b1, b2⟩ := hb i
  rw [abs_le]; constructor <;> linarith

lemma abs_AP_le (i : ℕ) (t : ℝ) : |AP i t| ≤ 1 := by
  rw [AP_reduce]
  have h := abs_sub_round t
  exact abs_AP_le_of_mem i (by linarith [(abs_le.1 h).1]) (by linarith [(abs_le.1 h).2])

lemma gP_zero_of_abs (i : ℕ) {t : ℝ} (h1 : |t| ≤ 1 / 2) (h2 : 3 / 2 ^ (i + 1) ≤ |t|) :
    gP i t = 0 := by
  have h3 : (3 : ℝ) / 2 ^ (i + 1 + 1) ≤ 3 / 2 ^ (i + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [gP, aP_zero_of_abs i h1 h2, aP_zero_of_abs (i + 1) h1 (h3.trans h2), sub_self]

lemma AP_eq_zero (i : ℕ) {t : ℝ} (ht : 3 / 2 ^ (i + 1) ≤ ‖(t : UnitAddCircle)‖) :
    AP i t = 0 := by
  rw [AP_reduce]
  rw [UnitAddCircle.norm_eq] at ht
  set τ := t - round t with hτ
  have hτ2 : |τ| ≤ 1 / 2 := abs_sub_round t
  have hq : (0 : ℝ) < 3 / 2 ^ (i + 1) := by positivity
  have hii : ∀ a b : ℝ, IntervalIntegrable (gP i) volume a b := fun a b =>
    (continuous_gP i).intervalIntegrable a b
  rcases le_or_gt τ 0 with hneg | hpos
  · rw [abs_of_nonpos hneg] at ht
    unfold AP
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le (by linarith [(abs_le.1 hτ2).1])] at hs
      exact gP_zero_of_abs i (abs_le.2 ⟨hs.1, by linarith [hs.2]⟩)
        (by rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2])
  · rw [abs_of_pos hpos] at ht
    have h := intervalIntegral.integral_add_adjacent_intervals (hii (-(1 / 2)) τ) (hii τ (1 / 2))
    rw [integral_gP_symm] at h
    have hz : ∫ s in τ..(1 / 2), gP i s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro s hs
        rw [uIcc_of_le (by linarith [(abs_le.1 hτ2).2])] at hs
        exact gP_zero_of_abs i (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)
          (by rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.1])
    unfold AP
    linarith

end RieszPoincare.Providers.SmoothCase.MidEqV
