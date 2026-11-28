import RieszPoincare.Providers.EuclidFourier.ShearSub

/-!
# Fourier-side subordination of the straight-shear multiplier

* `integral_fourier_sub`: `∫₀^∞ τ^{t/2−1}(4πτ)^{−d/2}e^{−|ξ|²/(4τ)} dτ = c_{d,t}|ξ|^{t−d}`, `ξ ≠ 0`;
* `integral_mT_sub`: `∫₀^∞ τ^{s/2−1} mT τ k ℓ dτ = shearF s k ℓ` for `ℓ ∉ {0, ±k}`;
* `lintegral_abs_mT_le`: `∫₀^∞ τ^{s/2−1}|mT τ k ℓ| dτ ≤ shearDom s k ℓ`, where for `|ℓ| ≥ 4|k|`
  the second-difference cancellation gives `shearDom = c_far |k|² |ℓ|^{s−d}`.
-/

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace ENNReal

namespace RieszPoincare.EuclidFourier

variable {d : ℕ}

/-- The Fourier subordination integrand `τ^{t/2−1}(4πτ)^{−d/2}e^{−|ξ|²/(4τ)}`. -/
noncomputable def fsub (t τ : ℝ) (ξ : OneParticle d) : ℝ :=
  τ ^ (t / 2 - 1) * ((4 * π * τ) ^ (-((d : ℝ) / 2)) * Real.exp (-(1 / (4 * τ)) * ‖ξ‖ ^ 2))

lemma fsub_nonneg {t τ : ℝ} (hτ : 0 < τ) (ξ : OneParticle d) : 0 ≤ fsub t τ ξ := by
  unfold fsub; positivity

lemma integrableOn_fsub {t : ℝ} (htd : t < d) {ξ : OneParticle d} (hξ : ξ ≠ 0) :
    IntegrableOn (fun τ => fsub t τ ξ) (Ioi 0) := by
  refine ⟨(by unfold fsub; fun_prop : Measurable fun τ : ℝ => fsub (d := d) t τ ξ).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · unfold fsub; rw [lintegral_fourier_sub htd hξ]; exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ using fsub_nonneg hτ ξ

lemma integral_fourier_sub {t : ℝ} (htd : t < d) {ξ : OneParticle d} (hξ : ξ ≠ 0) :
    ∫ τ in Ioi (0 : ℝ), fsub t τ ξ = cRiesz d t * ‖ξ‖ ^ (t - d) := by
  have h : ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (fsub t τ ξ) =
      ENNReal.ofReal (cRiesz d t * ‖ξ‖ ^ (t - d)) := lintegral_fourier_sub htd hξ
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_fsub htd hξ)] at h
  · exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun τ hτ =>
      fsub_nonneg hτ ξ) (mul_nonneg (cRiesz_pos htd).le (Real.rpow_nonneg (norm_nonneg _) _))).1 h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ using fsub_nonneg hτ ξ

lemma mT_mul_eq (s τ : ℝ) (k ℓ : OneParticle d) :
    τ ^ (s / 2 - 1) * mT τ k ℓ =
      proj k ℓ * (2 * fsub s τ ℓ - fsub s τ (ℓ + k) - fsub s τ (ℓ - k)) := by
  simp only [mT, fsub, gam]; ring

/-- **Fourier subordination of the shear multiplier.** -/
theorem integral_mT_sub {s : ℝ} (hsd : s < d) {k ℓ : OneParticle d} (h0 : ℓ ≠ 0)
    (h1 : ℓ + k ≠ 0) (h2 : ℓ - k ≠ 0) :
    ∫ τ in Ioi (0 : ℝ), τ ^ (s / 2 - 1) * mT τ k ℓ = shearF s k ℓ := by
  simp_rw [mT_mul_eq]
  have i0 := integrableOn_fsub hsd h0
  have i1 := integrableOn_fsub hsd h1
  have i2 := integrableOn_fsub hsd h2
  rw [integral_const_mul, integral_sub (f := fun τ => 2 * fsub s τ ℓ - fsub s τ (ℓ + k))
      ((i0.const_mul 2).sub i1) i2,
    integral_sub (f := fun τ => 2 * fsub s τ ℓ) (i0.const_mul 2) i1,
    integral_const_mul, integral_fourier_sub hsd h0, integral_fourier_sub hsd h1,
    integral_fourier_sub hsd h2, shearF]
  ring

/-! ### The second-difference bound -/

lemma exp_sub_exp_neg_le {y : ℝ} (hy : 0 ≤ y) :
    Real.exp y - Real.exp (-y) ≤ 2 * y * Real.exp y := by
  have h := Real.add_one_le_exp (-2 * y)
  have e : Real.exp y - Real.exp (-y) = Real.exp y * (1 - Real.exp (-2 * y)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  rw [e]
  have : 1 - Real.exp (-2 * y) ≤ 2 * y := by linarith
  nlinarith [Real.exp_pos y]

lemma abs_exp_sub_exp_neg_le (y : ℝ) :
    |Real.exp y - Real.exp (-y)| ≤ 2 * |y| * Real.exp |y| := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (by
      have := Real.exp_le_exp.2 (show -y ≤ y by linarith); linarith)]
    exact exp_sub_exp_neg_le hy
  · rw [abs_of_nonpos hy, abs_of_nonpos (by
      have := Real.exp_le_exp.2 (show y ≤ -y by linarith); linarith)]
    have := exp_sub_exp_neg_le (y := -y) (by linarith)
    rw [neg_neg] at this; linarith

lemma exp_add_exp_neg_sub_two (x : ℝ) :
    Real.exp x + Real.exp (-x) - 2 = (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := by
  have h1 : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (-x) = Real.exp (-(x / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [h1, h2]; nlinarith [h3]

lemma cosh_two_le (x : ℝ) :
    Real.exp x + Real.exp (-x) - 2 ≤ x ^ 2 * Real.exp |x| := by
  rw [exp_add_exp_neg_sub_two]
  have h := abs_exp_sub_exp_neg_le (x / 2)
  have h' : (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 ≤ (2 * |x / 2| * Real.exp |x / 2|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  refine h'.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, abs_div, abs_two, div_pow, sq_abs]
  push_cast; ring_nf

lemma two_le_exp_add_exp_neg (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  have := exp_add_exp_neg_sub_two x
  nlinarith [sq_nonneg (Real.exp (x / 2) - Real.exp (-(x / 2)))]

/-- **Second-difference bound for the Gaussian**, `|ℓ| ≥ 4|k|`. -/
lemma abs_gam_second_diff_le {τ : ℝ} (hτ : 0 < τ) {k ℓ : OneParticle d} (hkl : 4 * ‖k‖ ≤ ‖ℓ‖) :
    |2 * gam τ ℓ - gam τ (ℓ + k) - gam τ (ℓ - k)| ≤
      ‖k‖ ^ 2 / (2 * τ) * Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2) +
        ‖ℓ‖ ^ 2 * ‖k‖ ^ 2 / (4 * τ ^ 2) * Real.exp (-(1 / (8 * τ)) * ‖ℓ‖ ^ 2) := by
  set q := ‖ℓ‖ ^ 2 / (4 * τ) with hq
  set α := ⟪ℓ, k⟫ / (2 * τ) with hα
  set β := ‖k‖ ^ 2 / (4 * τ) with hβ
  have ep : gam τ (ℓ + k) = Real.exp (-q) * Real.exp (-β) * Real.exp (-α) := by
    rw [gam, ← Real.exp_add, ← Real.exp_add, norm_add_sq_real]; congr 1
    rw [hq, hα, hβ]; field_simp; try ring
  have em : gam τ (ℓ - k) = Real.exp (-q) * Real.exp (-β) * Real.exp α := by
    rw [gam, ← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]; congr 1
    rw [hq, hα, hβ]; field_simp; try ring
  have e0 : gam τ ℓ = Real.exp (-q) := by rw [gam]; congr 1; rw [hq]; field_simp
  have hE : 2 * gam τ ℓ - gam τ (ℓ + k) - gam τ (ℓ - k) =
      Real.exp (-q) * (2 - Real.exp (-β) * (Real.exp α + Real.exp (-α))) := by
    rw [ep, em, e0]; ring
  have hq0 : 0 ≤ q := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hαq : |α| ≤ q / 2 := by
    rw [hα, hq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * τ), div_le_iff₀ (by positivity)]
    have h1 := abs_real_inner_le_norm ℓ k
    have h2 : ‖ℓ‖ * ‖k‖ ≤ ‖ℓ‖ * (‖ℓ‖ / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have : ‖ℓ‖ ^ 2 / (4 * τ) / 2 * (2 * τ) = ‖ℓ‖ * (‖ℓ‖ / 4) := by field_simp; try ring
    linarith
  have heq : Real.exp (-q) > 0 := Real.exp_pos _
  have hcosh := two_le_exp_add_exp_neg α
  have hb1 : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hb2 : 1 - β ≤ Real.exp (-β) := by have := Real.add_one_le_exp (-β); linarith
  -- upper bound
  have hU : 2 - Real.exp (-β) * (Real.exp α + Real.exp (-α)) ≤ 2 * β := by
    have := mul_le_mul_of_nonneg_left hcosh (Real.exp_pos (-β)).le
    linarith
  -- lower bound
  have hL : -(α ^ 2 * Real.exp |α|) ≤ 2 - Real.exp (-β) * (Real.exp α + Real.exp (-α)) := by
    have := cosh_two_le α
    have hpos : 0 < Real.exp α + Real.exp (-α) := by positivity
    nlinarith [Real.exp_pos (-β)]
  have hα2 : α ^ 2 ≤ ‖ℓ‖ ^ 2 * ‖k‖ ^ 2 / (4 * τ ^ 2) := by
    rw [hα, div_pow, mul_pow]
    have : ⟪ℓ, k⟫ ^ 2 ≤ ‖ℓ‖ ^ 2 * ‖k‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ℓ k) 2
    gcongr
    · nlinarith
  have hexp : Real.exp (-q) * Real.exp |α| ≤ Real.exp (-(1 / (8 * τ)) * ‖ℓ‖ ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have : -(1 / (8 * τ)) * ‖ℓ‖ ^ 2 = -(q / 2) := by rw [hq]; field_simp; ring
    rw [this]; linarith
  have he1 : Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2) = Real.exp (-q) := by
    congr 1; rw [hq]; field_simp
  rw [hE, he1, abs_le]
  constructor
  · have h1 : -(Real.exp (-q) * (α ^ 2 * Real.exp |α|)) ≤
        Real.exp (-q) * (2 - Real.exp (-β) * (Real.exp α + Real.exp (-α))) := by
      have := mul_le_mul_of_nonneg_left hL heq.le; linarith
    have h2 : Real.exp (-q) * (α ^ 2 * Real.exp |α|) ≤
        ‖ℓ‖ ^ 2 * ‖k‖ ^ 2 / (4 * τ ^ 2) * Real.exp (-(1 / (8 * τ)) * ‖ℓ‖ ^ 2) := by
      calc Real.exp (-q) * (α ^ 2 * Real.exp |α|) = α ^ 2 * (Real.exp (-q) * Real.exp |α|) := by ring
        _ ≤ ‖ℓ‖ ^ 2 * ‖k‖ ^ 2 / (4 * τ ^ 2) * Real.exp (-(1 / (8 * τ)) * ‖ℓ‖ ^ 2) :=
            mul_le_mul hα2 hexp (by positivity) (by positivity)
    have h3 : 0 ≤ ‖k‖ ^ 2 / (2 * τ) * Real.exp (-q) := by positivity
    linarith
  · have h1 : Real.exp (-q) * (2 - Real.exp (-β) * (Real.exp α + Real.exp (-α))) ≤
        Real.exp (-q) * (2 * β) := mul_le_mul_of_nonneg_left hU heq.le
    have h2 : Real.exp (-q) * (2 * β) = ‖k‖ ^ 2 / (2 * τ) * Real.exp (-q) := by
      rw [hβ]; field_simp; ring
    have h3 : 0 ≤ ‖ℓ‖ ^ 2 * ‖k‖ ^ 2 / (4 * τ ^ 2) * Real.exp (-(1 / (8 * τ)) * ‖ℓ‖ ^ 2) := by
      positivity
    linarith

/-! ### The dominating function -/

/-- `c_far`. -/
noncomputable def cFar (d : ℕ) (s : ℝ) : ℝ :=
  (4 * π) ^ (-((d : ℝ) / 2)) *
    (Real.Gamma (((d : ℝ) - s) / 2 + 1) * 4 ^ (((d : ℝ) - s) / 2 + 1) / 2 +
      Real.Gamma (((d : ℝ) - s) / 2 + 2) * 8 ^ (((d : ℝ) - s) / 2 + 2) / 4)

/-- The dominating function of the Fourier-side `τ`-integral. -/
noncomputable def shearDom (s : ℝ) (k ℓ : OneParticle d) : ℝ :=
  if 4 * ‖k‖ ≤ ‖ℓ‖ then cFar d s * ‖k‖ ^ 2 * ‖ℓ‖ ^ (s - d)
  else 16 * ‖k‖ ^ 2 * cRiesz d s * (2 * ‖ℓ‖ ^ (s - d) + ‖ℓ + k‖ ^ (s - d) + ‖ℓ - k‖ ^ (s - d))

lemma shearDom_nonneg {s : ℝ} (hsd : s < d) (k ℓ : OneParticle d) : 0 ≤ shearDom s k ℓ := by
  unfold shearDom
  have hc := (cRiesz_pos (d := d) hsd).le
  split_ifs
  · unfold cFar
    have := Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) - s) / 2 + 1)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) - s) / 2 + 2)
    positivity
  · positivity

/-- `τ^{s/2−1}(4πτ)^{−d/2}τ^{−j} e^{−c/τ} = (4π)^{−d/2} τ^{−a−1} e^{−c/τ}`, `a = (d−s)/2 + j`. -/
lemma lintegral_far_piece {s c : ℝ} (hsd : s < d) (hc : 0 < c) (j : ℕ) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (s / 2 - 1) * ((4 * π * τ) ^ (-((d : ℝ) / 2)) *
      (τ ^ j)⁻¹ * Real.exp (-(c / τ)))) =
      ENNReal.ofReal ((4 * π) ^ (-((d : ℝ) / 2)) *
        (Real.Gamma (((d : ℝ) - s) / 2 + j) * c ^ (-(((d : ℝ) - s) / 2 + j)))) := by
  have ha : 0 < ((d : ℝ) - s) / 2 + j := by positivity
  rw [ENNReal.ofReal_mul (by positivity), ← lintegral_gammaInv ha hc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
  have hτ0 : 0 < τ := hτ
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (by positivity) hτ0.le, ← Real.rpow_natCast, ← Real.rpow_neg hτ0.le]
  have : τ ^ (s / 2 - 1) * τ ^ (-((d : ℝ) / 2)) * τ ^ (-((j : ℕ) : ℝ)) =
      τ ^ (-(((d : ℝ) - s) / 2 + j) - 1) := by
    rw [← Real.rpow_add hτ0, ← Real.rpow_add hτ0]; congr 1; ring
  rw [← this]; ring

lemma rpow_sq_div_neg {x c a : ℝ} (hx : 0 < x) (hc : 0 < c) :
    (x ^ 2 / c) ^ (-a) = c ^ a * x ^ (-2 * a) := by
  rw [Real.div_rpow (by positivity) hc.le, ← Real.rpow_two, ← Real.rpow_mul hx.le,
    Real.rpow_neg hc.le, div_inv_eq_mul]; ring_nf

/-- **Fourier absolute bound.** -/
theorem lintegral_abs_mT_le {s : ℝ} (hs : 0 < s) (hsd : s < d) {k ℓ : OneParticle d}
    (hk : k ≠ 0) (h0 : ℓ ≠ 0) (h1 : ℓ + k ≠ 0) (h2 : ℓ - k ≠ 0) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal |τ ^ (s / 2 - 1) * mT τ k ℓ| ≤
      ENNReal.ofReal (shearDom s k ℓ) := by
  have hp0 := proj_nonneg k ℓ
  have hp1 := proj_le k ℓ
  by_cases hfar : 4 * ‖k‖ ≤ ‖ℓ‖
  · rw [shearDom, if_pos hfar]
    have hl0 : 0 < ‖ℓ‖ := norm_pos_iff.2 h0
    set g : ℝ → ℝ := fun τ => proj k ℓ * (‖k‖ ^ 2 / 2 *
        (τ ^ (s / 2 - 1) * ((4 * π * τ) ^ (-((d : ℝ) / 2)) * (τ ^ 1)⁻¹ *
          Real.exp (-((‖ℓ‖ ^ 2 / 4) / τ)))) +
      ‖ℓ‖ ^ 2 * ‖k‖ ^ 2 / 4 * (τ ^ (s / 2 - 1) * ((4 * π * τ) ^ (-((d : ℝ) / 2)) * (τ ^ 2)⁻¹ *
          Real.exp (-((‖ℓ‖ ^ 2 / 8) / τ))))) with hg
    have hle : ∀ τ ∈ Ioi (0 : ℝ), ENNReal.ofReal |τ ^ (s / 2 - 1) * mT τ k ℓ| ≤
        ENNReal.ofReal (g τ) := by
      intro τ hτ
      have hτ0 : 0 < τ := hτ
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := abs_gam_second_diff_le hτ0 hfar
      rw [mT, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ0 _),
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), abs_of_nonneg hp0]
      have e1 : Real.exp (-(1 / (4 * τ)) * ‖ℓ‖ ^ 2) = Real.exp (-((‖ℓ‖ ^ 2 / 4) / τ)) := by
        congr 1; field_simp
      have e2 : Real.exp (-(1 / (8 * τ)) * ‖ℓ‖ ^ 2) = Real.exp (-((‖ℓ‖ ^ 2 / 8) / τ)) := by
        congr 1; field_simp
      rw [e1, e2] at hb
      have hA : 0 < τ ^ (s / 2 - 1) * (4 * π * τ) ^ (-((d : ℝ) / 2)) := by positivity
      calc τ ^ (s / 2 - 1) * ((4 * π * τ) ^ (-((d : ℝ) / 2)) * proj k ℓ *
            |2 * gam τ ℓ - gam τ (ℓ + k) - gam τ (ℓ - k)|)
          = (τ ^ (s / 2 - 1) * (4 * π * τ) ^ (-((d : ℝ) / 2))) * proj k ℓ *
            |2 * gam τ ℓ - gam τ (ℓ + k) - gam τ (ℓ - k)| := by ring
        _ ≤ (τ ^ (s / 2 - 1) * (4 * π * τ) ^ (-((d : ℝ) / 2))) * proj k ℓ *
            (‖k‖ ^ 2 / (2 * τ) * Real.exp (-((‖ℓ‖ ^ 2 / 4) / τ)) +
              ‖ℓ‖ ^ 2 * ‖k‖ ^ 2 / (4 * τ ^ 2) * Real.exp (-((‖ℓ‖ ^ 2 / 8) / τ))) := by gcongr
        _ = g τ := by simp only [hg, pow_one]; field_simp
    have hc1 : 0 < ‖ℓ‖ ^ 2 / 4 := by positivity
    have hc2 : 0 < ‖ℓ‖ ^ 2 / 8 := by positivity
    calc ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal |τ ^ (s / 2 - 1) * mT τ k ℓ|
        ≤ ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (g τ) := setLIntegral_mono' measurableSet_Ioi hle
      _ = ENNReal.ofReal (proj k ℓ) * (ENNReal.ofReal (‖k‖ ^ 2 / 2) *
            ENNReal.ofReal ((4 * π) ^ (-((d : ℝ) / 2)) * (Real.Gamma (((d : ℝ) - s) / 2 + (1 : ℕ)) *
              (‖ℓ‖ ^ 2 / 4) ^ (-(((d : ℝ) - s) / 2 + (1 : ℕ))))) +
          ENNReal.ofReal (‖ℓ‖ ^ 2 * ‖k‖ ^ 2 / 4) *
            ENNReal.ofReal ((4 * π) ^ (-((d : ℝ) / 2)) * (Real.Gamma (((d : ℝ) - s) / 2 + (2 : ℕ)) *
              (‖ℓ‖ ^ 2 / 8) ^ (-(((d : ℝ) - s) / 2 + (2 : ℕ)))))) := by
          rw [← lintegral_far_piece hsd hc1 1, ← lintegral_far_piece hsd hc2 2,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
          have hτ0 : (0 : ℝ) < τ := hτ
          simp only [hg]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hp0]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hp0]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [rpow_sq_div_neg hl0 (by norm_num), rpow_sq_div_neg hl0 (by norm_num)]
          have r1 : ‖ℓ‖ ^ (-2 * (((d : ℝ) - s) / 2 + ((1 : ℕ) : ℝ))) = ‖ℓ‖ ^ (s - d) / ‖ℓ‖ ^ 2 := by
            rw [show -2 * (((d : ℝ) - s) / 2 + ((1 : ℕ) : ℝ)) = (s - d) - 2 by push_cast; ring,
              Real.rpow_sub hl0, Real.rpow_two]
          have r2 : ‖ℓ‖ ^ (-2 * (((d : ℝ) - s) / 2 + ((2 : ℕ) : ℝ))) = ‖ℓ‖ ^ (s - d) / ‖ℓ‖ ^ 4 := by
            rw [show -2 * (((d : ℝ) - s) / 2 + ((2 : ℕ) : ℝ)) = (s - d) - 4 by push_cast; ring,
              Real.rpow_sub hl0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [r1, r2]
          have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) - s) / 2 + ((1 : ℕ) : ℝ))
          have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) - s) / 2 + ((2 : ℕ) : ℝ))
          have hl2 : (0 : ℝ) < ‖ℓ‖ ^ 2 := by positivity
          have hls : 0 < ‖ℓ‖ ^ (s - d) := Real.rpow_pos_of_pos hl0 _
          have key : proj k ℓ * (‖k‖ ^ 2 / 2 * ((4 * π) ^ (-((d : ℝ) / 2)) *
              (Real.Gamma (((d : ℝ) - s) / 2 + ((1 : ℕ) : ℝ)) * (4 ^ (((d : ℝ) - s) / 2 +
                ((1 : ℕ) : ℝ)) * (‖ℓ‖ ^ (s - d) / ‖ℓ‖ ^ 2)))) +
              ‖ℓ‖ ^ 2 * ‖k‖ ^ 2 / 4 * ((4 * π) ^ (-((d : ℝ) / 2)) *
              (Real.Gamma (((d : ℝ) - s) / 2 + ((2 : ℕ) : ℝ)) * (8 ^ (((d : ℝ) - s) / 2 +
                ((2 : ℕ) : ℝ)) * (‖ℓ‖ ^ (s - d) / ‖ℓ‖ ^ 4))))) =
              proj k ℓ / ‖ℓ‖ ^ 2 * (cFar d s * ‖k‖ ^ 2 * ‖ℓ‖ ^ (s - d)) := by
            unfold cFar; push_cast; field_simp; try ring
          rw [key]
          have hq : proj k ℓ / ‖ℓ‖ ^ 2 ≤ 1 := by rw [div_le_one hl2]; exact hp1
          have hcf : 0 ≤ cFar d s * ‖k‖ ^ 2 * ‖ℓ‖ ^ (s - d) := by
            have := shearDom_nonneg (d := d) hsd k ℓ
            rw [shearDom, if_pos hfar] at this; exact this
          calc proj k ℓ / ‖ℓ‖ ^ 2 * (cFar d s * ‖k‖ ^ 2 * ‖ℓ‖ ^ (s - d))
              ≤ 1 * (cFar d s * ‖k‖ ^ 2 * ‖ℓ‖ ^ (s - d)) := by gcongr
            _ = _ := one_mul _
  · rw [shearDom, if_neg hfar]
    push Not at hfar
    have hpk : proj k ℓ ≤ 16 * ‖k‖ ^ 2 := by
      have : ‖ℓ‖ ^ 2 ≤ (4 * ‖k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfar.le 2
      nlinarith
    have hle : ∀ τ ∈ Ioi (0 : ℝ), ENNReal.ofReal |τ ^ (s / 2 - 1) * mT τ k ℓ| ≤
        ENNReal.ofReal (16 * ‖k‖ ^ 2) * (ENNReal.ofReal 2 * ENNReal.ofReal (fsub s τ ℓ) +
          ENNReal.ofReal (fsub s τ (ℓ + k)) + ENNReal.ofReal (fsub s τ (ℓ - k))) := by
      intro τ hτ
      have hτ0 : 0 < τ := hτ
      rw [mT_mul_eq]
      have f0 := fsub_nonneg (t := s) hτ0 ℓ
      have f1 := fsub_nonneg (t := s) hτ0 (ℓ + k)
      have f2 := fsub_nonneg (t := s) hτ0 (ℓ - k)
      have : |2 * fsub s τ ℓ - fsub s τ (ℓ + k) - fsub s τ (ℓ - k)| ≤
          2 * fsub s τ ℓ + fsub s τ (ℓ + k) + fsub s τ (ℓ - k) := by
        rw [abs_le]; constructor <;> linarith
      calc ENNReal.ofReal |proj k ℓ * (2 * fsub s τ ℓ - fsub s τ (ℓ + k) - fsub s τ (ℓ - k))|
          ≤ ENNReal.ofReal ((16 * ‖k‖ ^ 2) * (2 * fsub s τ ℓ + fsub s τ (ℓ + k) +
              fsub s τ (ℓ - k))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [abs_mul, abs_of_nonneg hp0]
            exact mul_le_mul hpk this (abs_nonneg _) (by positivity)
        _ = _ := by
            rw [ENNReal.ofReal_mul (p := 16 * ‖k‖ ^ 2) (by positivity),
              ENNReal.ofReal_add (p := 2 * fsub s τ ℓ + fsub s τ (ℓ + k)) (by positivity) f2,
              ENNReal.ofReal_add (p := 2 * fsub s τ ℓ) (by positivity) f1,
              ENNReal.ofReal_mul (p := 2) (by norm_num)]
    have hmeas : ∀ ξ : OneParticle d, Measurable fun τ : ℝ => ENNReal.ofReal (fsub s τ ξ) :=
      fun ξ => ENNReal.measurable_ofReal.comp (by unfold fsub; fun_prop)
    have hL : ∀ ξ, ξ ≠ 0 → ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (fsub s τ ξ) =
        ENNReal.ofReal (cRiesz d s * ‖ξ‖ ^ (s - d)) := fun ξ hξ => lintegral_fourier_sub hsd hξ
    have hc := (cRiesz_pos (d := d) hsd).le
    calc ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal |τ ^ (s / 2 - 1) * mT τ k ℓ|
        ≤ ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (16 * ‖k‖ ^ 2) *
          (ENNReal.ofReal 2 * ENNReal.ofReal (fsub s τ ℓ) +
          ENNReal.ofReal (fsub s τ (ℓ + k)) + ENNReal.ofReal (fsub s τ (ℓ - k))) :=
          setLIntegral_mono' measurableSet_Ioi hle
      _ = ENNReal.ofReal (16 * ‖k‖ ^ 2) *
          (ENNReal.ofReal 2 * ENNReal.ofReal (cRiesz d s * ‖ℓ‖ ^ (s - d)) +
          ENNReal.ofReal (cRiesz d s * ‖ℓ + k‖ ^ (s - d)) +
          ENNReal.ofReal (cRiesz d s * ‖ℓ - k‖ ^ (s - d))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left (f := fun τ => ENNReal.ofReal 2 * ENNReal.ofReal (fsub s τ ℓ) +
              ENNReal.ofReal (fsub s τ (ℓ + k))) (((hmeas ℓ).const_mul _).add (hmeas _)),
            lintegral_add_left (f := fun τ => ENNReal.ofReal 2 * ENNReal.ofReal (fsub s τ ℓ))
              ((hmeas ℓ).const_mul _),
            lintegral_const_mul _ (hmeas ℓ), hL ℓ h0, hL _ h1, hL _ h2]
      _ = _ := by
          rw [show 16 * ‖k‖ ^ 2 * cRiesz d s * (2 * ‖ℓ‖ ^ (s - d) + ‖ℓ + k‖ ^ (s - d) +
              ‖ℓ - k‖ ^ (s - d)) = 16 * ‖k‖ ^ 2 * (2 * (cRiesz d s * ‖ℓ‖ ^ (s - d)) +
              cRiesz d s * ‖ℓ + k‖ ^ (s - d) + cRiesz d s * ‖ℓ - k‖ ^ (s - d)) by ring]
          rw [ENNReal.ofReal_mul (p := 16 * ‖k‖ ^ 2) (by positivity),
            ENNReal.ofReal_add (p := 2 * (cRiesz d s * ‖ℓ‖ ^ (s - d)) +
              cRiesz d s * ‖ℓ + k‖ ^ (s - d)) (by positivity) (by positivity),
            ENNReal.ofReal_add (p := 2 * (cRiesz d s * ‖ℓ‖ ^ (s - d))) (by positivity)
              (by positivity), ENNReal.ofReal_mul (p := 2) (by norm_num)]

end RieszPoincare.EuclidFourier
