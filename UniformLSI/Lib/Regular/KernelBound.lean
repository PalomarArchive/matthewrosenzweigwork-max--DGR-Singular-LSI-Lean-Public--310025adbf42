module

public import Mathlib
public import UniformLSI.Lib.Regular.Weight
public import UniformLSI.Lib.Kernel.Fubini
public import UniformLSI.Lib.Kernel.ThetaBounds
public import UniformLSI.Lib.Kernel.HeatBounds
public import UniformLSI.Lib.Kernel.Integrable

/-!
# Pointwise bounds for the kernels

* Gaussian upper bound `p_t(x) ≤ K t^{-d/2} e^{-S(x)/(8t)}` for `0 < t ≤ 1`.
* Coulomb exponent (`s = d - 2`): `g(x) ≤ K₁ S(x)^{1-m} + K₂` for `m ≥ d/2`, `m > 1`.
* Riesz exponents with `s + 2 < d`: `g_s ≤ g_{s+2} + C`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace UniformLSI.Lib.Regular

open UniformLSI UniformLSI.Lib.Kernel

variable {d : ℕ}

/-! ### One-dimensional Gaussian bound -/

/-- Uniform constant for the shifted Gaussian sums. -/
noncomputable def gaussB : ℝ :=
  Real.exp (1 / 32) * ∑' n : ℤ, Real.exp (-(((0 : ℝ) - n) ^ 2 / 16))

theorem gaussB_nonneg : 0 ≤ gaussB :=
  mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => (Real.exp_pos _).le)

theorem tsum_shift_le {r : ℝ} (hr : |r| ≤ 1 / 2) :
    ∑' n : ℤ, Real.exp (-((r - n) ^ 2 / 8)) ≤ gaussB := by
  have hs2 := summable_gauss_shift r (by norm_num : (0 : ℝ) < 8)
  have hs0 := summable_gauss_shift 0 (by norm_num : (0 : ℝ) < 16)
  rw [gaussB, ← tsum_mul_left]
  refine hs2.tsum_le_tsum (fun n => ?_) (hs0.mul_left _)
  rw [← Real.exp_add, Real.exp_le_exp]
  have hr2 : r ^ 2 ≤ 1 / 4 := by
    have := sq_abs r
    nlinarith [abs_nonneg r]
  nlinarith [sq_nonneg (2 * r - n)]

theorem theta1R_le_gauss {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {r : ℝ} (hr : |r| ≤ 1 / 2) :
    theta1R t r ≤ gaussB / Real.sqrt (4 * Real.pi * t) * Real.exp (-(r ^ 2 / (8 * t))) := by
  rw [theta1R_eq ht]
  have hs1 := summable_gauss_shift r (by positivity : (0 : ℝ) < 4 * t)
  have hs2 := summable_gauss_shift r (by norm_num : (0 : ℝ) < 8)
  have hsum : ∑' n : ℤ, Real.exp (-((r - n) ^ 2 / (4 * t))) ≤
      Real.exp (-(r ^ 2 / (8 * t))) * ∑' n : ℤ, Real.exp (-((r - n) ^ 2 / 8)) := by
    rw [← tsum_mul_left]
    refine hs1.tsum_le_tsum (fun n => ?_) (hs2.mul_left _)
    rw [← Real.exp_add, Real.exp_le_exp]
    have key : r ^ 2 ≤ (r - n) ^ 2 := by
      have hr' := abs_le.mp hr
      rcases lt_trichotomy n 0 with hn | hn | hn
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        nlinarith
      · simp [hn]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
    have e1 : r ^ 2 / (8 * t) ≤ (r - n) ^ 2 / (8 * t) := by gcongr
    have e2 : (r - n) ^ 2 / 8 ≤ (r - n) ^ 2 / (8 * t) := by
      gcongr
      linarith
    have e3 : (r - n) ^ 2 / (4 * t) = (r - n) ^ 2 / (8 * t) + (r - n) ^ 2 / (8 * t) := by
      field_simp
      ring
    linarith
  have hpos : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.2 (by positivity)
  calc 1 / Real.sqrt (4 * Real.pi * t) * ∑' n : ℤ, Real.exp (-((r - n) ^ 2 / (4 * t)))
      ≤ 1 / Real.sqrt (4 * Real.pi * t) *
          (Real.exp (-(r ^ 2 / (8 * t))) * gaussB) := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_left (tsum_shift_le hr) (Real.exp_pos _).le)
    _ = _ := by ring

/-! ### Gaussian bound for the heat kernel -/

theorem hk_le_gauss {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (x : Torus d) :
    hk d t x ≤ (gaussB / Real.sqrt (4 * Real.pi * t)) ^ d *
      Real.exp (-(sDist x / (8 * t))) := by
  choose r hr hr2 using fun j => exists_lift (x j)
  rw [← heatKernel_eq_hk ⟨t, ht⟩, heatKernel_eq_prod]
  have h1 : ∏ j, theta1R t (x j) ≤
      ∏ j, (gaussB / Real.sqrt (4 * Real.pi * t) * Real.exp (-(r j ^ 2 / (8 * t)))) := by
    refine Finset.prod_le_prod₀ (fun j _ => (theta1R_pos ht _).le) fun j _ => ?_
    rw [← hr j]
    exact theta1R_le_gauss ht ht1 (hr2 j)
  refine h1.trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (div_nonneg gaussB_nonneg
    (Real.sqrt_nonneg _)) _)
  rw [Real.exp_le_exp, Finset.sum_neg_distrib, neg_le_neg_iff, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (sDist_le_sum_sq x r hr) (by positivity)

/-! ### A Gamma integral -/

theorem integral_rpow_exp_inv {m σ : ℝ} (hm : 1 < m) (hσ : 0 < σ) :
    IntegrableOn (fun u : ℝ => u ^ (-m) * Real.exp (-(σ / u))) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi 0, u ^ (-m) * Real.exp (-(σ / u)) = (1 / σ) ^ (m - 1) * Real.Gamma (m - 1) := by
  set f : ℝ → ℝ := fun y => y ^ ((m - 1) - 1) * Real.exp (-(σ * y)) with hf
  have hfi : IntegrableOn f (Set.Ioi 0) := integrableOn_rpow_mul_exp (by linarith) hσ
  have heq : Set.EqOn (fun u : ℝ => u ^ (-m) * Real.exp (-(σ / u)))
      (fun x => (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • f (x ^ (-1 : ℝ))) (Set.Ioi 0) := by
    intro u hu
    have hu' : 0 < u := hu
    simp only [hf, smul_eq_mul, abs_neg, abs_one, one_mul, Real.rpow_neg_one]
    rw [Real.inv_rpow hu'.le, ← Real.rpow_neg hu'.le, ← mul_assoc, ← Real.rpow_add hu',
      ← div_eq_mul_inv]
    congr 2
    ring
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  refine ⟨((integrableOn_Ioi_comp_rpow_iff f hne).2 hfi).congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_comp_rpow_Ioi f hne, hf,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hσ]

/-! ### Coulomb exponent -/

theorem one_div_sqrt_pow_le {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) {m : ℝ} (hmd : (d : ℝ) / 2 ≤ m) :
    (1 / Real.sqrt u) ^ d ≤ u ^ (-m) := by
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hu.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hu.le]
  exact Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith)

theorem coulomb_kernel_bound (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (hcoul : s = (d : ℝ) - 2) {m : ℝ} (hm1 : 1 < m) (hmd : (d : ℝ) / 2 ≤ m) :
    ∃ K1 K2 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧ ∀ x : Torus d, x ≠ 0 →
      kernel d s a hd hs hsd ha 0 x ≤ K1 * sDist x ^ (1 - m) + K2 := by
  set K0 : ℝ := (gaussB / Real.sqrt (4 * Real.pi)) ^ d with hK0
  have hK00 : 0 ≤ K0 := pow_nonneg (div_nonneg gaussB_nonneg (Real.sqrt_nonneg _)) _
  set T := ∑' k, tailCoeff (d := d) 1 k with hT
  have hT0 : 0 ≤ T := tsum_nonneg (tailCoeff_nonneg 1)
  set c : ℝ := 4 * Real.pi ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hI2 : IntegrableOn (fun u : ℝ => Real.exp (-c * u)) (Set.Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hc0
  set I2 := ∫ u in Set.Ioi 0, Real.exp (-c * u) with hI2def
  have hI20 : 0 ≤ I2 := setIntegral_nonneg measurableSet_Ioi fun u _ => (Real.exp_pos _).le
  have hG : 0 < Real.Gamma (m - 1) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨a * K0 * ((8 : ℝ) ^ (m - 1) * Real.Gamma (m - 1)), a * (T * Real.exp c * I2),
    by positivity, by positivity, fun x hx => ?_⟩
  have hS := sDist_pos hx
  set σ := sDist x / 8 with hσ
  have hσ0 : 0 < σ := by positivity
  rw [kernel_eq_integral d s a hd hs hsd ha 0 (fun h => hx h.2)]
  have hα : ((d : ℝ) - s) / 2 = 1 := by rw [hcoul]; ring
  rw [hα, Real.Gamma_one, div_one]
  have hint := integrableOn_integrand d hsd 0 x (Or.inr hx)
  obtain ⟨hJi, hJ⟩ := integral_rpow_exp_inv hm1 hσ0
  have hBf : IntegrableOn (fun u => K0 * (u ^ (-m) * Real.exp (-(σ / u))) +
      T * Real.exp c * Real.exp (-c * u)) (Set.Ioi 0) :=
    (hJi.const_mul K0).add (hI2.const_mul _)
  have hle : ∀ u ∈ Set.Ioi (0 : ℝ), integrand d s 0 x u ≤
      K0 * (u ^ (-m) * Real.exp (-(σ / u))) + T * Real.exp c * Real.exp (-c * u) := by
    intro u hu
    have hu' : 0 < u := hu
    have hB1 : 0 ≤ K0 * (u ^ (-m) * Real.exp (-(σ / u))) :=
      mul_nonneg hK00 (mul_nonneg (Real.rpow_nonneg hu'.le _) (Real.exp_pos _).le)
    have hB2 : 0 ≤ T * Real.exp c * Real.exp (-c * u) := by positivity
    rw [integrand, hα, sub_self, Real.rpow_zero, one_mul, NNReal.coe_zero, add_zero]
    rcases le_or_gt u 1 with hu1 | hu1
    · have h1 := hk_le_gauss hu' hu1 x
      have e : gaussB / Real.sqrt (4 * Real.pi * u) =
          gaussB / Real.sqrt (4 * Real.pi) * (1 / Real.sqrt u) := by
        rw [Real.sqrt_mul (by positivity) u]
        field_simp
      rw [e, mul_pow, ← hK0] at h1
      have h2 := one_div_sqrt_pow_le hu' hu1 hmd
      have e2 : sDist x / (8 * u) = σ / u := by rw [hσ, div_div]
      rw [e2] at h1
      have h3 : K0 * (1 / Real.sqrt u) ^ d * Real.exp (-(σ / u)) ≤
          K0 * (u ^ (-m) * Real.exp (-(σ / u))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) hK00
      linarith
    · have h1 : hk d u x - 1 ≤ |hk d u x - 1| := le_abs_self _
      have h2 := abs_hk_sub_one_le hu' x
      have h3 := tsum_tailCoeff_le (d := d) one_pos hu1.le
      rw [← hT, exp_shift, ← hc] at h3
      have e : Real.exp (-c * u) = Real.exp (-(c * u)) := by rw [neg_mul]
      rw [e]
      nlinarith
  have hmono := setIntegral_mono_on hint hBf measurableSet_Ioi hle
  rw [integral_add (hJi.const_mul K0) (hI2.const_mul _), integral_const_mul,
    integral_const_mul, hJ] at hmono
  have hpow : (1 / σ) ^ (m - 1) = (8 : ℝ) ^ (m - 1) * sDist x ^ (1 - m) := by
    rw [hσ, one_div_div, Real.div_rpow (by norm_num) hS.le, div_eq_mul_inv,
      ← Real.rpow_neg hS.le, neg_sub]
  rw [hpow] at hmono
  calc a * ∫ u in Set.Ioi 0, integrand d s 0 x u
      ≤ a * (K0 * ((8 : ℝ) ^ (m - 1) * sDist x ^ (1 - m) * Real.Gamma (m - 1)) +
          T * Real.exp c * I2) := mul_le_mul_of_nonneg_left hmono ha.le
    _ = a * K0 * ((8 : ℝ) ^ (m - 1) * Real.Gamma (m - 1)) * sDist x ^ (1 - m) +
          a * (T * Real.exp c * I2) := by ring

/-! ### Riesz exponents: `g_s ≤ g_{s+2} + C` -/

theorem kernel_zero_zero (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a) :
    kernel d s a hd hs hsd ha 0 0 = 0 := by
  simp [kernel]

theorem riesz_pointwise {T0 g1 g2 ST u P h E : ℝ} (hT00 : 0 < T0) (hg10 : 0 < g1)
    (hg20 : 0 < g2) (hg12 : g1 * T0 = g2) (hST0 : 0 ≤ ST) (hu : 0 < u) (hP0 : 0 < P)
    (hh1 : -1 ≤ h) (hh2 : T0 < u → h ≤ ST * E) (hE1 : u ≤ T0 → 1 ≤ E) (hE0 : 0 < E) :
    g1 * (P * u * h) - g2 * (P * h) ≤ E * P * g2 + E * ST * P * u * g1 := by
  have hW : g1 * (P * u * h) - g2 * (P * h) = P * g1 * (u - T0) * h := by
    rw [← hg12]; ring
  rw [hW]
  have hPg1 : 0 < P * g1 := mul_pos hP0 hg10
  rcases le_or_gt u T0 with huT | huT
  · have hW0 : P * g1 * (u - T0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hPg1.le (by linarith)
    have h1 : P * g1 * (u - T0) * h ≤ -(P * g1 * (u - T0)) := by nlinarith
    have h2 : -(P * g1 * (u - T0)) ≤ P * g2 := by
      rw [← hg12]
      have : P * g1 * u ≥ 0 := mul_nonneg hPg1.le hu.le
      nlinarith
    have h3 : P * g2 ≤ E * P * g2 := by
      have := hE1 huT
      have : 0 < P * g2 := mul_pos hP0 hg20
      nlinarith
    have h4 : 0 ≤ E * ST * P * u * g1 := by positivity
    linarith
  · have hW0 : 0 ≤ P * g1 * (u - T0) := mul_nonneg hPg1.le (by linarith)
    have h1 : P * g1 * (u - T0) * h ≤ P * g1 * (u - T0) * (ST * E) :=
      mul_le_mul_of_nonneg_left (hh2 huT) hW0
    have h2 : P * g1 * (u - T0) * (ST * E) ≤ P * g1 * u * (ST * E) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hPg1.le)
        (mul_nonneg hST0 hE0.le)
    have h3 : 0 ≤ E * P * g2 := by positivity
    have h4 : P * g1 * u * (ST * E) = E * ST * P * u * g1 := by ring
    linarith

theorem riesz_kernel_step (s a : ℝ) (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a)
    (hs2 : 0 ≤ s + 2) (hsd2 : s + 2 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Torus d,
      kernel d s a hd hs hsd ha 0 x ≤ kernel d (s + 2) a hd hs2 hsd2 ha 0 x + C := by
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℝ, T0 = ((d : ℝ) - s) / 2 - 1 := ⟨_, rfl⟩
  have hT00 : 0 < T0 := by rw [hT0]; linarith
  have hα : ((d : ℝ) - s) / 2 = T0 + 1 := by rw [hT0]; ring
  have hα2 : ((d : ℝ) - (s + 2)) / 2 = T0 := by rw [hT0]; ring
  have hΓ1 : 0 < Real.Gamma T0 := Real.Gamma_pos_of_pos hT00
  have hΓα : Real.Gamma (T0 + 1) = T0 * Real.Gamma T0 := Real.Gamma_add_one hT00.ne'
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℝ, g1 = 1 / Real.Gamma (T0 + 1) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : ℝ, g2 = 1 / Real.Gamma T0 := ⟨_, rfl⟩
  have hg10 : 0 < g1 := by rw [hg1, hΓα]; positivity
  have hg20 : 0 < g2 := by rw [hg2]; positivity
  have hg12 : g1 * T0 = g2 := by
    rw [hg1, hg2, hΓα]; field_simp
  obtain ⟨ST, hST⟩ : ∃ ST : ℝ, ST = ∑' k, tailCoeff (d := d) T0 k := ⟨_, rfl⟩
  have hST0 : 0 ≤ ST := by rw [hST]; exact tsum_nonneg (tailCoeff_nonneg T0)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 4 * Real.pi ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hi1 : IntegrableOn (fun u : ℝ => u ^ (T0 - 1) * Real.exp (-(c * u))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp (by linarith) hc0
  have hi2 : IntegrableOn (fun u : ℝ => u ^ T0 * Real.exp (-(c * u))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp (by linarith) hc0
  obtain ⟨Bf, hBf⟩ : ∃ Bf : ℝ → ℝ, Bf = fun u =>
      Real.exp (c * T0) * g2 * (u ^ (T0 - 1) * Real.exp (-(c * u))) +
        Real.exp (c * T0) * ST * g1 * (u ^ T0 * Real.exp (-(c * u))) := ⟨_, rfl⟩
  have hBfi : IntegrableOn Bf (Set.Ioi 0) := by
    rw [hBf]; exact (hi1.const_mul _).add (hi2.const_mul _)
  have hBf0 : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ Bf u := fun u hu => by
    have hu' : 0 < u := hu
    have h1 := Real.rpow_nonneg hu'.le (T0 - 1)
    have h2 := Real.rpow_nonneg hu'.le T0
    rw [hBf]
    have := Real.exp_pos (c * T0)
    have := Real.exp_pos (-(c * u))
    positivity
  have hC0 : 0 ≤ a * ∫ u in Set.Ioi 0, Bf u :=
    mul_nonneg ha.le (setIntegral_nonneg measurableSet_Ioi hBf0)
  refine ⟨a * ∫ u in Set.Ioi 0, Bf u, hC0, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx
    rw [kernel_zero_zero, kernel_zero_zero, zero_add]
    exact hC0
  rw [kernel_eq_integral d s a hd hs hsd ha 0 (fun h => hx h.2),
    kernel_eq_integral d (s + 2) a hd hs2 hsd2 ha 0 (fun h => hx h.2), hα2, hα]
  have i1 := integrableOn_integrand d hsd 0 x (Or.inr hx)
  have i2 := integrableOn_integrand d hsd2 0 x (Or.inr hx)
  have hle : ∀ u ∈ Set.Ioi (0 : ℝ),
      g1 * integrand d s 0 x u - g2 * integrand d (s + 2) 0 x u ≤ Bf u := by
    intro u hu
    have hu' : 0 < u := hu
    have eI1 : integrand d s 0 x u = u ^ (T0 - 1) * u * (hk d u x - 1) := by
      rw [integrand, hα, NNReal.coe_zero, add_zero, add_sub_cancel_right,
        Real.rpow_sub_one hu'.ne', div_mul_cancel₀ _ hu'.ne']
    have eI2 : integrand d (s + 2) 0 x u = u ^ (T0 - 1) * (hk d u x - 1) := by
      rw [integrand, hα2, NNReal.coe_zero, add_zero]
    have eB : Bf u = Real.exp (c * T0) * Real.exp (-(c * u)) * u ^ (T0 - 1) * g2 +
        Real.exp (c * T0) * Real.exp (-(c * u)) * ST * u ^ (T0 - 1) * u * g1 := by
      have : u ^ T0 = u ^ (T0 - 1) * u := by
        rw [Real.rpow_sub_one hu'.ne', div_mul_cancel₀ _ hu'.ne']
      rw [hBf]; simp only; rw [this]; ring
    rw [eI1, eI2, eB]
    have hhk := hk_pos hu' x
    refine riesz_pointwise hT00 hg10 hg20 hg12 hST0 hu' (Real.rpow_pos_of_pos hu' _)
      (by linarith) (fun huT => ?_) (fun huT => ?_) (by positivity)
    · have a1 : hk d u x - 1 ≤ |hk d u x - 1| := le_abs_self _
      have a2 := abs_hk_sub_one_le hu' x
      have a3 := tsum_tailCoeff_le (d := d) hT00 huT.le
      rw [← hST] at a3
      have e : Real.exp (-(4 * Real.pi ^ 2 * (u - T0))) =
          Real.exp (c * T0) * Real.exp (-(c * u)) := by
        rw [← Real.exp_add, hc]; congr 1; ring
      rw [e] at a3
      linarith
    · rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
  have i12 : IntegrableOn (fun u => g1 * integrand d s 0 x u - g2 * integrand d (s + 2) 0 x u)
      (Set.Ioi 0) := (i1.const_mul g1).sub (i2.const_mul g2)
  have hmono := setIntegral_mono_on i12 hBfi measurableSet_Ioi hle
  rw [integral_sub (i1.const_mul g1) (i2.const_mul g2), integral_const_mul,
    integral_const_mul] at hmono
  have e1 : a / Real.Gamma (T0 + 1) = a * g1 := by rw [hg1]; ring
  have e2 : a / Real.Gamma T0 = a * g2 := by rw [hg2]; ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hmono ha.le
  linarith

end UniformLSI.Lib.Regular

end
