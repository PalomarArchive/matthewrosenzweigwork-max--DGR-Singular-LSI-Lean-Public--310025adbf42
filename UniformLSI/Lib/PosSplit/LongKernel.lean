module

public import Mathlib
public import UniformLSI.Lib.PosSplit.ShortBasic

/-!
# The remainder `K_R`: representation, mean zero and Fourier coefficients

`K_R(x) = κ ∫₀^∞ t^{α/2-1} (1 - w_R(t)) (p_t(x) - 1) dt`.  Fubini on `𝕋^d × (0, ∞)` gives
`K_R ∈ L¹`, `K̂_R(0) = 0` and `K̂_R(k) = κ ∫ t^{α/2-1}(1-w_R(t)) e^{-4π²|k|²t} dt ≥ 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Complex
open scoped ENNReal NNReal

namespace UniformLSI.Lib.PosSplit

open UniformLSI UniformLSI.Lib.Kernel UniformLSI.Lib.Port

noncomputable section

variable {d : ℕ}

theorem one_sub_wR_nonneg {p : ℕ} {R t : ℝ} (ht : 0 < t) : 0 ≤ 1 - wR p R t := by
  linarith [wR_le_one (p := p) (R := R) ht]

theorem one_sub_wR_le_one {p : ℕ} {R t : ℝ} (ht : 0 < t) : 1 - wR p R t ≤ 1 := by
  linarith [wR_nonneg (p := p) (R := R) ht]

/-- `K_R` as a Lebesgue integral over `(0, ∞)`. -/
theorem longKernel_eq_integral (s a : ℝ) (p : ℕ) (R : ℝ) (x : Torus d) :
    longKernel d s a p R x =
      kappa d s a * ∫ u in Set.Ioi 0, (1 - wR p R u) * integrand d s 0 x u := by
  unfold longKernel
  rw [← integral_subtype_comap measurableSet_Ioi]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [integrand, NNReal.coe_zero, add_zero]
  show _ * _ * (hk d (t : ℝ) x - 1) = _
  ring

theorem integrable_long_prod {s : ℝ} (hsd : s < d) (p : ℕ) (R : ℝ) :
    Integrable (fun q : Torus d × ℝ => (1 - wR p R q.2) * integrand d s 0 q.1 q.2)
      ((torusHaar d).prod (volume.restrict (Set.Ioi 0))) := by
  have hG := integrable_integrand_prod d hsd 0
  have e : (torusHaar d).prod (volume.restrict (Set.Ioi 0)) =
      ((torusHaar d).prod (volume : Measure ℝ)).restrict (Set.univ ×ˢ Set.Ioi 0) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  refine hG.norm.mono' ?_ ?_
  · exact (measurable_const.sub (measurable_wR.comp measurable_snd)).aestronglyMeasurable.mul
      (aestronglyMeasurable_integrand_prod s 0)
  · rw [e]
    refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioi) fun q hq => ?_
    have hq2 : 0 < q.2 := hq.2
    rw [norm_mul, Real.norm_of_nonneg (one_sub_wR_nonneg hq2)]
    calc (1 - wR p R q.2) * ‖integrand d s 0 q.1 q.2‖ ≤ 1 * ‖integrand d s 0 q.1 q.2‖ :=
          mul_le_mul_of_nonneg_right (one_sub_wR_le_one hq2) (norm_nonneg _)
      _ = _ := one_mul _

theorem integrable_longKernel {s : ℝ} (a : ℝ) (hsd : s < d) (p : ℕ) (R : ℝ) :
    Integrable (longKernel d s a p R) (torusHaar d) := by
  have h1 := (integrable_long_prod hsd p R (d := d)).integral_prod_left
  have : longKernel d s a p R = fun x => kappa d s a *
      ∫ u in Set.Ioi 0, (1 - wR p R u) * integrand d s 0 x u :=
    funext fun x => longKernel_eq_integral s a p R x
  rw [this]
  exact h1.const_mul _

/-- the Fourier multiplier `κ ∫ t^β (1 - w_R) e^{-4π²|k|²t} dt`. -/
def longCoeff (d : ℕ) (s a : ℝ) (p : ℕ) (R : ℝ) (k : Fin d → ℤ) : ℝ :=
  kappa d s a * ∫ u in Set.Ioi (0 : ℝ),
    u ^ (((d : ℝ) - s) / 2 - 1) * (1 - wR p R u) * Real.exp (-(4 * Real.pi ^ 2 * freqSq k * u))

theorem longCoeff_nonneg {s a : ℝ} (ha : 0 < a) (hsd : s < d) (p : ℕ) (R : ℝ)
    (k : Fin d → ℤ) : 0 ≤ longCoeff d s a p R k := by
  refine mul_nonneg (kappa_nonneg ha hsd) (setIntegral_nonneg measurableSet_Ioi fun u hu => ?_)
  have hu' : 0 < u := hu
  exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hu' _).le (one_sub_wR_nonneg hu'))
    (Real.exp_pos _).le

/-- Fourier coefficients of `K_R`. -/
theorem longKernel_fourierCoeff (s a : ℝ) (hsd : s < d) (p : ℕ) (R : ℝ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => (longKernel d s a p R x : ℂ)) k =
      if k = 0 then 0 else ((longCoeff d s a p R k : ℝ) : ℂ) := by
  set H : Torus d → ℝ → ℂ := fun x u =>
    UnitAddTorus.mFourier (-k) x * (((1 - wR p R u) * integrand d s 0 x u : ℝ) : ℂ) with hH_def
  have hHi : Integrable (Function.uncurry H)
      ((torusHaar d).prod (volume.restrict (Set.Ioi 0))) := by
    have hG := integrable_long_prod hsd p R (d := d)
    refine hG.norm.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
    · exact ((UnitAddTorus.mFourier (-k)).continuous.comp continuous_fst).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((measurable_const.sub (measurable_wR.comp measurable_snd)).aestronglyMeasurable.mul
            (aestronglyMeasurable_integrand_prod s 0)))
    · simp only [Function.uncurry, H, norm_mul, norm_mFourier_apply, one_mul, Complex.norm_real]
      rfl
  have step1 : UnitAddTorus.mFourierCoeff (fun x => (longKernel d s a p R x : ℂ)) k =
      (kappa d s a : ℂ) * ∫ x, (∫ u in Set.Ioi 0, H x u) ∂torusHaar d := by
    rw [mFourierCoeff_eq_integral_torusHaar, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hH_def]
    rw [longKernel_eq_integral, integral_const_mul, integral_complex_ofReal, smul_eq_mul,
      Complex.ofReal_mul]
    ring
  have step2 : ∫ x, (∫ u in Set.Ioi 0, H x u) ∂torusHaar d =
      ∫ u in Set.Ioi 0, (((1 - wR p R u : ℝ) : ℂ) *
        (((u ^ (((d : ℝ) - s) / 2 - 1) : ℝ) : ℂ) *
          ((heatCoeff (u + ((0 : ℝ≥0) : ℝ)) k : ℂ) - if k = 0 then 1 else 0))) := by
    rw [integral_integral_swap hHi]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hp : ∀ x, H x u = ((1 - wR p R u : ℝ) : ℂ) *
        (UnitAddTorus.mFourier (-k) x * (integrand d s 0 x u : ℂ)) := by
      intro x; simp only [hH_def]; push_cast; ring
    simp_rw [hp]
    rw [integral_const_mul, integral_mFourier_mul_integrand s 0 k hu]
  rw [step1, step2]
  split_ifs with hk
  · subst hk
    simp [heatCoeff, freqSq_zero]
  · have hint : ∀ u : ℝ, (((1 - wR p R u : ℝ) : ℂ) *
        (((u ^ (((d : ℝ) - s) / 2 - 1) : ℝ) : ℂ) *
          ((heatCoeff (u + ((0 : ℝ≥0) : ℝ)) k : ℂ) - 0))) =
        ((u ^ (((d : ℝ) - s) / 2 - 1) * (1 - wR p R u) *
          Real.exp (-(4 * Real.pi ^ 2 * freqSq k * u)) : ℝ) : ℂ) := by
      intro u
      rw [sub_zero, heatCoeff]
      simp only [NNReal.coe_zero, add_zero]
      push_cast
      ring
    simp_rw [hint]
    rw [integral_complex_ofReal, longCoeff, Complex.ofReal_mul]

theorem integral_longKernel (s a : ℝ) (hsd : s < d) (p : ℕ) (R : ℝ) :
    ∫ x, longKernel d s a p R x ∂torusHaar d = 0 := by
  have h := longKernel_fourierCoeff (d := d) s a hsd p R 0
  rw [mFourierCoeff_eq_integral_torusHaar] at h
  simp only [neg_zero, ↓reduceIte] at h
  have e : ∀ x : Torus d, UnitAddTorus.mFourier (0 : Fin d → ℤ) x • (longKernel d s a p R x : ℂ) =
      ((longKernel d s a p R x : ℝ) : ℂ) := by
    intro x; simp [UnitAddTorus.mFourier_zero]
  simp_rw [e] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- (2.2): `K_R = g - S_R + M_R` off the collision point. -/
theorem longKernel_eq_off_zero {s a : ℝ} (hd : 2 ≤ d) (hs : 0 ≤ s) (hsd : s < d) (ha : 0 < a) {p : ℕ}
    (hp : ((d : ℝ) - s) / 2 < p) {R : ℝ} (hR : 0 < R) (x : Torus d) (hx : x ≠ 0) :
    longKernel d s a p R x =
      kernel d s a hd hs hsd ha 0 x - shortKernel d s a p R 0 x + shortMass d s a p R := by
  have hB : IntegrableOn (integrand d s 0 x) (Set.Ioi 0) :=
    integrableOn_integrand d hsd 0 x (Or.inr hx)
  have hC : IntegrableOn (fun u : ℝ => u ^ (((d : ℝ) - s) / 2 - 1) * wR p R u) (Set.Ioi 0) :=
    integrableOn_rpow_wR (beta_gt hsd) (beta_lt hp) hR
  have hwB : IntegrableOn (fun u : ℝ => wR p R u * integrand d s 0 x u) (Set.Ioi 0) := by
    refine hB.norm.mono' (measurable_wR.aestronglyMeasurable.mul hB.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    rw [norm_mul, Real.norm_of_nonneg (wR_nonneg hu')]
    calc wR p R u * ‖integrand d s 0 x u‖ ≤ 1 * ‖integrand d s 0 x u‖ :=
          mul_le_mul_of_nonneg_right (wR_le_one hu') (norm_nonneg _)
      _ = _ := one_mul _
  have hnc : ¬ ((0 : ℝ≥0) = 0 ∧ x = 0) := fun h => hx h.2
  rw [longKernel_eq_integral, kernel_eq_integral d s a hd hs hsd ha 0 hnc, shortKernel_eq hnc,
    shortMass, (integrable_integral_shortKernel (by omega) hsd hp hR 0).2]
  have e1 : ∀ u : ℝ, (1 - wR p R u) * integrand d s 0 x u =
      integrand d s 0 x u - wR p R u * integrand d s 0 x u := fun u => by ring
  have e2 : ∀ u : ℝ, shortIntegrand d s p R 0 x u =
      wR p R u * integrand d s 0 x u + u ^ (((d : ℝ) - s) / 2 - 1) * wR p R u := by
    intro u; simp only [shortIntegrand, integrand, NNReal.coe_zero, add_zero]; ring
  simp_rw [e1, e2]
  rw [integral_sub hB hwB, integral_add hwB hC]
  unfold kappa
  ring

/-! ### the lower bound (2.4) -/

/-- the dominating function for the negative part. -/
def negMaj (d : ℕ) (s : ℝ) (u : ℝ) : ℝ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun u => u ^ (((d : ℝ) - s) / 2 - 1)) u +
    (∑' k : Fin d → ℤ, tailCoeff (d := d) 1 k) * Real.exp (4 * Real.pi ^ 2) *
      (u ^ (((d : ℝ) - s) / 2 - 1) * Real.exp (-(4 * Real.pi ^ 2 * u)))

theorem integrableOn_negMaj {s : ℝ} (hsd : s < d) : IntegrableOn (negMaj d s) (Set.Ioi 0) := by
  have hβ := beta_gt hsd
  have h1 : IntegrableOn (fun u : ℝ => u ^ (((d : ℝ) - s) / 2 - 1)) (Set.Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' hβ
  have h2 : IntegrableOn ((Set.Ioc (0 : ℝ) 1).indicator
      (fun u => u ^ (((d : ℝ) - s) / 2 - 1))) (Set.Ioi 0) :=
    (h1.integrable_indicator measurableSet_Ioc).integrableOn
  have h3 := (integrableOn_rpow_mul_exp hβ (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2)).const_mul
    ((∑' k : Fin d → ℤ, tailCoeff (d := d) 1 k) * Real.exp (4 * Real.pi ^ 2))
  unfold negMaj
  exact h2.add h3

theorem negMaj_nonneg {s : ℝ} (u : ℝ) (hu : 0 < u) : 0 ≤ negMaj d s u := by
  unfold negMaj
  have hT : 0 ≤ ∑' k : Fin d → ℤ, tailCoeff (d := d) 1 k := tsum_nonneg (tailCoeff_nonneg 1)
  have hp : 0 < u ^ (((d : ℝ) - s) / 2 - 1) := Real.rpow_pos_of_pos hu _
  refine add_nonneg (Set.indicator_nonneg (fun v hv => (Real.rpow_pos_of_pos hv.1 _).le) u) ?_
  positivity

/-- the integrand of `K_R` is bounded below by `-negMaj`, uniformly in `x`. -/
theorem long_integrand_ge {s : ℝ} (p : ℕ) (R : ℝ) (x : Torus d) {u : ℝ} (hu : 0 < u) :
    -negMaj d s u ≤ (1 - wR p R u) * integrand d s 0 x u := by
  have hp : 0 < u ^ (((d : ℝ) - s) / 2 - 1) := Real.rpow_pos_of_pos hu _
  have h1 := one_sub_wR_nonneg (p := p) (R := R) hu
  have h2 := one_sub_wR_le_one (p := p) (R := R) hu
  have hT : 0 ≤ ∑' k : Fin d → ℤ, tailCoeff (d := d) 1 k := tsum_nonneg (tailCoeff_nonneg 1)
  have hpos := hk_pos (d := d) (by simpa using hu : 0 < u + ((0 : ℝ≥0) : ℝ)) x
  have hex : 0 ≤ Real.exp (-(4 * Real.pi ^ 2 * u)) := (Real.exp_pos _).le
  simp only [NNReal.coe_zero, add_zero] at hpos
  unfold integrand negMaj
  simp only [NNReal.coe_zero, add_zero]
  by_cases hu1 : u ≤ 1
  · have hm : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu, hu1⟩
    rw [Set.indicator_of_mem hm]
    have h3 : 0 ≤ (∑' k : Fin d → ℤ, tailCoeff (d := d) 1 k) * Real.exp (4 * Real.pi ^ 2) *
        (u ^ (((d : ℝ) - s) / 2 - 1) * Real.exp (-(4 * Real.pi ^ 2 * u))) := by positivity
    have h4 : -(u ^ (((d : ℝ) - s) / 2 - 1)) ≤
        (1 - wR p R u) * (u ^ (((d : ℝ) - s) / 2 - 1) * (hk d u x - 1)) := by
      have : -(1 - wR p R u) * u ^ (((d : ℝ) - s) / 2 - 1) ≤
          (1 - wR p R u) * (u ^ (((d : ℝ) - s) / 2 - 1) * (hk d u x - 1)) := by
        have : (1 - wR p R u) * u ^ (((d : ℝ) - s) / 2 - 1) * 1 ≥ 0 := by positivity
        nlinarith [mul_nonneg (mul_nonneg h1 hp.le) hpos.le]
      nlinarith [mul_nonneg h1 hp.le]
    linarith
  · rw [Set.indicator_of_notMem (fun h => hu1 h.2), zero_add]
    have hu1' : 1 ≤ u := le_of_lt (not_le.mp hu1)
    have hb := (abs_hk_sub_one_le (d := d) hu x).trans (tsum_tailCoeff_le one_pos hu1')
    have hb2 : |hk d u x - 1| ≤ (∑' k : Fin d → ℤ, tailCoeff (d := d) 1 k) *
        Real.exp (4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2 * u)) := by
      refine hb.trans (le_of_eq ?_)
      rw [show -(4 * Real.pi ^ 2 * (u - 1)) = 4 * Real.pi ^ 2 + -(4 * Real.pi ^ 2 * u) by ring,
        Real.exp_add]
      ring
    have h5 : hk d u x - 1 ≥ -(|hk d u x - 1|) := neg_abs_le _
    have h6 : (1 - wR p R u) * (u ^ (((d : ℝ) - s) / 2 - 1) * (hk d u x - 1)) ≥
        -(u ^ (((d : ℝ) - s) / 2 - 1) * |hk d u x - 1|) := by
      have h7 : u ^ (((d : ℝ) - s) / 2 - 1) * (hk d u x - 1) ≥
          -(u ^ (((d : ℝ) - s) / 2 - 1) * |hk d u x - 1|) := by nlinarith
      have h8 : 0 ≤ u ^ (((d : ℝ) - s) / 2 - 1) * |hk d u x - 1| := by positivity
      nlinarith [mul_nonneg h1 (by linarith : 0 ≤ u ^ (((d : ℝ) - s) / 2 - 1) * (hk d u x - 1) +
        u ^ (((d : ℝ) - s) / 2 - 1) * |hk d u x - 1|)]
    have h9 : u ^ (((d : ℝ) - s) / 2 - 1) * |hk d u x - 1| ≤
        (∑' k : Fin d → ℤ, tailCoeff (d := d) 1 k) * Real.exp (4 * Real.pi ^ 2) *
          (u ^ (((d : ℝ) - s) / 2 - 1) * Real.exp (-(4 * Real.pi ^ 2 * u))) := by
      calc u ^ (((d : ℝ) - s) / 2 - 1) * |hk d u x - 1|
          ≤ u ^ (((d : ℝ) - s) / 2 - 1) * ((∑' k : Fin d → ℤ, tailCoeff (d := d) 1 k) *
            Real.exp (4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2 * u))) :=
            mul_le_mul_of_nonneg_left hb2 hp.le
        _ = _ := by ring
    linarith

/-- the constant `c₀` of (2.4). -/
def c0Const (d : ℕ) (s a : ℝ) : ℝ := kappa d s a * ∫ u in Set.Ioi (0 : ℝ), negMaj d s u

theorem c0Const_nonneg {s a : ℝ} (ha : 0 < a) (hsd : s < d) : 0 ≤ c0Const d s a :=
  mul_nonneg (kappa_nonneg ha hsd) (setIntegral_nonneg measurableSet_Ioi fun u hu =>
    negMaj_nonneg u hu)

theorem longKernel_ge {s a : ℝ} (ha : 0 < a) (hsd : s < d) (p : ℕ) (R : ℝ) (x : Torus d) :
    -c0Const d s a ≤ longKernel d s a p R x := by
  rw [longKernel_eq_integral, c0Const, neg_mul_eq_mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (kappa_nonneg ha hsd)
  by_cases hI : IntegrableOn (fun u => (1 - wR p R u) * integrand d s 0 x u) (Set.Ioi 0)
  · rw [← integral_neg]
    exact setIntegral_mono_on (integrableOn_negMaj hsd).neg hI measurableSet_Ioi
      (fun u hu => long_integrand_ge p R x hu)
  · rw [integral_undef hI]
    have := setIntegral_nonneg (μ := volume) measurableSet_Ioi
      (fun u (hu : u ∈ Set.Ioi (0 : ℝ)) => negMaj_nonneg (d := d) (s := s) u hu)
    linarith

/-- (2.4). -/
theorem long_bounds' {s a : ℝ} (ha : 0 < a) (hsd : s < d) (p : ℕ) (R : ℝ) :
    (∀ x, -c0Const d s a ≤ longKernel d s a p R x) ∧
      ∫ x, |longKernel d s a p R x| ∂torusHaar d ≤ 2 * c0Const d s a := by
  refine ⟨longKernel_ge ha hsd p R, ?_⟩
  have hi := integrable_longKernel a hsd p R (d := d)
  have hc := c0Const_nonneg (d := d) (s := s) ha hsd
  calc ∫ x, |longKernel d s a p R x| ∂torusHaar d
      ≤ ∫ x, (longKernel d s a p R x + 2 * c0Const d s a) ∂torusHaar d := by
        refine integral_mono hi.abs (hi.add (integrable_const _)) fun x => ?_
        have := longKernel_ge ha hsd p R x
        rcases abs_cases (longKernel d s a p R x) with h | h <;> linarith [h.1]
    _ = 2 * c0Const d s a := by
        rw [integral_add hi (integrable_const _), integral_longKernel s a hsd p R]
        simp

end

end UniformLSI.Lib.PosSplit
