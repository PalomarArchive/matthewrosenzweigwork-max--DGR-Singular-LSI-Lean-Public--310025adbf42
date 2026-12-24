module

public import RieszPoincare.Providers.Ann.Statement
public import RieszPoincare.Providers.PeriodicBulk.RieszPSD

@[expose] public section

/-!
# Fourier coefficients of the periodic Riesz kernel (`eq:periodic-kernel`, L64–L67)

`ĝ(0) = 0` and `ĝ(k) = a (2π|k|)^{s-d}` for `k ≠ 0`, for `g = RieszKernel d s a 0`,
`0 < s < d`.  Route: heat subordination `g = a/Γ(p/2) ∫_0^∞ t^{p/2-1}(H_t - 1) dt`
(`p = d - s`), Fubini (the `L¹` heat bounds `‖H_t - 1‖₁ ≤ 2`, `≤ θ e^{1-t}` of `RieszPSD`), the
heat coefficients `Ĥ_t(k) = e^{-4π²t|k|²}`, and the Gamma integral.
-/

open MeasureTheory Set Filter Real

namespace RieszPoincare.Providers.Ann

open RieszPoincare.Providers.PeriodicBulk RieszPoincare.Providers.TorusPair

variable {d : ℕ}

lemma volume_eq_pi_haar :
    (volume : Measure (UnitAddTorus (Fin d))) =
      Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle (T := (1 : ℝ))) := by
  change Measure.pi (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ)))) = _
  congr 1
  funext j
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

/-- Mathlib's `mFourierCoeff` (normalised Haar measure) against the ambient `volume`. -/
lemma mFourierCoeff_eq (f : UnitAddTorus (Fin d) → ℂ) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f n = ∫ x, UnitAddTorus.mFourier (-n) x * f x := by
  rw [UnitAddTorus.mFourierCoeff, volume_eq_pi_haar]
  rfl

lemma integral_mFourier (k : Fin d → ℤ) :
    ∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier k x = if k = 0 then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d))) (-k) 0
  simp only [ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg,
    ← UnitAddTorus.mFourier_add, neg_neg, zero_add, neg_eq_zero] at h
  rw [volume_eq_pi_haar]
  exact h

lemma norm_mFourier_apply (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp [UnitAddTorus.mFourier, fourier_apply, norm_prod, Circle.norm_coe]

/-- Heat coefficient `e^{-4π²t|k|²}`. -/
noncomputable def heatCoeff (d : ℕ) (t : ℝ) (k : Fin d → ℤ) : ℝ :=
  Real.exp (-(4 * Real.pi ^ 2 * t) * ∑ j, (k j : ℝ) ^ 2)

lemma heatTerm_eq (t : ℝ) (x : UnitAddTorus (Fin d)) (k : Fin d → ℤ) :
    heatTerm d t x k = heatCoeff d t k * (UnitAddTorus.mFourier k x).re := by
  unfold heatTerm heatCoeff
  rw [heat_cos_eq_re]
  ring_nf

lemma heatCoeff_summable (t : ℝ) (ht : 0 < t) : Summable (heatCoeff d t) :=
  gaussLattice_summable d (4 * Real.pi ^ 2 * t) (by positivity)

lemma heatCoeff_neg (t : ℝ) (k : Fin d → ℤ) : heatCoeff d t (-k) = heatCoeff d t k := by
  simp [heatCoeff]

/-- The heat kernel as a complex Fourier series. -/
lemma heat_complex_series (t : ℝ) (ht : 0 < t) (x : UnitAddTorus (Fin d)) :
    (HeatKernel d t x : ℂ) = ∑' k, (heatCoeff d t k : ℂ) * UnitAddTorus.mFourier k x := by
  have hs : Summable (fun k => (heatCoeff d t k : ℂ) * UnitAddTorus.mFourier k x) := by
    refine Summable.of_norm_bounded (heatCoeff_summable (d := d) t ht) fun k => ?_
    rw [norm_mul, norm_mFourier_apply, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_of_pos (Real.exp_pos _)).le
  set S := ∑' k, (heatCoeff d t k : ℂ) * UnitAddTorus.mFourier k x
  have hconj : (starRingEnd ℂ) S = S := by
    simp only [S]
    rw [Complex.conj_tsum]
    have he : (fun k : Fin d → ℤ => (starRingEnd ℂ) ((heatCoeff d t k : ℂ) *
        UnitAddTorus.mFourier k x)) =
        fun k => (heatCoeff d t (-k) : ℂ) * UnitAddTorus.mFourier (-k) x := by
      funext k
      rw [map_mul, Complex.conj_ofReal, heatCoeff_neg, UnitAddTorus.mFourier_neg]
    rw [he]
    exact (Equiv.neg (Fin d → ℤ)).tsum_eq (fun k => (heatCoeff d t k : ℂ) *
      UnitAddTorus.mFourier k x)
  have hre : S.re = HeatKernel d t x := by
    rw [heatKernel_eq_tsum, Complex.re_tsum hs]
    refine tsum_congr fun k => ?_
    rw [heatTerm_eq, Complex.re_ofReal_mul]
  apply Complex.ext
  · rw [Complex.ofReal_re, hre]
  · rw [Complex.ofReal_im]
    have := congrArg Complex.im hconj
    rw [Complex.conj_im] at this
    linarith

/-- `Ĥ_t(l) = e^{-4π²t|l|²}`. -/
lemma heat_fourier (t : ℝ) (ht : 0 < t) (l : Fin d → ℤ) :
    ∫ x, UnitAddTorus.mFourier (-l) x * (HeatKernel d t x : ℂ) = (heatCoeff d t l : ℂ) := by
  classical
  haveI := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set F := fun (k : Fin d → ℤ) (y : UnitAddTorus (Fin d)) =>
    UnitAddTorus.mFourier (-l) y * ((heatCoeff d t k : ℂ) * UnitAddTorus.mFourier k y)
  have hi : ∀ k, Integrable (F k) volume := fun k =>
    ((UnitAddTorus.mFourier (-l)).continuous.mul
      (continuous_const.mul (UnitAddTorus.mFourier k).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : Summable (fun k => ∫ y, ‖F k y‖) := by
    refine (heatCoeff_summable (d := d) t ht).of_nonneg_of_le
      (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
    calc (∫ y, ‖F k y‖) = ∫ _y : UnitAddTorus (Fin d), heatCoeff d t k := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only [F, norm_mul, norm_mFourier_apply, Complex.norm_real, Real.norm_eq_abs,
            one_mul, mul_one]
          exact abs_of_pos (Real.exp_pos _)
      _ = heatCoeff d t k := by simp
    exact le_rfl
  have hm : ∀ k, (∫ y, F k y) = if k = l then (heatCoeff d t k : ℂ) else 0 := fun k => by
    have he : F k = fun y => (heatCoeff d t k : ℂ) * UnitAddTorus.mFourier (k - l) y := by
      funext y
      simp only [F]
      rw [sub_eq_add_neg, UnitAddTorus.mFourier_add]
      ring
    rw [he, integral_const_mul, integral_mFourier]
    by_cases h : k = l <;> simp [h, sub_eq_zero]
  have hF : (fun x => UnitAddTorus.mFourier (-l) x * (HeatKernel d t x : ℂ)) =
      fun x => ∑' k, F k x := by
    funext x
    rw [heat_complex_series t ht, ← tsum_mul_left]
  rw [hF, ← integral_tsum_of_summable_integral_norm hi hsum]
  simp_rw [hm]
  simp

/-- `∫ mF(-l)·(H_t - 1) = e^{-4π²t|l|²} - [l = 0]`. -/
lemma heat_sub_one_fourier (t : ℝ) (ht : 0 < t) (l : Fin d → ℤ) :
    ∫ x, UnitAddTorus.mFourier (-l) x * ((HeatKernel d t x - 1 : ℝ) : ℂ) =
      (heatCoeff d t l : ℂ) - if l = 0 then 1 else 0 := by
  haveI := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have h1 : Integrable (fun x => UnitAddTorus.mFourier (-l) x * (HeatKernel d t x : ℂ)) volume :=
    ((UnitAddTorus.mFourier (-l)).continuous.mul (Complex.continuous_ofReal.comp
      (HeatKernelFacts d t ht).1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x => UnitAddTorus.mFourier (-l) x) volume :=
    (UnitAddTorus.mFourier (-l)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (fun x => UnitAddTorus.mFourier (-l) x * ((HeatKernel d t x - 1 : ℝ) : ℂ)) =
      fun x => UnitAddTorus.mFourier (-l) x * (HeatKernel d t x : ℂ) -
        UnitAddTorus.mFourier (-l) x := by
    funext x; push_cast; ring
  rw [he, integral_sub h1 h2, heat_fourier t ht, integral_mFourier]
  simp [neg_eq_zero]


lemma torus_singleton_null (hd : 1 ≤ d) :
    (volume : Measure (UnitAddTorus (Fin d))) {0} = 0 := by
  have hsub : ({0} : Set (UnitAddTorus (Fin d))) ⊆
      (fun x : UnitAddTorus (Fin d) => x ⟨0, hd⟩) ⁻¹' {0} := by
    intro x hx; simp [Set.mem_singleton_iff.1 hx]
  refine measure_mono_null hsub ?_
  haveI := RieszPoincare.Providers.TorusKernel.unitAddCircle_volume_isProbability
  have hmp : MeasurePreserving (fun x : UnitAddTorus (Fin d) => x ⟨0, hd⟩)
      (volume : Measure (UnitAddTorus (Fin d))) (volume : Measure (AddCircle (1 : ℝ))) :=
    measurePreserving_eval (fun _ : Fin d => (volume : Measure (AddCircle (1 : ℝ)))) ⟨0, hd⟩
  rw [hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
  exact addCircle_singleton_null 0

/-- **`eq:periodic-kernel`**: `ĝ(0) = 0` and `ĝ(l) = a (2π|l|)^{s-d}` for `l ≠ 0`. -/
theorem gHat_eq (hd : 2 ≤ d) {s : ℝ} (hsd : s < (d : ℝ)) (a : ℝ) (l : Fin d → ℤ) :
    gHat d s a l = if l = 0 then 0 else
      ((a * (2 * π * ‖freqVec l‖) ^ (s - d) : ℝ) : ℂ) := by
  classical
  haveI := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set α : ℝ := ((d : ℝ) - s) / 2 with hαdef
  have hα : 0 < α := by rw [hαdef]; linarith
  set μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  set Φ : ℝ × UnitAddTorus (Fin d) → ℂ := fun q =>
    UnitAddTorus.mFourier (-l) q.2 * ((q.1 ^ (α - 1) * (heatPos d (q.1, q.2) - 1) : ℝ) : ℂ)
  have hΦm : Measurable Φ :=
    ((UnitAddTorus.mFourier (-l)).continuous.measurable.comp measurable_snd).mul
      (Complex.measurable_ofReal.comp ((measurable_fst.pow_const _).mul
        ((measurable_heatPos d).sub measurable_const)))
  have hheat : ∀ t, 0 < t → ∀ z : UnitAddTorus (Fin d), heatPos d (t, z) = HeatKernel d t z := by
    intro t ht z; simp [heatPos, ht]
  set Dfun : ℝ → ℝ := fun t => (Ioc (0 : ℝ) 1).indicator (fun t => 2 * t ^ (α - 1)) t +
    heatTheta d * Real.exp 1 * (Real.exp (-t) * t ^ (α - 1))
  have hsec : ∀ t, 0 < t → Integrable (fun x => Φ (t, x)) volume ∧
      ∫ x, ‖Φ (t, x)‖ ≤ Dfun t := by
    intro t ht
    have hc : Continuous fun x => Φ (t, x) := by
      have : (fun x => Φ (t, x)) = fun x => UnitAddTorus.mFourier (-l) x *
          ((t ^ (α - 1) * (HeatKernel d t x - 1) : ℝ) : ℂ) := by
        funext x; simp only [Φ, hheat t ht]
      rw [this]
      exact (UnitAddTorus.mFourier (-l)).continuous.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul ((HeatKernelFacts d t ht).1.sub continuous_const)))
    refine ⟨hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
    have htp : 0 < t ^ (α - 1) := Real.rpow_pos_of_pos ht _
    have heq : ∫ x, ‖Φ (t, x)‖ = t ^ (α - 1) * ∫ x, |HeatKernel d t x - 1| := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Φ, hheat t ht, norm_mul, norm_mFourier_apply, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos htp]
    rw [heq]
    have hθ := heatTheta_nonneg d
    have hpos2 : 0 ≤ heatTheta d * Real.exp 1 * (Real.exp (-t) * t ^ (α - 1)) := by positivity
    by_cases ht1 : t ≤ 1
    · have hind : (Ioc (0 : ℝ) 1).indicator (fun t => 2 * t ^ (α - 1)) t = 2 * t ^ (α - 1) :=
        indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, ht1⟩) _
      simp only [Dfun, hind]
      have := heat_L1_dist_le_two (d := d) t ht
      nlinarith
    · have hind : (Ioc (0 : ℝ) 1).indicator (fun t => 2 * t ^ (α - 1)) t = 0 :=
        indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h => ht1 h.2) _
      have hSe := heat_L1_dist_le_exp (d := d) t (le_of_lt (not_le.1 ht1))
      simp only [Dfun, hind, zero_add]
      calc t ^ (α - 1) * ∫ x, |HeatKernel d t x - 1|
          ≤ t ^ (α - 1) * (heatTheta d * Real.exp 1 * Real.exp (-t)) := by gcongr
        _ = _ := by ring
  have hDint : Integrable Dfun μt := by
    have h1 : Integrable ((Ioc (0 : ℝ) 1).indicator (fun t => 2 * t ^ (α - 1))) volume :=
      (integrable_indicator_iff measurableSet_Ioc).2
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
          (by linarith : (-1 : ℝ) < α - 1)).1.const_mul 2)
    have h2 : Integrable (fun t : ℝ => Real.exp (-t) * t ^ (α - 1)) μt :=
      Real.GammaIntegral_convergent hα
    exact (h1.restrict).add (h2.const_mul _)
  have hint : Integrable Φ (μt.prod (volume : Measure (UnitAddTorus (Fin d)))) := by
    rw [integrable_prod_iff hΦm.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hsec t ht).1
    · refine hDint.mono' hΦm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hsec t ht).2
  have hswap := integral_integral_swap (μ := μt) (ν := (volume : Measure (UnitAddTorus (Fin d))))
    (f := fun t x => Φ (t, x)) hint
  -- the time integral of the spatial coefficients
  have htime : ∀ t, 0 < t → ∫ x, Φ (t, x) =
      ((t ^ (α - 1) : ℝ) : ℂ) * ((heatCoeff d t l : ℂ) - if l = 0 then 1 else 0) := by
    intro t ht
    rw [← heat_sub_one_fourier t ht l, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Φ, hheat t ht]
    push_cast; ring
  -- identification with the kernel off `0`
  have hnull : ∀ᵐ x : UnitAddTorus (Fin d), x ≠ 0 := by
    have := torus_singleton_null (d := d) (by omega)
    rw [measure_eq_zero_iff_ae_notMem] at this
    exact this
  have hid : gHat d s a l = ((a / Real.Gamma α : ℝ) : ℂ) * ∫ x, ∫ t, Φ (t, x) ∂μt := by
    rw [gHat, mFourierCoeff_eq, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hnull] with x hx
    have hR : RieszKernel d s a 0 x = a / Real.Gamma α *
        ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * (HeatKernel d t x - 1) := by
      unfold RieszKernel
      rw [if_neg (by simp [hx])]
      simp only [Real.rpow_eq_pow, add_zero, hαdef]
    have hT : ∫ t, Φ (t, x) ∂μt = UnitAddTorus.mFourier (-l) x *
        ((∫ t in Ioi (0 : ℝ), t ^ (α - 1) * (HeatKernel d t x - 1) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [Φ, hheat t ht]
    rw [hR, hT]
    push_cast; ring
  rw [hid, ← hswap]
  have hcongr : ∫ t, ∫ x, Φ (t, x) ∂volume ∂μt = ∫ t in Ioi (0 : ℝ),
      ((t ^ (α - 1) : ℝ) : ℂ) * ((heatCoeff d t l : ℂ) - if l = 0 then 1 else 0) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => htime t ht
  rw [hcongr]
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  by_cases hl : l = 0
  · subst hl
    simp [heatCoeff]
  · simp only [if_neg hl, sub_zero]
    have hb : 0 < 4 * π ^ 2 * ∑ j, (l j : ℝ) ^ 2 := by
      have := sum_sq_ge_one l hl
      positivity
    have hI : ∫ t in Ioi (0 : ℝ), ((t ^ (α - 1) : ℝ) : ℂ) * (heatCoeff d t l : ℂ) =
        (((1 / (4 * π ^ 2 * ∑ j, (l j : ℝ) ^ 2)) ^ α * Real.Gamma α : ℝ) : ℂ) := by
      rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hα hb, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp only [heatCoeff]
      push_cast
      ring_nf
    rw [hI]
    have hn : ‖freqVec l‖ ^ 2 = ∑ j, (l j : ℝ) ^ 2 := norm_sq_freqVec l
    have hpow : (1 / (4 * π ^ 2 * ∑ j, (l j : ℝ) ^ 2)) ^ α = (2 * π * ‖freqVec l‖) ^ (s - d) := by
      have hnn : 0 ≤ 2 * π * ‖freqVec l‖ := by positivity
      rw [← hn, show 4 * π ^ 2 * ‖freqVec l‖ ^ 2 = (2 * π * ‖freqVec l‖) ^ (2 : ℝ) by
        rw [Real.rpow_two]; ring, one_div, ← Real.rpow_neg hnn, ← Real.rpow_mul hnn, hαdef]
      congr 1; ring
    rw [hpow]
    have hG' : (Real.Gamma α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hG
    push_cast
    field_simp

end RieszPoincare.Providers.Ann
