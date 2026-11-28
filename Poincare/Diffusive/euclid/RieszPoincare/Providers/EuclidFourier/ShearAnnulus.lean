import RieszPoincare.Providers.EuclidFourier.ShearIdent
import RieszPoincare.Providers.EuclidLimReg.EuMult

/-!
# The annular straight-shear kernel `T_R` and its Fourier identity
(`pr:macroeu#annular-shear-kernel`, `#kernel-fourier-transform`, source L2591–L2611)

`negT s R z = avg_{R≤|k|≤2R} shearK s k z = −avg_k 2(1−cos⟨k,z⟩) P_k : D²|z|^{-s}`
is `−T_R/b` in the source's notation (`T_R` with `g = b|z|^{-s}`).

`annular_identity`: for a finite measure `μ` with finite `s`-energy,

  `Γ(s/2) ∬ negT s R (x−y) dμ dμ = c_{d,s} ∫ (−annularMultiplier d s R ℓ) |μ̂(ℓ)|² dℓ`.

This is the identification `T̂_R = c · annularMultiplier` used against measures; it is proved by
Gaussian subordination (no tempered distributions) via `shear_identity_k` and Fubini in `k`.
-/

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace ENNReal

namespace RieszPoincare.EuclidFourier

open RieszPoincare.EuclidMacroCore RieszPoincare.EuclidLimReg

variable {d : ℕ}

/-- `avg_{k ∈ A_R} shearK s k z`. -/
noncomputable def negT (s R : ℝ) (z : OneParticle d) : ℝ :=
  (volume.real (freqAnnulus (d := d) R))⁻¹ * ∫ k in freqAnnulus R, shearK s k z

lemma measurable_shearK_uncurry (s : ℝ) :
    Measurable (Function.uncurry fun (k z : OneParticle d) => shearK s k z) := by
  unfold shearK proj; fun_prop

lemma measurable_shearF_uncurry (s : ℝ) :
    Measurable (Function.uncurry fun (k ℓ : OneParticle d) => shearF s k ℓ) := by
  unfold shearF proj; fun_prop

lemma volume_freqAnnulus_lt_top (R : ℝ) : volume (freqAnnulus (d := d) R) < ⊤ :=
  lt_of_le_of_lt (measure_mono (fun k hk => by simpa [Metric.mem_closedBall] using hk.2))
    (measure_closedBall_lt_top (x := (0 : OneParticle d)) (r := 2 * R))

lemma norm_le_of_mem_freqAnnulus {R : ℝ} {k : OneParticle d} (hk : k ∈ freqAnnulus R) :
    ‖k‖ ≤ 2 * R := hk.2

lemma ne_zero_of_mem_freqAnnulus {R : ℝ} (hR : 0 < R) {k : OneParticle d}
    (hk : k ∈ freqAnnulus R) : k ≠ 0 := by
  intro h; have := hk.1; rw [h, norm_zero] at this; linarith

/-- `|shearF s k ℓ| ≤ shearDom s k ℓ` for every `ℓ`. -/
lemma abs_shearF_le {s : ℝ} (hs : 0 < s) (hsd : s < d) {k : OneParticle d} (hk : k ≠ 0)
    (ℓ : OneParticle d) : |shearF s k ℓ| ≤ shearDom s k ℓ := by
  have hk0 : 0 < ‖k‖ := norm_pos_iff.2 hk
  by_cases hfar : 4 * ‖k‖ ≤ ‖ℓ‖
  · have h0 : ℓ ≠ 0 := by intro h; rw [h, norm_zero] at hfar; linarith
    have h1 : ℓ + k ≠ 0 := by
      intro h
      have : ‖ℓ‖ = ‖k‖ := by rw [eq_neg_of_add_eq_zero_left h, norm_neg]
      linarith
    have h2 : ℓ - k ≠ 0 := by
      intro h
      have : ‖ℓ‖ = ‖k‖ := by rw [sub_eq_zero.1 h]
      linarith
    rw [← integral_mT_sub hsd h0 h1 h2, ← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm _).trans ?_
    refine ENNReal.toReal_le_of_le_ofReal (shearDom_nonneg hsd k ℓ) ?_
    calc ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ‖τ ^ (s / 2 - 1) * mT τ k ℓ‖
        = ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal |τ ^ (s / 2 - 1) * mT τ k ℓ| := by
          simp_rw [Real.norm_eq_abs]
      _ ≤ _ := lintegral_abs_mT_le hs hsd hk h0 h1 h2
  · rw [shearDom, if_neg hfar, shearF]
    push Not at hfar
    have hc := (cRiesz_pos (d := d) hsd).le
    have hp0 := proj_nonneg k ℓ
    have hpk : proj k ℓ ≤ 16 * ‖k‖ ^ 2 := by
      have : ‖ℓ‖ ^ 2 ≤ (4 * ‖k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfar.le 2
      nlinarith [proj_le k ℓ]
    have ha := Real.rpow_nonneg (norm_nonneg ℓ) (s - d)
    have hb := Real.rpow_nonneg (norm_nonneg (ℓ + k)) (s - d)
    have hc' := Real.rpow_nonneg (norm_nonneg (ℓ - k)) (s - d)
    have habs : |2 * ‖ℓ‖ ^ (s - d) - ‖ℓ + k‖ ^ (s - d) - ‖ℓ - k‖ ^ (s - d)| ≤
        2 * ‖ℓ‖ ^ (s - d) + ‖ℓ + k‖ ^ (s - d) + ‖ℓ - k‖ ^ (s - d) := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hp0]
    calc cRiesz d s * proj k ℓ * |2 * ‖ℓ‖ ^ (s - d) - ‖ℓ + k‖ ^ (s - d) - ‖ℓ - k‖ ^ (s - d)|
        ≤ cRiesz d s * (16 * ‖k‖ ^ 2) *
          (2 * ‖ℓ‖ ^ (s - d) + ‖ℓ + k‖ ^ (s - d) + ‖ℓ - k‖ ^ (s - d)) := by gcongr
      _ = _ := by ring

/-- Shifted ball integral bound. -/
lemma lintegral_ball_shift_le {s : ℝ} (r : ℝ) (v : OneParticle d) :
    ∫⁻ ℓ in Metric.ball (0 : OneParticle d) r, ENNReal.ofReal (‖ℓ + v‖ ^ (s - d)) ≤
      ∫⁻ ξ in Metric.ball (0 : OneParticle d) (r + ‖v‖), ENNReal.ofReal (‖ξ‖ ^ (s - d)) := by
  set F : OneParticle d → ℝ≥0∞ := (Metric.ball v r).indicator fun ξ => ENNReal.ofReal (‖ξ‖ ^ (s - d))
  have hshift : ∫⁻ ℓ in Metric.ball (0 : OneParticle d) r, ENNReal.ofReal (‖ℓ + v‖ ^ (s - d)) =
      ∫⁻ ℓ, F (ℓ + v) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun ℓ => ?_
    simp only [F, Set.indicator, Metric.mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_right]
  rw [hshift, lintegral_add_right_eq_self F v, lintegral_indicator measurableSet_ball]
  refine lintegral_mono_set ?_
  intro ξ hξ
  simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hξ ⊢
  calc ‖ξ‖ = ‖(ξ - v) + v‖ := by rw [sub_add_cancel]
    _ ≤ ‖ξ - v‖ + ‖v‖ := norm_add_le _ _
    _ < r + ‖v‖ := by linarith

lemma lintegral_ball_rpow_lt_top {s : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (r : ℝ) :
    ∫⁻ ξ in Metric.ball (0 : OneParticle d) r, ENNReal.ofReal (‖ξ‖ ^ (s - d)) < ⊤ := by
  have := lintegral_ball_shift_lt_top (d := d) hs hd r 0
  simpa using this

/-- **Annular straight-shear identity.** -/
theorem annular_identity (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] {s R : ℝ} (hs : 0 < s)
    (hsd : s < d) (hd : 1 ≤ d) (hR : 0 < R)
    (hE : ∫⁻ p, edist p.1 p.2 ^ (-s) ∂(μ.prod μ) < ⊤) :
    Integrable (fun p : OneParticle d × OneParticle d => negT s R (p.1 - p.2)) (μ.prod μ) ∧
    Integrable (fun ℓ => -annularMultiplier d s R ℓ * ‖charFun μ ℓ‖ ^ 2) ∧
    Real.Gamma (s / 2) * ∫ p, negT s R (p.1 - p.2) ∂(μ.prod μ) =
      cRiesz d s * ∫ ℓ, -annularMultiplier d s R ℓ * ‖charFun μ ℓ‖ ^ 2 := by
  set A := freqAnnulus (d := d) R with hA
  have hAm : MeasurableSet A := measurableSet_freqAnnulus R
  have hAf : volume A < ⊤ := volume_freqAnnulus_lt_top R
  haveI : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAf.ne
  have hcm : Measurable fun ℓ : OneParticle d => ‖charFun μ ℓ‖ ^ 2 :=
    (measurable_charFun.norm).pow_const 2
  set M := μ.real univ
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set cK : ℝ := s * ((d : ℝ) - 1) + s * (s + 2) with hcK
  have hcK0 : 0 ≤ cK := by positivity
  have hEs : ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (-s)) ∂(μ.prod μ) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun p => ofReal_rpow_le_edist hs p.1 p.2) hE
  have hRi : Integrable (fun p : OneParticle d × OneParticle d => ‖p.1 - p.2‖ ^ (-s)) (μ.prod μ) := by
    refine ⟨(by fun_prop : Measurable fun p : OneParticle d × OneParticle d =>
      ‖p.1 - p.2‖ ^ (-s)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hEs
  -- physical Fubini in `k`
  have hPi : Integrable (Function.uncurry fun (k : OneParticle d) (p : OneParticle d × OneParticle d) =>
      shearK s k (p.1 - p.2)) ((volume.restrict A).prod (μ.prod μ)) := by
    refine ((integrable_const (cK * (2 * R) ^ 2)).mul_prod hRi).mono' ?_ ?_
    · exact ((measurable_shearK_uncurry (d := d) s).comp (measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
    · rw [Measure.ae_prod_iff_ae_ae]
      · filter_upwards [ae_restrict_mem hAm] with k hk
        refine Eventually.of_forall fun p => ?_
        simp only [Function.uncurry_apply_pair, Real.norm_eq_abs]
        refine (abs_shearK_le hs hd k _).trans ?_
        have : ‖k‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk.2 2
        have := Real.rpow_nonneg (norm_nonneg (p.1 - p.2)) (-s)
        calc cK * ‖k‖ ^ 2 * ‖p.1 - p.2‖ ^ (-s) ≤ cK * (2 * R) ^ 2 * ‖p.1 - p.2‖ ^ (-s) := by gcongr
          _ = _ := rfl
      · exact measurableSet_le ((measurable_shearK_uncurry (d := d) s).comp (measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))).norm
          (measurable_const.mul ((by fun_prop : Measurable fun p : OneParticle d × OneParticle d =>
            ‖p.1 - p.2‖ ^ (-s)).comp measurable_snd))
  -- Fourier Fubini in `k`
  have hFi : Integrable (Function.uncurry fun (k ℓ : OneParticle d) =>
      shearF s k ℓ * ‖charFun μ ℓ‖ ^ 2) ((volume.restrict A).prod volume) := by
    have hmeas : Measurable (Function.uncurry fun (k ℓ : OneParticle d) =>
        shearF s k ℓ * ‖charFun μ ℓ‖ ^ 2) :=
      (measurable_shearF_uncurry (d := d) s).mul (hcm.comp measurable_snd)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ hmeas.enorm.aemeasurable]
    -- uniform bound on the annulus
    set r := 8 * R
    set D1 : ℝ≥0∞ := ∫⁻ ℓ, ENNReal.ofReal (cFar d s * (2 * R) ^ 2 * ‖ℓ‖ ^ (s - d) *
      ‖charFun μ ℓ‖ ^ 2)
    set D2 : ℝ≥0∞ := ∫⁻ ξ in Metric.ball (0 : OneParticle d) (r + 2 * R),
      ENNReal.ofReal (‖ξ‖ ^ (s - d))
    have hD1 : D1 < ⊤ := by
      have hcF : 0 ≤ cFar d s := by
        unfold cFar
        have := Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) - s) / 2 + 1)
        have := Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) - s) / 2 + 2)
        positivity
      have hc := cRiesz_pos (d := d) hsd
      have hfin : ∫⁻ ℓ, ENNReal.ofReal (cRiesz d s * ‖ℓ‖ ^ (s - d) * ‖charFun μ ℓ‖ ^ 2) < ⊤ :=
        lt_of_le_of_lt (fourier_energy_le μ hs hsd) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)
      have heq : ∀ ℓ : OneParticle d, ENNReal.ofReal (cFar d s * (2 * R) ^ 2 * ‖ℓ‖ ^ (s - d) *
          ‖charFun μ ℓ‖ ^ 2) = ENNReal.ofReal (cFar d s * (2 * R) ^ 2 / cRiesz d s) *
          ENNReal.ofReal (cRiesz d s * ‖ℓ‖ ^ (s - d) * ‖charFun μ ℓ‖ ^ 2) := by
        intro ℓ; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      simp only [D1]
      simp_rw [heq]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    have hD2 : D2 < ⊤ := lintegral_ball_rpow_lt_top hs hd _
    set K2 : ℝ≥0∞ := ENNReal.ofReal (16 * (2 * R) ^ 2 * cRiesz d s * M ^ 2)
    have hbound : ∀ k ∈ A, ∫⁻ ℓ, ‖shearF s k ℓ * ‖charFun μ ℓ‖ ^ 2‖ₑ ≤
        D1 + K2 * (ENNReal.ofReal 2 * D2 + D2 + D2) := by
      intro k hk
      have hk0 := ne_zero_of_mem_freqAnnulus hR hk
      have hkR : ‖k‖ ≤ 2 * R := hk.2
      have hpt : ∀ ℓ, ‖shearF s k ℓ * ‖charFun μ ℓ‖ ^ 2‖ₑ ≤
          ENNReal.ofReal (cFar d s * (2 * R) ^ 2 * ‖ℓ‖ ^ (s - d) * ‖charFun μ ℓ‖ ^ 2) +
          (Metric.ball (0 : OneParticle d) r).indicator (fun ℓ => K2 * (ENNReal.ofReal 2 *
            ENNReal.ofReal (‖ℓ + 0‖ ^ (s - d)) + ENNReal.ofReal (‖ℓ + k‖ ^ (s - d)) +
            ENNReal.ofReal (‖ℓ + -k‖ ^ (s - d)))) ℓ := by
        intro ℓ
        rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖charFun μ ℓ‖)]
        have hF := abs_shearF_le hs hsd hk0 ℓ
        have hM := norm_charFun_sq_le μ ℓ
        have hcf2 : 0 ≤ ‖charFun μ ℓ‖ ^ 2 := sq_nonneg _
        by_cases hf : 4 * ‖k‖ ≤ ‖ℓ‖
        · rw [shearDom, if_pos hf] at hF
          refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
          have hcF : 0 ≤ cFar d s := by
            unfold cFar
            have := Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) - s) / 2 + 1)
            have := Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) - s) / 2 + 2)
            positivity
          have hk2 : ‖k‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hkR 2
          have := Real.rpow_nonneg (norm_nonneg ℓ) (s - d)
          calc |shearF s k ℓ| * ‖charFun μ ℓ‖ ^ 2
              ≤ cFar d s * ‖k‖ ^ 2 * ‖ℓ‖ ^ (s - d) * ‖charFun μ ℓ‖ ^ 2 := by gcongr
            _ ≤ _ := by gcongr
        · rw [shearDom, if_neg hf] at hF
          have hb : ℓ ∈ Metric.ball (0 : OneParticle d) r := by
            simp only [Metric.mem_ball, dist_zero_right]; push Not at hf
            show ‖ℓ‖ < 8 * R; linarith
          rw [Set.indicator_of_mem hb]
          refine le_add_left ?_
          simp only [add_zero, ← sub_eq_add_neg]
          have hc := (cRiesz_pos (d := d) hsd).le
          have hk2 : ‖k‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hkR 2
          have hX : 0 ≤ 2 * ‖ℓ‖ ^ (s - d) + ‖ℓ + k‖ ^ (s - d) + ‖ℓ - k‖ ^ (s - d) := by positivity
          calc ENNReal.ofReal (|shearF s k ℓ| * ‖charFun μ ℓ‖ ^ 2)
              ≤ ENNReal.ofReal (16 * (2 * R) ^ 2 * cRiesz d s * M ^ 2 * (2 * ‖ℓ‖ ^ (s - d) +
                ‖ℓ + k‖ ^ (s - d) + ‖ℓ - k‖ ^ (s - d))) := by
                refine ENNReal.ofReal_le_ofReal ?_
                calc |shearF s k ℓ| * ‖charFun μ ℓ‖ ^ 2
                    ≤ (16 * ‖k‖ ^ 2 * cRiesz d s * (2 * ‖ℓ‖ ^ (s - d) + ‖ℓ + k‖ ^ (s - d) +
                      ‖ℓ - k‖ ^ (s - d))) * M ^ 2 :=
                      mul_le_mul hF hM hcf2 (by positivity)
                  _ ≤ (16 * (2 * R) ^ 2 * cRiesz d s * (2 * ‖ℓ‖ ^ (s - d) + ‖ℓ + k‖ ^ (s - d) +
                      ‖ℓ - k‖ ^ (s - d))) * M ^ 2 := by gcongr
                  _ = _ := by ring
            _ = _ := by
                rw [ENNReal.ofReal_mul (p := 16 * (2 * R) ^ 2 * cRiesz d s * M ^ 2) (by positivity),
                  ENNReal.ofReal_add (p := 2 * ‖ℓ‖ ^ (s - d) + ‖ℓ + k‖ ^ (s - d)) (by positivity)
                    (by positivity),
                  ENNReal.ofReal_add (p := 2 * ‖ℓ‖ ^ (s - d)) (by positivity) (by positivity),
                  ENNReal.ofReal_mul (p := 2) (by norm_num)]
      have hm : ∀ v : OneParticle d, Measurable fun ℓ : OneParticle d =>
          ENNReal.ofReal (‖ℓ + v‖ ^ (s - d)) := fun v =>
        ENNReal.measurable_ofReal.comp (by fun_prop)
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left (f := fun ℓ => ENNReal.ofReal (cFar d s * (2 * R) ^ 2 *
          ‖ℓ‖ ^ (s - d) * ‖charFun μ ℓ‖ ^ 2)) (ENNReal.measurable_ofReal.comp ((by fun_prop :
            Measurable fun ℓ : OneParticle d => cFar d s * (2 * R) ^ 2 * ‖ℓ‖ ^ (s - d)).mul hcm)),
        lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left (f := fun ℓ => ENNReal.ofReal 2 * ENNReal.ofReal (‖ℓ + 0‖ ^ (s - d)) +
          ENNReal.ofReal (‖ℓ + k‖ ^ (s - d))) (((hm 0).const_mul _).add (hm k)),
        lintegral_add_left (f := fun ℓ => ENNReal.ofReal 2 * ENNReal.ofReal (‖ℓ + 0‖ ^ (s - d)))
          ((hm 0).const_mul _), lintegral_const_mul _ (hm 0)]
      gcongr
      · refine (lintegral_ball_shift_le r 0).trans (lintegral_mono_set ?_)
        exact Metric.ball_subset_ball (by rw [norm_zero]; linarith)
      · refine (lintegral_ball_shift_le r k).trans (lintegral_mono_set ?_)
        exact Metric.ball_subset_ball (by linarith)
      · refine (lintegral_ball_shift_le r (-k)).trans (lintegral_mono_set ?_)
        exact Metric.ball_subset_ball (by rw [norm_neg]; linarith)
    calc ∫⁻ k, ∫⁻ ℓ, ‖Function.uncurry (fun (k ℓ : OneParticle d) =>
          shearF s k ℓ * ‖charFun μ ℓ‖ ^ 2) (k, ℓ)‖ₑ ∂volume ∂(volume.restrict A)
        ≤ ∫⁻ _k in A, (D1 + K2 * (ENNReal.ofReal 2 * D2 + D2 + D2)) :=
          setLIntegral_mono' hAm fun k hk => hbound k hk
      _ < ⊤ := by
          rw [setLIntegral_const]
          refine ENNReal.mul_lt_top ?_ hAf
          refine ENNReal.add_lt_top.2 ⟨hD1, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩
          exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hD2,
            hD2⟩, hD2⟩
  -- assemble
  have hV : (volume.real A)⁻¹ ≥ 0 := inv_nonneg.2 measureReal_nonneg
  have hnegT : (fun p : OneParticle d × OneParticle d => negT s R (p.1 - p.2)) =
      fun p => (volume.real A)⁻¹ * ∫ k in A, shearK s k (p.1 - p.2) := rfl
  have hint1 : Integrable (fun p : OneParticle d × OneParticle d => ∫ k in A, shearK s k (p.1 - p.2))
      (μ.prod μ) := hPi.integral_prod_right
  have hmult : ∀ ℓ, -annularMultiplier d s R ℓ * ‖charFun μ ℓ‖ ^ 2 =
      (cRiesz d s)⁻¹ * ((volume.real A)⁻¹ * ∫ k in A, shearF s k ℓ * ‖charFun μ ℓ‖ ^ 2) := by
    intro ℓ
    have hc := (cRiesz_pos (d := d) hsd).ne'
    rw [annularMultiplier, ← hA, integral_mul_const]
    have : ∫ k in A, shearF s k ℓ = -(cRiesz d s * ∫ k in A, (‖ℓ‖ ^ 2 - ⟪k, ℓ⟫ ^ 2 / ‖k‖ ^ 2) *
        (‖ℓ + k‖ ^ (-((d : ℝ) - s)) + ‖ℓ - k‖ ^ (-((d : ℝ) - s)) - 2 * ‖ℓ‖ ^ (-((d : ℝ) - s)))) := by
      rw [← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only [shearF, proj, neg_sub]; ring
    rw [this]; field_simp; try ring
  have hint2 : Integrable (fun ℓ : OneParticle d => ∫ k in A, shearF s k ℓ * ‖charFun μ ℓ‖ ^ 2) :=
    hFi.integral_prod_right
  refine ⟨?_, ?_, ?_⟩
  · rw [hnegT]; exact hint1.const_mul _
  · simp_rw [hmult]; exact (hint2.const_mul _).const_mul _
  · simp_rw [hmult]
    rw [hnegT, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [← integral_integral_swap hPi, ← integral_integral_swap hFi]
    have hk : ∀ k ∈ A, Real.Gamma (s / 2) * ∫ p, shearK s k (p.1 - p.2) ∂(μ.prod μ) =
        ∫ ℓ, shearF s k ℓ * ‖charFun μ ℓ‖ ^ 2 := fun k hk =>
      (shear_identity_k μ hs hsd hd (ne_zero_of_mem_freqAnnulus hR hk) hE).2.2
    have hc := (cRiesz_pos (d := d) hsd).ne'
    rw [← mul_assoc, mul_comm (Real.Gamma (s / 2)), mul_assoc, ← integral_const_mul,
      setIntegral_congr_fun hAm hk]
    field_simp

end RieszPoincare.EuclidFourier
