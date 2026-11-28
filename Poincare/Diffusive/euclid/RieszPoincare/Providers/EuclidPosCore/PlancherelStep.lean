import RieszPoincare.Providers.EuclidPosCore.Plancherel

/-!
# Proof of `PlancherelStep`
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal Real

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidStationary RieszPoincare.EuclidFourier RieszPoincare.EuclidMacroCore

variable {d : ℕ}

/-- `∫ (mollify n f) φ = ∫ f(t) ∫ η(u) φ(u+t) du dt` for bounded continuous `φ`. -/
lemma integral_mollify_mul {f φ : OneParticle d → ℝ} (hf : Integrable f) (hφ : Continuous φ)
    (hφb : ∀ x, |φ x| ≤ 1) (n : ℕ) :
    ∫ x, mollify n f x * φ x = ∫ t, f t * ∫ u, eta n u * φ (u + t) := by
  have hint : Integrable (fun p : OneParticle d × OneParticle d =>
      eta n (p.1 - p.2) * f p.2 * φ p.1) (volume.prod volume) := by
    have hc := hf.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) (eta_integrable (d := d) n)
      (μ := volume) (ν := volume)
    refine hc.norm.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (((eta_contDiff n).continuous.comp (continuous_fst.sub continuous_snd)
        ).aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).mul
        (hφ.comp continuous_fst).aestronglyMeasurable
    · simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
      have := hφb p.1
      have h0 : 0 ≤ |eta n (p.1 - p.2)| * |f p.2| := by positivity
      calc |eta n (p.1 - p.2)| * |f p.2| * |φ p.1| ≤ |eta n (p.1 - p.2)| * |f p.2| * 1 :=
            mul_le_mul_of_nonneg_left this h0
        _ = |f p.2| * |eta n (p.1 - p.2)| := by ring
  have e1 : ∀ x, mollify n f x * φ x = ∫ t, eta n (x - t) * f t * φ x := by
    intro x; rw [mollify_apply, integral_mul_const]
  simp_rw [e1]
  rw [← integral_prod _ hint, integral_prod_symm _ hint]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [← integral_const_mul]
  rw [← integral_sub_right_eq_self (fun u => f t * (eta n u * φ (u + t))) t]
  congr 1; ext x
  simp only [sub_add_cancel]; ring

lemma abs_cos_inner_le (ℓ x : OneParticle d) : |Real.cos ⟪x, ℓ⟫| ≤ 1 := Real.abs_cos_le_one _
lemma abs_sin_inner_le (ℓ x : OneParticle d) : |Real.sin ⟪x, ℓ⟫| ≤ 1 := Real.abs_sin_le_one _

lemma fourSq_mollify_le {f : OneParticle d → ℝ} (hf : Integrable f) (n : ℕ)
    (ℓ : OneParticle d) : fourSq (mollify n f) ℓ ≤ fourSq f ℓ := by
  set Cη := cosF (eta (d := d) n) ℓ
  set Sη := sinF (eta (d := d) n) ℓ
  have hη : Cη ^ 2 + Sη ^ 2 ≤ 1 := by
    have := fourSq_le_sq_integral (eta_integrable (d := d) n) (eta_nonneg n) ℓ
    rw [integral_eta, one_pow] at this
    exact this
  have hin_cos : ∀ t, ∫ u, eta n u * Real.cos ⟪u + t, ℓ⟫ =
      Cη * Real.cos ⟪t, ℓ⟫ - Sη * Real.sin ⟪t, ℓ⟫ := by
    intro t
    have e : ∀ u, eta (d := d) n u * Real.cos ⟪u + t, ℓ⟫ =
        (eta n u * Real.cos ⟪u, ℓ⟫) * Real.cos ⟪t, ℓ⟫ -
          (eta n u * Real.sin ⟪u, ℓ⟫) * Real.sin ⟪t, ℓ⟫ := by
      intro u; rw [inner_add_left, Real.cos_add]; ring
    simp_rw [e]
    rw [integral_sub ((integrable_mul_cos (eta_integrable n) ℓ).mul_const _)
      ((integrable_mul_sin (eta_integrable n) ℓ).mul_const _), integral_mul_const,
      integral_mul_const]
    rfl
  have hin_sin : ∀ t, ∫ u, eta n u * Real.sin ⟪u + t, ℓ⟫ =
      Sη * Real.cos ⟪t, ℓ⟫ + Cη * Real.sin ⟪t, ℓ⟫ := by
    intro t
    have e : ∀ u, eta (d := d) n u * Real.sin ⟪u + t, ℓ⟫ =
        (eta n u * Real.sin ⟪u, ℓ⟫) * Real.cos ⟪t, ℓ⟫ +
          (eta n u * Real.cos ⟪u, ℓ⟫) * Real.sin ⟪t, ℓ⟫ := by
      intro u; rw [inner_add_left, Real.sin_add]; ring
    simp_rw [e]
    rw [integral_add ((integrable_mul_sin (eta_integrable n) ℓ).mul_const _)
      ((integrable_mul_cos (eta_integrable n) ℓ).mul_const _), integral_mul_const,
      integral_mul_const]
    rfl
  have hc : cosF (mollify n f) ℓ = Cη * cosF f ℓ - Sη * sinF f ℓ := by
    unfold cosF
    rw [integral_mollify_mul hf (by fun_prop) (abs_cos_inner_le ℓ) n]
    simp_rw [hin_cos]
    have e : ∀ t, f t * (Cη * Real.cos ⟪t, ℓ⟫ - Sη * Real.sin ⟪t, ℓ⟫) =
        Cη * (f t * Real.cos ⟪t, ℓ⟫) - Sη * (f t * Real.sin ⟪t, ℓ⟫) := fun t => by ring
    simp_rw [e]
    rw [integral_sub ((integrable_mul_cos hf ℓ).const_mul _)
      ((integrable_mul_sin hf ℓ).const_mul _), integral_const_mul, integral_const_mul]
    rfl
  have hs : sinF (mollify n f) ℓ = Sη * cosF f ℓ + Cη * sinF f ℓ := by
    unfold sinF
    rw [integral_mollify_mul hf (by fun_prop) (abs_sin_inner_le ℓ) n]
    simp_rw [hin_sin]
    have e : ∀ t, f t * (Sη * Real.cos ⟪t, ℓ⟫ + Cη * Real.sin ⟪t, ℓ⟫) =
        Sη * (f t * Real.cos ⟪t, ℓ⟫) + Cη * (f t * Real.sin ⟪t, ℓ⟫) := fun t => by ring
    simp_rw [e]
    rw [integral_add ((integrable_mul_cos hf ℓ).const_mul _)
      ((integrable_mul_sin hf ℓ).const_mul _), integral_const_mul, integral_const_mul]
    rfl
  unfold fourSq
  rw [hc, hs]
  have h0 : 0 ≤ cosF f ℓ ^ 2 + sinF f ℓ ^ 2 := by positivity
  have e : (Cη * cosF f ℓ - Sη * sinF f ℓ) ^ 2 + (Sη * cosF f ℓ + Cη * sinF f ℓ) ^ 2 =
      (Cη ^ 2 + Sη ^ 2) * (cosF f ℓ ^ 2 + sinF f ℓ ^ 2) := by ring
  rw [e]
  calc (Cη ^ 2 + Sη ^ 2) * (cosF f ℓ ^ 2 + sinF f ℓ ^ 2)
      ≤ 1 * (cosF f ℓ ^ 2 + sinF f ℓ ^ 2) := mul_le_mul_of_nonneg_right hη h0
    _ = _ := one_mul _

/-- `|(f(·−z) − f)^|² = (2 − 2cos⟨z,ℓ⟩) |f̂|²`. -/
lemma fourSq_translate {f : OneParticle d → ℝ} (hf : Integrable f) (z ℓ : OneParticle d) :
    fourSq (fun x => f (x - z) - f x) ℓ = fourSq f ℓ * (2 - 2 * Real.cos ⟪z, ℓ⟫) := by
  have hshift : ∀ φ : OneParticle d → ℝ, ∫ x, f (x - z) * φ x = ∫ u, f u * φ (u + z) := by
    intro φ
    rw [← integral_sub_right_eq_self (fun u => f u * φ (u + z)) z]
    simp only [sub_add_cancel]
  have hfz : Integrable fun x => f (x - z) := hf.comp_sub_right z
  have hcos : cosF (fun x => f (x - z) - f x) ℓ =
      cosF f ℓ * Real.cos ⟪z, ℓ⟫ - sinF f ℓ * Real.sin ⟪z, ℓ⟫ - cosF f ℓ := by
    unfold cosF
    have e0 : ∀ x, (f (x - z) - f x) * Real.cos ⟪x, ℓ⟫ =
        f (x - z) * Real.cos ⟪x, ℓ⟫ - f x * Real.cos ⟪x, ℓ⟫ := fun x => by ring
    simp_rw [e0]
    rw [integral_sub (integrable_mul_cos hfz ℓ) (integrable_mul_cos hf ℓ),
      hshift (fun x => Real.cos ⟪x, ℓ⟫)]
    have e : ∀ u, f u * Real.cos ⟪u + z, ℓ⟫ =
        (f u * Real.cos ⟪u, ℓ⟫) * Real.cos ⟪z, ℓ⟫ - (f u * Real.sin ⟪u, ℓ⟫) * Real.sin ⟪z, ℓ⟫ := by
      intro u; rw [inner_add_left, Real.cos_add]; ring
    simp_rw [e]
    rw [integral_sub ((integrable_mul_cos hf ℓ).mul_const _)
      ((integrable_mul_sin hf ℓ).mul_const _), integral_mul_const, integral_mul_const]
    rfl
  have hsin : sinF (fun x => f (x - z) - f x) ℓ =
      sinF f ℓ * Real.cos ⟪z, ℓ⟫ + cosF f ℓ * Real.sin ⟪z, ℓ⟫ - sinF f ℓ := by
    unfold sinF
    have e0 : ∀ x, (f (x - z) - f x) * Real.sin ⟪x, ℓ⟫ =
        f (x - z) * Real.sin ⟪x, ℓ⟫ - f x * Real.sin ⟪x, ℓ⟫ := fun x => by ring
    simp_rw [e0]
    rw [integral_sub (integrable_mul_sin hfz ℓ) (integrable_mul_sin hf ℓ),
      hshift (fun x => Real.sin ⟪x, ℓ⟫)]
    have e : ∀ u, f u * Real.sin ⟪u + z, ℓ⟫ =
        (f u * Real.sin ⟪u, ℓ⟫) * Real.cos ⟪z, ℓ⟫ + (f u * Real.cos ⟪u, ℓ⟫) * Real.sin ⟪z, ℓ⟫ := by
      intro u; rw [inner_add_left, Real.sin_add]; ring
    simp_rw [e]
    rw [integral_add ((integrable_mul_sin hf ℓ).mul_const _)
      ((integrable_mul_cos hf ℓ).mul_const _), integral_mul_const, integral_mul_const]
    rfl
  unfold fourSq
  rw [hcos, hsin]
  have h1 := Real.sin_sq_add_cos_sq ⟪z, ℓ⟫
  linear_combination (cosF f ℓ ^ 2 + sinF f ℓ ^ 2) * h1

lemma two_sub_two_cos_le {θ q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) :
    2 - 2 * Real.cos θ ≤ 4 * |θ| ^ q := by
  by_cases h1 : 1 ≤ |θ|
  · have := Real.one_le_rpow h1 hq0.le
    have := Real.neg_one_le_cos θ
    linarith
  · push Not at h1
    have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
    have hθ2 : θ ^ 2 ≤ |θ| ^ q := by
      rcases (abs_nonneg θ).lt_or_eq with hpos | hzero
      · rw [← sq_abs, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hpos h1.le (by simpa using hq2)
      · have : θ = 0 := abs_eq_zero.1 hzero.symm
        simp [this, Real.zero_rpow hq0.ne']
    have : 0 ≤ |θ| ^ q := Real.rpow_nonneg (abs_nonneg _) _
    linarith

theorem plancherelStep : PlancherelStep := by
  intro d s hd hs hsd μ hμ hac hhf
  set ρ := dens μ with hρdef
  have hρm : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => ENNReal.toReal_nonneg
  have hρi : Integrable ρ := Measure.integrable_toReal_rnDeriv
  have hρ1 : ∫ x, ρ x = 1 := by
    simp only [ρ, dens]; rw [Measure.integral_toReal_rnDeriv hac]; simp
  set q : ℝ := 2 - ((d : ℝ) - s) with hq
  have hq0 : 0 < q := by simp only [q]; linarith
  have hq2 : q ≤ 2 := by simp only [q]; linarith
  have hF : ∀ ℓ, fourSq ρ ℓ = ‖charFun μ ℓ‖ ^ 2 := by
    intro ℓ
    rw [norm_charFun_sq μ ℓ]
    simp only [fourSq, cosF, sinF, cosT, sinT, ρ, dens]
    rw [integral_toReal_rnDeriv_mul hac, integral_toReal_rnDeriv_mul hac]
  have hF1 : ∀ ℓ, fourSq ρ ℓ ≤ 1 := fun ℓ => by
    rw [hF]
    have := norm_charFun_le_one (μ := μ) ℓ
    nlinarith [norm_nonneg (charFun μ ℓ)]
  have hcompl : (ball (0 : OneParticle d) 1)ᶜ = {ℓ | 1 ≤ ‖ℓ‖} := by ext ℓ; simp [not_lt]
  have hH : ∫⁻ ℓ in (ball (0 : OneParticle d) 1)ᶜ, ENNReal.ofReal (‖ℓ‖ ^ q * fourSq ρ ℓ) < ⊤ := by
    rw [hcompl]; simp only [hF]; exact hhf
  have hball : ∫⁻ ℓ in ball (0 : OneParticle d) 1, (1 : ℝ≥0∞) < ⊤ := by
    rw [setLIntegral_const, one_mul]; exact measure_ball_lt_top
  have hJ : ∫⁻ ℓ, ENNReal.ofReal (‖ℓ‖ ^ q * fourSq ρ ℓ) < ⊤ := by
    rw [← lintegral_add_compl _ measurableSet_ball]
    refine ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball
      fun ℓ hℓ => ?_) hball, hH⟩
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mem_ball_zero_iff] at hℓ
    have h1 : ‖ℓ‖ ^ q ≤ 1 := Real.rpow_le_one (norm_nonneg _) hℓ.le hq0.le
    have h2 := hF1 ℓ
    have h3 := fourSq_nonneg ρ ℓ
    have h4 : 0 ≤ ‖ℓ‖ ^ q := Real.rpow_nonneg (norm_nonneg _) _
    nlinarith
  have hH0 : ∫⁻ ℓ, ENNReal.ofReal (fourSq ρ ℓ) < ⊤ := by
    rw [← lintegral_add_compl _ measurableSet_ball]
    refine ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball
      fun ℓ hℓ => ?_) hball, lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball.compl
      fun ℓ hℓ => ?_) hH⟩
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hF1 ℓ)
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hℓ
      have h1 : 1 ≤ ‖ℓ‖ ^ q := Real.one_le_rpow hℓ hq0.le
      have h3 := fourSq_nonneg ρ ℓ
      nlinarith
  -- mollifications
  set ρn : ℕ → OneParticle d → ℝ := fun n => mollify n ρ with hρn
  have hρnc : ∀ n, Continuous (ρn n) := fun n =>
    (contDiff_mollify n hρi.locallyIntegrable).continuous
  have hρni : ∀ n, Integrable (ρn n) := fun n => integrable_mollify n hρi
  have hρnb : ∀ n, ∃ B, ∀ x, |ρn n x| ≤ B := by
    intro n
    obtain ⟨C, hC⟩ := exists_eta_le (d := d) n
    refine ⟨C, fun x => ?_⟩
    rw [abs_of_nonneg (mollify_nonneg n hρ0 x), mollify_apply]
    calc ∫ t, eta n (x - t) * ρ t ≤ ∫ t, C * ρ t :=
          integral_mono (integrable_eta_mul hρi.locallyIntegrable n x) (hρi.const_mul C)
            fun t => mul_le_mul_of_nonneg_right (hC _) (hρ0 t)
      _ = C := by rw [integral_const_mul, hρ1, mul_one]
  have hae := mollify_tendsto_ae hρi.locallyIntegrable
  set K := plancherelK d with hK
  have hK0 : 0 ≤ K := plancherelK_pos.le
  have hL2n : ∀ n, ∫⁻ x, ENNReal.ofReal (ρn n x ^ 2) ≤
      ENNReal.ofReal K * ∫⁻ ℓ, ENNReal.ofReal (fourSq ρ ℓ) := by
    intro n
    obtain ⟨B, hB⟩ := hρnb n
    exact (plancherel_le (hρnc n) (hρni n) hB).trans (mul_le_mul' le_rfl
      (lintegral_mono fun ℓ => ENNReal.ofReal_le_ofReal (fourSq_mollify_le hρi n ℓ)))
  have hL2 : ∫⁻ x, ENNReal.ofReal (ρ x ^ 2) ≤
      ENNReal.ofReal K * ∫⁻ ℓ, ENNReal.ofReal (fourSq ρ ℓ) := by
    calc ∫⁻ x, ENNReal.ofReal (ρ x ^ 2)
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (ρn n x ^ 2)) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with x hx
          exact (((ENNReal.continuous_ofReal.tendsto _).comp (hx.pow 2)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (ρn n x ^ 2)) atTop :=
          lintegral_liminf_le' fun n =>
            (ENNReal.measurable_ofReal.comp ((hρnc n).measurable.pow_const 2)).aemeasurable
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hL2n)
  refine ⟨hL2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH0), ?_⟩
  set J := ∫⁻ ℓ, ENNReal.ofReal (‖ℓ‖ ^ q * fourSq ρ ℓ) with hJdef
  refine ⟨K * 4 * J.toReal, fun z => ?_⟩
  have hpt : ∀ ℓ, fourSq ρ ℓ * (2 - 2 * Real.cos ⟪z, ℓ⟫) ≤
      4 * ‖z‖ ^ q * (‖ℓ‖ ^ q * fourSq ρ ℓ) := by
    intro ℓ
    have h1 := two_sub_two_cos_le (θ := ⟪z, ℓ⟫) hq0 hq2
    have h2 : |⟪z, ℓ⟫| ^ q ≤ ‖z‖ ^ q * ‖ℓ‖ ^ q := by
      rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm _ _) hq0.le
    have h3 := fourSq_nonneg ρ ℓ
    calc fourSq ρ ℓ * (2 - 2 * Real.cos ⟪z, ℓ⟫) ≤ fourSq ρ ℓ * (4 * |⟪z, ℓ⟫| ^ q) :=
          mul_le_mul_of_nonneg_left h1 h3
      _ ≤ fourSq ρ ℓ * (4 * (‖z‖ ^ q * ‖ℓ‖ ^ q)) :=
          mul_le_mul_of_nonneg_left (by linarith) h3
      _ = _ := by ring
  have hTn : ∀ n, ∫⁻ x, ENNReal.ofReal ((ρn n (x - z) - ρn n x) ^ 2) ≤
      ENNReal.ofReal K * (ENNReal.ofReal (4 * ‖z‖ ^ q) * J) := by
    intro n
    obtain ⟨B, hB⟩ := hρnb n
    have hc : Continuous fun x => ρn n (x - z) - ρn n x :=
      ((hρnc n).comp (continuous_id.sub continuous_const)).sub (hρnc n)
    have hi : Integrable fun x => ρn n (x - z) - ρn n x :=
      ((hρni n).comp_sub_right z).sub (hρni n)
    have hb : ∀ x, |ρn n (x - z) - ρn n x| ≤ 2 * B := fun x =>
      (abs_sub _ _).trans (by linarith [hB (x - z), hB x])
    refine (plancherel_le hc hi hb).trans (mul_le_mul' le_rfl ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ℓ => ?_
    rw [fourSq_translate (hρni n) z ℓ, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2c : 0 ≤ 2 - 2 * Real.cos ⟪z, ℓ⟫ := by linarith [Real.cos_le_one ⟪z, ℓ⟫]
    calc fourSq (ρn n) ℓ * (2 - 2 * Real.cos ⟪z, ℓ⟫)
        ≤ fourSq ρ ℓ * (2 - 2 * Real.cos ⟪z, ℓ⟫) :=
          mul_le_mul_of_nonneg_right (fourSq_mollify_le hρi n ℓ) h2c
      _ ≤ _ := hpt ℓ
  have hae2 : ∀ᵐ x ∂(volume : Measure (OneParticle d)),
      Tendsto (fun n => ρn n (x - z)) atTop (𝓝 (ρ (x - z))) :=
    (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae hae
  calc ∫⁻ x, ENNReal.ofReal ((ρ (x - z) - ρ x) ^ 2)
      = ∫⁻ x, liminf (fun n => ENNReal.ofReal ((ρn n (x - z) - ρn n x) ^ 2)) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae, hae2] with x hx hx2
        exact (((ENNReal.continuous_ofReal.tendsto _).comp ((hx2.sub hx).pow 2)).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ((ρn n (x - z) - ρn n x) ^ 2)) atTop :=
        lintegral_liminf_le' fun n => (ENNReal.measurable_ofReal.comp
          ((((hρnc n).comp (continuous_id.sub continuous_const)).sub
            (hρnc n)).measurable.pow_const 2)).aemeasurable
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (4 * ‖z‖ ^ q) * J) :=
        liminf_le_of_frequently_le' (Frequently.of_forall hTn)
    _ = ENNReal.ofReal (K * 4 * J.toReal * ‖z‖ ^ q) := by
        have e : K * 4 * J.toReal * ‖z‖ ^ q = K * ((4 * ‖z‖ ^ q) * J.toReal) := by ring
        rw [e, ENNReal.ofReal_mul hK0, ENNReal.ofReal_mul (p := 4 * ‖z‖ ^ q) (by positivity),
          ENNReal.ofReal_toReal hJ.ne]

end RieszPoincare.EuclidPosCore
