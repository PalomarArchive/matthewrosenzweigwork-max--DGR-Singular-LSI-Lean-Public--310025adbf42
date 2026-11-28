import RieszPoincare.Providers.EuclidFourier.ShearFourier

/-!
# Fixed-frequency straight-shear identity

For a finite measure `μ` on `ℝ^d` with finite `s`-energy and `k ≠ 0` (`shear_identity_k`):

  `Γ(s/2) ∬ shearK s k (x − y) dμ dμ = ∫ shearF s k ℓ |μ̂(ℓ)|² dℓ`,

both sides absolutely integrable.  Route: Gaussian subordination in `τ` on both sides
(`integral_phiT_sub`, `integral_mT_sub`), the Gaussian Fourier pairing `pair_fourier` for each
`τ`, and two Fubini exchanges justified by `lintegral_abs_phiT_le` and `lintegral_abs_mT_le`
(the latter integrable against `|μ̂|²` by `fourier_energy_le`).
-/

open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace ENNReal

namespace RieszPoincare.EuclidFourier

variable {d : ℕ}

/-- Fubini over `(0,∞) × X` from a lintegral bound of the `τ`-integral. -/
lemma integral_Ioi_swap {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {f : ℝ → X → ℝ} (hf : Measurable (Function.uncurry f)) {B : X → ℝ≥0∞}
    (hB : ∀ᵐ x ∂ν, ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal |f τ x| ≤ B x)
    (hBi : ∫⁻ x, B x ∂ν < ⊤) :
    Integrable (fun x => ∫ τ in Ioi (0 : ℝ), f τ x) ν ∧
    ∫ x, (∫ τ in Ioi (0 : ℝ), f τ x) ∂ν = ∫ τ in Ioi (0 : ℝ), ∫ x, f τ x ∂ν := by
  have hint : Integrable (Function.uncurry fun (x : X) (τ : ℝ) => f τ x)
      (ν.prod (volume.restrict (Ioi 0))) := by
    refine ⟨(hf.comp measurable_swap).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hm : Measurable fun q : X × ℝ => ‖f q.2 q.1‖ₑ := (hf.comp measurable_swap).enorm
    show ∫⁻ q, ‖f q.2 q.1‖ₑ ∂(ν.prod (volume.restrict (Ioi 0))) < ⊤
    rw [lintegral_prod _ hm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hBi
    filter_upwards [hB] with x hx
    simp_rw [Real.enorm_eq_ofReal_abs]
    exact hx
  exact ⟨hint.integral_prod_left, integral_integral_swap hint⟩

/-- `‖x−y‖^{-s}` (real, junk `0` on the diagonal) is dominated by `edist x y ^ (-s)`. -/
lemma ofReal_rpow_le_edist {s : ℝ} (hs : 0 < s) (x y : OneParticle d) :
    ENNReal.ofReal (‖x - y‖ ^ (-s)) ≤ edist x y ^ (-s) := by
  by_cases hxy : x = y
  · subst hxy; simp [Real.zero_rpow (by linarith : -s ≠ 0)]
  · have hz : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_pos hz]

/-- Pointwise bound `|shearK s k z| ≤ (s(d−1) + s(s+2)) |k|² |z|^{-s}`. -/
lemma abs_shearK_le {s : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (k z : OneParticle d) :
    |shearK s k z| ≤ (s * ((d : ℝ) - 1) + s * (s + 2)) * ‖k‖ ^ 2 * ‖z‖ ^ (-s) := by
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have ha : 0 ≤ s * ((d : ℝ) - 1) := mul_nonneg hs.le hd1
  have hb : 0 ≤ s * (s + 2) := by positivity
  by_cases hz : z = 0
  · subst hz; simp only [shearK, inner_zero_right, Real.cos_zero, sub_self, mul_zero, zero_mul,
      abs_zero]
    exact mul_nonneg (mul_nonneg (add_nonneg ha hb) (sq_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hA0 : 0 ≤ 2 * (1 - Real.cos ⟪k, z⟫) := by have := one_sub_cos_nonneg ⟪k, z⟫; linarith
  have hA := two_one_sub_cos_le k z
  have hp0 := proj_nonneg k z
  have hp1 := proj_le k z
  have e2 : ‖z‖ ^ (-s - 2) = ‖z‖ ^ (-s) / ‖z‖ ^ 2 := by rw [Real.rpow_sub hz0, Real.rpow_two]
  have e4 : ‖z‖ ^ (-s - 4) = ‖z‖ ^ (-s) / ‖z‖ ^ 4 := by
    rw [Real.rpow_sub hz0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hzs : 0 < ‖z‖ ^ (-s) := Real.rpow_pos_of_pos hz0 _
  unfold shearK
  rw [e2, e4, abs_mul, abs_of_nonneg hA0]
  have hin : |s * ((d : ℝ) - 1) * (‖z‖ ^ (-s) / ‖z‖ ^ 2) -
      s * (s + 2) * proj k z * (‖z‖ ^ (-s) / ‖z‖ ^ 4)| ≤
      (s * ((d : ℝ) - 1) + s * (s + 2)) * (‖z‖ ^ (-s) / ‖z‖ ^ 2) := by
    have h4 : proj k z * (‖z‖ ^ (-s) / ‖z‖ ^ 4) ≤ ‖z‖ ^ (-s) / ‖z‖ ^ 2 := by
      rw [show ‖z‖ ^ (-s) / ‖z‖ ^ 2 = ‖z‖ ^ 2 * (‖z‖ ^ (-s) / ‖z‖ ^ 4) by field_simp]
      exact mul_le_mul_of_nonneg_right hp1 (by positivity)
    have h4' : 0 ≤ proj k z * (‖z‖ ^ (-s) / ‖z‖ ^ 4) := by positivity
    have h2' : 0 ≤ ‖z‖ ^ (-s) / ‖z‖ ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_left h4 hb
    have h6 := mul_nonneg hb h4'
    have h7 := mul_nonneg ha h2'
    rw [abs_le]; constructor <;> nlinarith
  calc 2 * (1 - Real.cos ⟪k, z⟫) * |s * ((d : ℝ) - 1) * (‖z‖ ^ (-s) / ‖z‖ ^ 2) -
        s * (s + 2) * proj k z * (‖z‖ ^ (-s) / ‖z‖ ^ 4)|
      ≤ (‖k‖ ^ 2 * ‖z‖ ^ 2) * ((s * ((d : ℝ) - 1) + s * (s + 2)) * (‖z‖ ^ (-s) / ‖z‖ ^ 2)) :=
        mul_le_mul hA hin (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

lemma measurable_shearK (s : ℝ) (k : OneParticle d) : Measurable (shearK (d := d) s k) := by
  unfold shearK proj; fun_prop

lemma measurable_phiT (k : OneParticle d) :
    Measurable (Function.uncurry fun τ (z : OneParticle d) => phiT τ k z) := by
  unfold phiT proj; fun_prop

lemma measurable_mT (k : OneParticle d) :
    Measurable (Function.uncurry fun τ (ℓ : OneParticle d) => mT τ k ℓ) := by
  unfold mT gam proj; fun_prop

lemma ae_ne_point (hd : 1 ≤ d) (v : OneParticle d) : ∀ᵐ ℓ : OneParticle d, ℓ ≠ v := by
  have : Nontrivial (OneParticle d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; omega)
  have h0 : volume ({v} : Set (OneParticle d)) = 0 := measure_singleton v
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ℓ hℓ
  exact fun h => hℓ (by simp [h])

/-- Translated local integrability of `|ℓ|^{s−d}`. -/
lemma lintegral_ball_shift_lt_top {s : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (r : ℝ) (v : OneParticle d) :
    ∫⁻ ℓ in Metric.ball (0 : OneParticle d) r, ENNReal.ofReal (‖ℓ + v‖ ^ (s - d)) < ⊤ := by
  have hint : IntegrableOn (fun ξ : OneParticle d => ‖ξ‖ ^ (s - d))
      (Metric.ball 0 (r + ‖v‖)) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := (d : ℝ) - s) ?_ ?_ ?_ ?_
    · rw [finrank_euclideanSpace_fin]; exact hd
    · rw [finrank_euclideanSpace_fin]; linarith
    · refine Eventually.of_forall fun ξ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul, neg_sub]
    · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have hfin : ∫⁻ ξ in Metric.ball (0 : OneParticle d) (r + ‖v‖), ENNReal.ofReal (‖ξ‖ ^ (s - d)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ξ =>
      Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_lt_top
  set F : OneParticle d → ℝ≥0∞ := (Metric.ball v r).indicator fun ξ => ENNReal.ofReal (‖ξ‖ ^ (s - d))
  have hshift : ∫⁻ ℓ in Metric.ball (0 : OneParticle d) r, ENNReal.ofReal (‖ℓ + v‖ ^ (s - d)) =
      ∫⁻ ℓ, F (ℓ + v) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun ℓ => ?_
    simp only [F, Set.indicator, Metric.mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_right]
  rw [hshift, lintegral_add_right_eq_self F v, lintegral_indicator measurableSet_ball]
  refine lt_of_le_of_lt (lintegral_mono_set ?_) hfin
  intro ξ hξ
  simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at hξ ⊢
  calc ‖ξ‖ = ‖(ξ - v) + v‖ := by rw [sub_add_cancel]
    _ ≤ ‖ξ - v‖ + ‖v‖ := norm_add_le _ _
    _ < r + ‖v‖ := by linarith

/-- `∫ shearDom · |μ̂|² < ∞` for `μ` of finite `s`-energy. -/
lemma lintegral_shearDom_lt_top (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] {s : ℝ}
    (hs : 0 < s) (hsd : s < d) (hd : 1 ≤ d) (k : OneParticle d)
    (hE : ∫⁻ p, edist p.1 p.2 ^ (-s) ∂(μ.prod μ) < ⊤) :
    ∫⁻ ℓ, ENNReal.ofReal (shearDom s k ℓ) * ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2) < ⊤ := by
  set M := μ.real univ
  have hc := cRiesz_pos (d := d) hsd
  have hcF : 0 ≤ cFar d s := by
    unfold cFar
    have := Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) - s) / 2 + 1)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < ((d : ℝ) - s) / 2 + 2)
    positivity
  have hcf : 0 ≤ cFar d s * ‖k‖ ^ 2 := mul_nonneg hcF (sq_nonneg _)
  have hcm : Measurable fun ℓ : OneParticle d => ‖charFun μ ℓ‖ ^ 2 :=
    (measurable_charFun.norm).pow_const 2
  -- far part
  have hfar : ∫⁻ ℓ, ENNReal.ofReal (cFar d s * ‖k‖ ^ 2 * ‖ℓ‖ ^ (s - d) * ‖charFun μ ℓ‖ ^ 2) < ⊤ := by
    have hE' := fourier_energy_le μ hs hsd
    have hfin : ∫⁻ ℓ, ENNReal.ofReal (cRiesz d s * ‖ℓ‖ ^ (s - d) * ‖charFun μ ℓ‖ ^ 2) < ⊤ :=
      lt_of_le_of_lt hE' (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)
    have heq : ∀ ℓ : OneParticle d, ENNReal.ofReal (cFar d s * ‖k‖ ^ 2 * ‖ℓ‖ ^ (s - d) *
        ‖charFun μ ℓ‖ ^ 2) = ENNReal.ofReal (cFar d s * ‖k‖ ^ 2 / cRiesz d s) *
        ENNReal.ofReal (cRiesz d s * ‖ℓ‖ ^ (s - d) * ‖charFun μ ℓ‖ ^ 2) := by
      intro ℓ; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
    simp_rw [heq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  -- near part
  set r := 4 * ‖k‖
  have hnear : ∫⁻ ℓ in Metric.ball (0 : OneParticle d) r, ENNReal.ofReal (16 * ‖k‖ ^ 2 *
      cRiesz d s * M ^ 2) * (ENNReal.ofReal 2 * ENNReal.ofReal (‖ℓ + 0‖ ^ (s - d)) +
        ENNReal.ofReal (‖ℓ + k‖ ^ (s - d)) + ENNReal.ofReal (‖ℓ + -k‖ ^ (s - d))) < ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hm : ∀ v : OneParticle d, Measurable fun ℓ : OneParticle d =>
        ENNReal.ofReal (‖ℓ + v‖ ^ (s - d)) := fun v =>
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [lintegral_add_left (f := fun ℓ => ENNReal.ofReal 2 * ENNReal.ofReal (‖ℓ + 0‖ ^ (s - d)) +
        ENNReal.ofReal (‖ℓ + k‖ ^ (s - d))) (((hm 0).const_mul _).add (hm k)),
      lintegral_add_left (f := fun ℓ => ENNReal.ofReal 2 * ENNReal.ofReal (‖ℓ + 0‖ ^ (s - d)))
        ((hm 0).const_mul _), lintegral_const_mul _ (hm 0)]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp)
      (lintegral_ball_shift_lt_top hs hd r 0), lintegral_ball_shift_lt_top hs hd r k⟩,
      lintegral_ball_shift_lt_top hs hd r (-k)⟩
  have hle : ∀ ℓ : OneParticle d, ENNReal.ofReal (shearDom s k ℓ) *
      ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2) ≤
      ENNReal.ofReal (cFar d s * ‖k‖ ^ 2 * ‖ℓ‖ ^ (s - d) * ‖charFun μ ℓ‖ ^ 2) +
      (Metric.ball (0 : OneParticle d) r).indicator (fun ℓ => ENNReal.ofReal (16 * ‖k‖ ^ 2 *
        cRiesz d s * M ^ 2) * (ENNReal.ofReal 2 * ENNReal.ofReal (‖ℓ + 0‖ ^ (s - d)) +
        ENNReal.ofReal (‖ℓ + k‖ ^ (s - d)) + ENNReal.ofReal (‖ℓ + -k‖ ^ (s - d)))) ℓ := by
    intro ℓ
    by_cases hf : 4 * ‖k‖ ≤ ‖ℓ‖
    · rw [shearDom, if_pos hf, ← ENNReal.ofReal_mul (by positivity)]
      exact le_add_right le_rfl
    · rw [shearDom, if_neg hf]
      have hb : ℓ ∈ Metric.ball (0 : OneParticle d) r := by
        simp only [Metric.mem_ball, dist_zero_right]; push Not at hf; exact hf
      rw [Set.indicator_of_mem hb]
      refine le_add_left ?_
      have hM := norm_charFun_sq_le μ ℓ
      simp only [add_zero, ← sub_eq_add_neg]
      rw [← ENNReal.ofReal_mul (by positivity)]
      have hX : 0 ≤ 16 * ‖k‖ ^ 2 * cRiesz d s * (2 * ‖ℓ‖ ^ (s - d) + ‖ℓ + k‖ ^ (s - d) +
          ‖ℓ - k‖ ^ (s - d)) := by positivity
      calc ENNReal.ofReal (16 * ‖k‖ ^ 2 * cRiesz d s * (2 * ‖ℓ‖ ^ (s - d) + ‖ℓ + k‖ ^ (s - d) +
            ‖ℓ - k‖ ^ (s - d)) * ‖charFun μ ℓ‖ ^ 2)
          ≤ ENNReal.ofReal (16 * ‖k‖ ^ 2 * cRiesz d s * M ^ 2 * (2 * ‖ℓ‖ ^ (s - d) +
            ‖ℓ + k‖ ^ (s - d) + ‖ℓ - k‖ ^ (s - d))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc 16 * ‖k‖ ^ 2 * cRiesz d s * (2 * ‖ℓ‖ ^ (s - d) + ‖ℓ + k‖ ^ (s - d) +
                  ‖ℓ - k‖ ^ (s - d)) * ‖charFun μ ℓ‖ ^ 2
                ≤ 16 * ‖k‖ ^ 2 * cRiesz d s * (2 * ‖ℓ‖ ^ (s - d) + ‖ℓ + k‖ ^ (s - d) +
                  ‖ℓ - k‖ ^ (s - d)) * M ^ 2 := mul_le_mul_of_nonneg_left hM hX
              _ = _ := by ring
        _ = _ := by
            rw [ENNReal.ofReal_mul (p := 16 * ‖k‖ ^ 2 * cRiesz d s * M ^ 2) (by positivity),
              ENNReal.ofReal_add (p := 2 * ‖ℓ‖ ^ (s - d) + ‖ℓ + k‖ ^ (s - d)) (by positivity)
                (by positivity),
              ENNReal.ofReal_add (p := 2 * ‖ℓ‖ ^ (s - d)) (by positivity) (by positivity),
              ENNReal.ofReal_mul (p := 2) (by norm_num)]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_add_left (f := fun ℓ => ENNReal.ofReal (cFar d s * ‖k‖ ^ 2 * ‖ℓ‖ ^ (s - d) *
      ‖charFun μ ℓ‖ ^ 2)) (ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable
        fun ℓ : OneParticle d => cFar d s * ‖k‖ ^ 2 * ‖ℓ‖ ^ (s - d)).mul hcm)),
    lintegral_indicator measurableSet_ball]
  exact ENNReal.add_lt_top.2 ⟨hfar, hnear⟩

/-- **Fixed-frequency straight-shear identity.** -/
theorem shear_identity_k (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 < s)
    (hsd : s < d) (hd : 1 ≤ d) {k : OneParticle d} (hk : k ≠ 0)
    (hE : ∫⁻ p, edist p.1 p.2 ^ (-s) ∂(μ.prod μ) < ⊤) :
    Integrable (fun p : OneParticle d × OneParticle d => shearK s k (p.1 - p.2)) (μ.prod μ) ∧
    Integrable (fun ℓ => shearF s k ℓ * ‖charFun μ ℓ‖ ^ 2) ∧
    Real.Gamma (s / 2) * ∫ p, shearK s k (p.1 - p.2) ∂(μ.prod μ) =
      ∫ ℓ, shearF s k ℓ * ‖charFun μ ℓ‖ ^ 2 := by
  have hcf : Measurable fun ℓ : OneParticle d => ‖charFun μ ℓ‖ ^ 2 :=
    (measurable_charFun.norm).pow_const 2
  have hEs : ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (-s)) ∂(μ.prod μ) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun p => ofReal_rpow_le_edist hs p.1 p.2) hE
  -- integrability of the physical kernel
  have hKi : Integrable (fun p : OneParticle d × OneParticle d => shearK s k (p.1 - p.2))
      (μ.prod μ) := by
    refine ⟨((measurable_shearK s k).comp (by fun_prop)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ p, ‖shearK s k (p.1 - p.2)‖ₑ ∂(μ.prod μ)
        ≤ ∫⁻ p, ENNReal.ofReal ((s * ((d : ℝ) - 1) + s * (s + 2)) * ‖k‖ ^ 2) *
            ENNReal.ofReal (‖p.1 - p.2‖ ^ (-s)) ∂(μ.prod μ) := by
          refine lintegral_mono fun p => ?_
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by
            have : (0 : ℝ) ≤ (d : ℝ) - 1 := by
              have : (1 : ℝ) ≤ d := by exact_mod_cast hd
              linarith
            positivity)]
          exact ENNReal.ofReal_le_ofReal (abs_shearK_le hs hd k _)
      _ < ⊤ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hEs
  -- physical swap
  obtain ⟨-, hP⟩ := integral_Ioi_swap (ν := μ.prod μ)
    (f := fun τ (p : OneParticle d × OneParticle d) => τ ^ (s / 2 - 1) * phiT τ k (p.1 - p.2))
    (by
      have := (measurable_phiT (d := d) k).comp
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).sub
          (measurable_snd.comp measurable_snd)))
      exact (measurable_fst.pow_const _).mul this)
    (B := fun p => ENNReal.ofReal (cPhys d s * ‖k‖ ^ 2 * ‖p.1 - p.2‖ ^ (-s)))
    (Eventually.of_forall fun p => lintegral_abs_phiT_le hs hd k _)
    (by
      have hc := cPhys_nonneg (d := d) hs hd
      simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ cPhys d s * ‖k‖ ^ 2)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hEs)
  -- Fourier swap
  have hmTi : ∀ τ ∈ Ioi (0 : ℝ), Integrable (fun ℓ => mT τ k ℓ) := fun τ hτ =>
    (integrable_mT hτ hk 0).congr (Eventually.of_forall fun ℓ => by simp)
  obtain ⟨hFi, hF⟩ := integral_Ioi_swap (ν := volume)
    (f := fun τ (ℓ : OneParticle d) => τ ^ (s / 2 - 1) * mT τ k ℓ * ‖charFun μ ℓ‖ ^ 2)
    (by
      have h1 := measurable_mT (d := d) k
      exact ((measurable_fst.pow_const _).mul h1).mul (hcf.comp measurable_snd))
    (B := fun ℓ => ENNReal.ofReal (shearDom s k ℓ) * ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2))
    (by
      filter_upwards [ae_ne_point hd 0, ae_ne_point hd (-k), ae_ne_point hd k] with ℓ h0 h1 h2
      have h1' : ℓ + k ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
      have h2' : ℓ - k ≠ 0 := sub_ne_zero.2 h2
      calc ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal |τ ^ (s / 2 - 1) * mT τ k ℓ * ‖charFun μ ℓ‖ ^ 2|
          = ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal |τ ^ (s / 2 - 1) * mT τ k ℓ| *
              ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2) := by
            refine lintegral_congr fun τ => ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖charFun μ ℓ‖), ENNReal.ofReal_mul (abs_nonneg _)]
        _ = (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal |τ ^ (s / 2 - 1) * mT τ k ℓ|) *
              ENNReal.ofReal (‖charFun μ ℓ‖ ^ 2) :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := by gcongr; exact lintegral_abs_mT_le hs hsd hk h0 h1' h2')
    (lintegral_shearDom_lt_top μ hs hsd hd k hE)
  -- pointwise identifications
  have hFae : (fun ℓ => ∫ τ in Ioi (0 : ℝ), τ ^ (s / 2 - 1) * mT τ k ℓ * ‖charFun μ ℓ‖ ^ 2) =ᵐ[volume]
      fun ℓ => shearF s k ℓ * ‖charFun μ ℓ‖ ^ 2 := by
    filter_upwards [ae_ne_point hd 0, ae_ne_point hd (-k), ae_ne_point hd k] with ℓ h0 h1 h2
    have h1' : ℓ + k ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
    have h2' : ℓ - k ≠ 0 := sub_ne_zero.2 h2
    rw [integral_mul_const, integral_mT_sub hsd h0 h1' h2']
  refine ⟨hKi, hFi.congr hFae, ?_⟩
  rw [← integral_const_mul, ← integral_congr_ae hFae, hF]
  have hP' : ∫ p, Real.Gamma (s / 2) * shearK s k (p.1 - p.2) ∂(μ.prod μ) =
      ∫ τ in Ioi (0 : ℝ), ∫ p, τ ^ (s / 2 - 1) * phiT τ k (p.1 - p.2) ∂(μ.prod μ) := by
    rw [← hP]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    exact (integral_phiT_sub hs k (p.1 - p.2)).symm
  rw [hP']
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
  have hτ0 : (0 : ℝ) < τ := hτ
  rw [integral_const_mul]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  congr 1
  rw [← pair_fourier μ (hmTi τ hτ)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  exact phiT_eq_integral hτ0 hk (p.1 - p.2)

end RieszPoincare.EuclidFourier
