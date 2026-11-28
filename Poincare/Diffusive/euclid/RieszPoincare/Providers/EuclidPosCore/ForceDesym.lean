import RieszPoincare.Providers.EuclidPosCore.ForceConv
import RieszPoincare.Providers.EuclidPosCore.Steps

/-!
# Desymmetrization (`pr:macroeu#desymmetrized-equation`)

`∬ ⟪v(x) − v(y), ∇g(x−y)⟫ dμ dμ = 2 ∫ ρ ⟪v, F⟫` for compactly supported smooth `v`.

At fixed smoothing radius `r` the kernel `kR` is bounded and odd, so the symmetric form equals
`2 ∫ ρ ⟪v, forceR r⟫` (swap of variables); let `r = 1/(n+1) → 0`: the left side converges by
dominated convergence with the finite pair energy (`|⟪v(x)−v(y), kR(x−y)⟫| ≤ bsL|x−y|^{−s}`), the
right side by dominated convergence with `ρ (Mfun + bs) ∈ L¹` (source L2820–L2829, route
deviation: principal-value force instead of Fourier `L²` convergence).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidLimFirst

variable {d : ℕ} {s b : ℝ}

/-- Desymmetrization at a fixed smoothing radius. -/
lemma desym_R (hs : 0 < s) (hb : 0 < b) {r : ℝ} (hr : 0 < r) (μ : Measure (OneParticle d))
    [IsProbabilityMeasure μ] (hac : μ ≪ volume) {v : OneParticle d → OneParticle d}
    (hvc : Continuous v) {Mv : ℝ} (hMv : ∀ x, ‖v x‖ ≤ Mv) :
    ∫ p, ⟪v p.1 - v p.2, kR s b r (p.1 - p.2)⟫ ∂(μ.prod μ) =
      2 * ∫ x, dens μ x * ⟪v x, forceR s b r (dens μ) x⟫ := by
  set K := b * s * r ^ (-s - 1)
  have hK : ∀ z : OneParticle d, ‖kR s b r z‖ ≤ K := norm_kR_le_bdd hs hb hr
  have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv 0)
  have hkc := continuous_kR (d := d) (s := s) (b := b) hr
  have hint1 : Integrable (fun p : OneParticle d × OneParticle d =>
      ⟪v p.1, kR s b r (p.1 - p.2)⟫) (μ.prod μ) := by
    refine (integrable_const (Mv * K)).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((hvc.comp continuous_fst).inner (hkc.comp
        (continuous_fst.sub continuous_snd))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hMv _) (hK _) (norm_nonneg _) hMv0)
  have hint2 : Integrable (fun p : OneParticle d × OneParticle d =>
      ⟪v p.2, kR s b r (p.1 - p.2)⟫) (μ.prod μ) := by
    refine (integrable_const (Mv * K)).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((hvc.comp continuous_snd).inner (hkc.comp
        (continuous_fst.sub continuous_snd))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hMv _) (hK _) (norm_nonneg _) hMv0)
  have hswap : ∫ p, ⟪v p.2, kR s b r (p.1 - p.2)⟫ ∂(μ.prod μ) =
      -∫ p, ⟪v p.1, kR s b r (p.1 - p.2)⟫ ∂(μ.prod μ) := by
    rw [← integral_prod_swap (fun p : OneParticle d × OneParticle d =>
      ⟪v p.2, kR s b r (p.1 - p.2)⟫), ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [← neg_sub, kR_neg, inner_neg_right]
  have e1 : ∫ p, ⟪v p.1 - v p.2, kR s b r (p.1 - p.2)⟫ ∂(μ.prod μ) =
      2 * ∫ p, ⟪v p.1, kR s b r (p.1 - p.2)⟫ ∂(μ.prod μ) := by
    simp_rw [inner_sub_left]
    rw [integral_sub hint1 hint2, hswap]; ring
  rw [e1]
  congr 1
  rw [integral_prod _ hint1]
  have hρ : ∀ x, ∫ y, kR s b r (x - y) ∂μ = forceR s b r (dens μ) x := by
    intro x
    rw [← integral_rnDeriv_smul hac, forceR]
    rw [← integral_sub_left_eq_self (fun z => dens μ (x - z) • kR s b r z) volume x]
    simp only [sub_sub_cancel]
    rfl
  have hinner : ∀ x, ∫ y, ⟪v x, kR s b r (x - y)⟫ ∂μ = ⟪v x, forceR s b r (dens μ) x⟫ := by
    intro x
    rw [integral_inner, hρ]
    refine (integrable_const K).mono' (hkc.comp (continuous_const.sub continuous_id)
      ).aestronglyMeasurable (ae_of_all _ fun y => hK _)
  simp_rw [hinner]
  rw [← integral_toReal_rnDeriv_mul hac]
  rfl

lemma ae_ne_diag {t₀ : ℝ} (ht : 0 < t₀) (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ]
    (hE : pairEnergy t₀ μ < ⊤) : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
  have hm : Measurable fun p : OneParticle d × OneParticle d => edist p.1 p.2 ^ (-t₀) :=
    (continuous_fst.edist continuous_snd).measurable.pow_const _
  have hlt : ∫⁻ p, edist p.1 p.2 ^ (-t₀) ∂(μ.prod μ) ≠ ⊤ := by
    rw [lintegral_prod_edist]; exact hE.ne
  filter_upwards [ae_lt_top hm hlt] with p hp
  intro heq
  rw [heq, edist_self, ENNReal.zero_rpow_of_neg (by linarith)] at hp
  exact lt_irrefl _ hp

lemma integrable_pair_majorant (hs : 0 < s) {t₀ : ℝ} (hst : s ≤ t₀)
    (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ] (hE : pairEnergy t₀ μ < ⊤)
    {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun p : OneParticle d × OneParticle d => c * ‖p.1 - p.2‖ ^ (-s)) (μ.prod μ) := by
  refine ⟨(measurable_const.mul ((continuous_fst.sub continuous_snd).norm.measurable.pow_const
    _)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hpt : ∀ p : OneParticle d × OneParticle d, ‖c * ‖p.1 - p.2‖ ^ (-s)‖ₑ ≤
      ENNReal.ofReal c * (1 + edist p.1 p.2 ^ (-t₀)) := by
    intro p
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ENNReal.ofReal (c * ‖p.1 - p.2‖ ^ (-s)) ≤
          ENNReal.ofReal (c * (1 + ‖p.1 - p.2‖ ^ (-t₀))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (rpow_neg_le_one_add hs hst _) hc)
      _ = ENNReal.ofReal c * (1 + ENNReal.ofReal (‖p.1 - p.2‖ ^ (-t₀))) := by
          rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add zero_le_one
            (Real.rpow_nonneg (norm_nonneg _) _), ENNReal.ofReal_one]
      _ ≤ _ := by gcongr; exact ofReal_rpow_le_edist (by linarith) _ _
  calc ∫⁻ p, ‖c * ‖p.1 - p.2‖ ^ (-s)‖ₑ ∂(μ.prod μ)
      ≤ ∫⁻ p, ENNReal.ofReal c * (1 + edist p.1 p.2 ^ (-t₀)) ∂(μ.prod μ) := lintegral_mono hpt
    _ = ENNReal.ofReal c * (1 + pairEnergy t₀ μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_prod_edist]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hE⟩)

lemma integrable_Mfun_sq {ρ : OneParticle d → ℝ} (hρm : Measurable ρ)
    (hM : ∫⁻ x, Mfun s b ρ x ^ 2 < ⊤) :
    Integrable fun x => (Mfun s b ρ x).toReal ^ 2 := by
  refine integrable_of_abs_le ((measurable_Mfun hρm).ennreal_toReal.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => le_of_eq (abs_of_nonneg (sq_nonneg _))) (lt_of_le_of_lt ?_ hM)
  refine lintegral_mono fun x => ?_
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  exact pow_le_pow_left₀ zero_le ENNReal.ofReal_toReal_le 2

/-- **Desymmetrization.** -/
theorem desym (hd : 1 ≤ d) (hs : 0 < s) (hb : 0 < b) (hsd : s < d) (hds : (d : ℝ) - 2 < s)
    (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ] (hac : μ ≪ volume) {t₀ : ℝ}
    (hst : s < t₀) (hE : pairEnergy t₀ μ < ⊤)
    (hL2 : ∫⁻ x, ENNReal.ofReal (dens μ x ^ 2) < ⊤) {C : ℝ}
    (hTr : ∀ z : OneParticle d, ∫⁻ x, ENNReal.ofReal ((dens μ (x - z) - dens μ x) ^ 2) ≤
      ENNReal.ofReal (C * ‖z‖ ^ (2 - ((d : ℝ) - s))))
    {v : OneParticle d → OneParticle d} (hv : ContDiff ℝ ∞ v) (hvs : HasCompactSupport v) :
    ∫ p, ⟪v p.1 - v p.2, gradient (rieszG s b) (p.1 - p.2)⟫ ∂(μ.prod μ) =
      2 * ∫ x, dens μ x * ⟪v x, force s b (dens μ) x⟫ := by
  set ρ := dens μ with hρdef
  have hρm : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => ENNReal.toReal_nonneg
  have hρi : Integrable ρ := Measure.integrable_toReal_rnDeriv
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hvs hv (by simp)
  obtain ⟨Mv, hMv⟩ := hv.continuous.bounded_above_of_compact_support hvs
  have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv 0)
  have hvc := hv.continuous
  -- left side
  have hlimL : Tendsto (fun n => ∫ p, ⟪v p.1 - v p.2, kR s b (rseq n) (p.1 - p.2)⟫ ∂(μ.prod μ))
      atTop (𝓝 (∫ p, ⟪v p.1 - v p.2, gradient (rieszG s b) (p.1 - p.2)⟫ ∂(μ.prod μ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p => b * s * L * ‖p.1 - p.2‖ ^ (-s)) (fun n => ?_)
      (integrable_pair_majorant hs hst.le μ hE (by positivity)) (fun n => ae_of_all _ fun p => ?_)
      ?_
    · exact (((hvc.comp continuous_fst).sub (hvc.comp continuous_snd)).inner
        ((continuous_kR (rseq_pos n)).comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      by_cases hp : p.1 = p.2
      · rw [hp, sub_self, norm_zero, zero_mul]
        positivity
      have hz : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
      calc ‖v p.1 - v p.2‖ * ‖kR s b (rseq n) (p.1 - p.2)‖
          ≤ (L * ‖p.1 - p.2‖) * (b * s * ‖p.1 - p.2‖ ^ (-s - 1)) :=
            mul_le_mul (by simpa [dist_eq_norm] using hL.dist_le_mul p.1 p.2)
              (norm_kR_le hs hb _) (norm_nonneg _) (by positivity)
        _ = b * s * L * ‖p.1 - p.2‖ ^ (-s) := by
            rw [Real.rpow_sub_one hz.ne']; field_simp
    · filter_upwards [ae_ne_diag (by linarith) μ hE] with p hp
      rw [gradient_rieszG_eq_kG s b (sub_ne_zero.2 hp)]
      exact tendsto_const_nhds.inner (tendsto_kR (sub_ne_zero.2 hp) rseq_tendsto)
  -- right side
  set c := b * s * ∫ y, ρ y with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ ∫ y, ρ y := integral_nonneg hρ0
    positivity
  have hM := lintegral_Mfun_sq_lt_top hd hs hb hsd hds hρm hTr
  have hρ2 : Integrable fun x => ρ x ^ 2 :=
    integrable_of_abs_le (hρm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => le_of_eq (abs_of_nonneg (sq_nonneg _))) hL2
  have hbi : Integrable fun x => Mv * (ρ x ^ 2 + (Mfun s b ρ x).toReal ^ 2 + c * ρ x) :=
    ((hρ2.add (integrable_Mfun_sq hρm hM)).add (hρi.const_mul c)).const_mul Mv
  have hlimR : Tendsto (fun n => ∫ x, ρ x * ⟪v x, forceR s b (rseq n) ρ x⟫) atTop
      (𝓝 (∫ x, ρ x * ⟪v x, force s b ρ x⟫)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => Mv * (ρ x ^ 2 + (Mfun s b ρ x).toReal ^ 2 + c * ρ x)) (fun n => ?_) hbi
      (fun n => ?_) ?_
    · exact hρm.aestronglyMeasurable.mul (hvc.aestronglyMeasurable.inner
        (measurable_forceR hρm (rseq_pos n)).aestronglyMeasurable)
    · filter_upwards [ae_Mfun_lt_top hd hs hb hsd hds hρm hTr] with x hx
      have h1 := norm_forceR_le hs hb hρm hρ0 hρi hx (rseq_pos n)
      set m := (Mfun s b ρ x).toReal
      have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 x)]
      have h2 : |⟪v x, forceR s b (rseq n) ρ x⟫| ≤ Mv * (m + c) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (hMv x) h1 (norm_nonneg _) hMv0)
      calc ρ x * |⟪v x, forceR s b (rseq n) ρ x⟫| ≤ ρ x * (Mv * (m + c)) :=
            mul_le_mul_of_nonneg_left h2 (hρ0 x)
        _ ≤ Mv * (ρ x ^ 2 + m ^ 2 + c * ρ x) := by
            have := hρ0 x
            nlinarith [sq_nonneg (ρ x - m), mul_nonneg hMv0 (mul_nonneg this hm0)]
    · filter_upwards [ae_Mfun_lt_top hd hs hb hsd hds hρm hTr] with x hx
      exact tendsto_const_nhds.mul (tendsto_const_nhds.inner
        (tendsto_forceR hd hs hb hρm hρ0 hρi hx))
  have heq : ∀ n, ∫ p, ⟪v p.1 - v p.2, kR s b (rseq n) (p.1 - p.2)⟫ ∂(μ.prod μ) =
      2 * ∫ x, ρ x * ⟪v x, forceR s b (rseq n) ρ x⟫ := fun n =>
    desym_R hs hb (rseq_pos n) μ hac hvc hMv
  exact tendsto_nhds_unique hlimL ((hlimR.const_mul 2).congr fun n => (heq n).symm)

end RieszPoincare.EuclidPosCore
