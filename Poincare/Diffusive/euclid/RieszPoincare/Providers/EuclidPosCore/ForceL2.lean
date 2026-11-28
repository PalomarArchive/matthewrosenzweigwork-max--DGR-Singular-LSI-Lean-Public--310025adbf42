import RieszPoincare.Providers.EuclidPosCore.ForceKernel
import RieszPoincare.Providers.AgreeEuclid.Potential

/-!
# The principal-value force `F = ∇(g*ρ)` and its `L²` bound

`force s b ρ x = ∫_{|z|<1} (ρ(x−z) − ρ(x)) ∇g(z) dz + ∫_{|z|≥1} ρ(x−z) ∇g(z) dz`.

* `ofReal ‖nearF x‖ ≤ Mfun x := ∫_{|z|<1} bs|z|^{−s−1} |ρ(x−z) − ρ(x)| dz`, `‖farF x‖ ≤ bs ∫ρ`;
* `lintegral_Mfun_sq_lt_top`: `∫ Mfun² < ∞`, by Cauchy–Schwarz in `z` with the splitting
  `|z|^{−s−1} = |z|^{−a/2} |z|^{−(a+q)/2}`, `a = (s+d)/2 < d`, `q = 2 − (d−s)`, and the
  translation bound `∫ |ρ(x−z) − ρ(x)|² dx ≤ C |z|^q`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidPosCore

open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore

variable {d : ℕ}

/-- Near part of the force. -/
noncomputable def nearF (s b : ℝ) (ρ : OneParticle d → ℝ) (x : OneParticle d) : OneParticle d :=
  ∫ z in ball (0 : OneParticle d) 1, (ρ (x - z) - ρ x) • kG s b z

/-- Far part of the force. -/
noncomputable def farF (s b : ℝ) (ρ : OneParticle d → ℝ) (x : OneParticle d) : OneParticle d :=
  ∫ z in (ball (0 : OneParticle d) 1)ᶜ, ρ (x - z) • kG s b z

/-- The principal-value force `∇(g*ρ)`. -/
noncomputable def force (s b : ℝ) (ρ : OneParticle d → ℝ) (x : OneParticle d) : OneParticle d :=
  nearF s b ρ x + farF s b ρ x

/-- The majorant of the near part. -/
noncomputable def Mfun (s b : ℝ) (ρ : OneParticle d → ℝ) (x : OneParticle d) : ℝ≥0∞ :=
  ∫⁻ z in ball (0 : OneParticle d) 1, ENNReal.ofReal (b * s * ‖z‖ ^ (-s - 1) * |ρ (x - z) - ρ x|)

/-- The smoothed force `∫ ρ(x−z) kR(z) dz`. -/
noncomputable def forceR (s b r : ℝ) (ρ : OneParticle d → ℝ) (x : OneParticle d) : OneParticle d :=
  ∫ z, ρ (x - z) • kR s b r z

variable {s b : ℝ} {ρ : OneParticle d → ℝ}

lemma ofReal_norm_nearF_le (hs : 0 < s) (hb : 0 < b) (x : OneParticle d) :
    ENNReal.ofReal ‖nearF s b ρ x‖ ≤ Mfun s b ρ x := by
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
  rw [← ofReal_norm, norm_smul, Real.norm_eq_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_kG_le hs hb z) (abs_nonneg _)

lemma norm_farF_le (hs : 0 < s) (hb : 0 < b) (hρ0 : ∀ x, 0 ≤ ρ x) (hρi : Integrable ρ)
    (x : OneParticle d) : ‖farF s b ρ x‖ ≤ b * s * ∫ y, ρ y := by
  have hi : Integrable (fun z => b * s * ρ (x - z)) := (hρi.comp_sub_left x).const_mul _
  calc ‖farF s b ρ x‖ ≤ ∫ z in (ball (0 : OneParticle d) 1)ᶜ, b * s * ρ (x - z) := by
        refine norm_integral_le_of_norm_le hi.integrableOn ?_
        refine (ae_restrict_iff' measurableSet_ball.compl).2 (ae_of_all _ fun z hz => ?_)
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 _), mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_kG_le_one hs hb hz) (hρ0 _)
    _ ≤ ∫ z, b * s * ρ (x - z) :=
        setIntegral_le_integral hi (ae_of_all _ fun z => by
          have := hρ0 (x - z); positivity)
    _ = b * s * ∫ y, ρ y := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun y => ρ y) volume x]

lemma ofReal_rpow_two {y : ℝ} (hy : 0 ≤ y) : ENNReal.ofReal y ^ (2 : ℝ) = ENNReal.ofReal (y ^ 2) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hy (by norm_num)]
  norm_cast

lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ (a / 2)) ^ 2 = x ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma measurable_Mfun (hρm : Measurable ρ) : Measurable (Mfun (d := d) s b ρ) := by
  unfold Mfun
  refine Measurable.lintegral_prod_right' (f := fun p : OneParticle d × OneParticle d =>
    ENNReal.ofReal (b * s * ‖p.2‖ ^ (-s - 1) * |ρ (p.1 - p.2) - ρ p.1|)) ?_
  refine ENNReal.measurable_ofReal.comp ?_
  exact ((measurable_const.mul (measurable_snd.norm.pow_const _)).mul
    ((hρm.comp (measurable_fst.sub measurable_snd)).sub (hρm.comp measurable_fst)).abs)

lemma ae_ne_zero (hd : 1 ≤ d) : ∀ᵐ z ∂(volume : Measure (OneParticle d)), z ≠ 0 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [ae_iff]
  have : {a : OneParticle d | ¬a ≠ 0} = {0} := by ext a; simp
  rw [this]
  exact measure_singleton 0

/-- **`∫ Mfun² < ∞`.** -/
theorem lintegral_Mfun_sq_lt_top (hd : 1 ≤ d) (hs : 0 < s) (hb : 0 < b) (hsd : s < d)
    (hds : (d : ℝ) - 2 < s) (hρm : Measurable ρ) {C : ℝ}
    (hTr : ∀ z : OneParticle d, ∫⁻ x, ENNReal.ofReal ((ρ (x - z) - ρ x) ^ 2) ≤
      ENNReal.ofReal (C * ‖z‖ ^ (2 - ((d : ℝ) - s)))) :
    ∫⁻ x, Mfun s b ρ x ^ 2 < ⊤ := by
  set q : ℝ := 2 - ((d : ℝ) - s) with hq
  set a : ℝ := (s + d) / 2 with ha
  have hq0 : 0 < q := by simp only [q]; linarith
  have had : a < d := by simp only [a]; linarith
  have haq : 0 < a + q := by simp only [a, q]; linarith
  set B := ball (0 : OneParticle d) 1
  set f : OneParticle d → ℝ≥0∞ := fun z => ENNReal.ofReal (b * s * ‖z‖ ^ (-(a / 2)))
  set g : OneParticle d → OneParticle d → ℝ≥0∞ := fun x z =>
    ENNReal.ofReal (‖z‖ ^ (-((a + q) / 2)) * |ρ (x - z) - ρ x|)
  have hsplit : ∀ x z, z ≠ 0 → ENNReal.ofReal (b * s * ‖z‖ ^ (-s - 1) * |ρ (x - z) - ρ x|) =
      f z * g x z := by
    intro x z hz
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    simp only [f, g]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e : -s - 1 = -(a / 2) + -((a + q) / 2) := by simp only [a, q]; ring
    rw [e, Real.rpow_add hz']
    ring
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_norm.pow_const _))
  have hgm : ∀ x, Measurable (g x) := fun x => ENNReal.measurable_ofReal.comp
    ((measurable_norm.pow_const _).mul
      ((hρm.comp (measurable_const.sub measurable_id)).sub measurable_const).abs)
  -- Cauchy–Schwarz
  have hA : ∫⁻ z in B, f z ^ (2 : ℝ) < ⊤ := by
    have e : ∀ z, f z ^ (2 : ℝ) = ENNReal.ofReal ((b * s) ^ 2) * ENNReal.ofReal (‖z‖ ^ (-a)) := by
      intro z
      simp only [f]
      rw [ofReal_rpow_two (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_pow,
        show -(a / 2) = (-a) / 2 by ring, rpow_half_sq (norm_nonneg _)]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have := RieszPoincare.Providers.AgreeEuclid.lintegral_indicator_ball_rpow_lt_top hd had
    rwa [lintegral_indicator measurableSet_ball] at this
  set A := ∫⁻ z in B, f z ^ (2 : ℝ)
  set N : OneParticle d → ℝ≥0∞ := fun x => ∫⁻ z in B, g x z ^ (2 : ℝ)
  have hcs : ∀ x, Mfun s b ρ x ^ 2 ≤ A * N x := by
    intro x
    have h1 : Mfun s b ρ x = ∫⁻ z in B, (f * g x) z := by
      unfold Mfun
      refine lintegral_congr_ae ?_
      have h0 : ∀ᵐ z ∂(volume.restrict B), z ≠ (0 : OneParticle d) :=
        ae_restrict_of_ae (ae_ne_zero hd)
      filter_upwards [h0] with z hz
      exact hsplit x z hz
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) Real.HolderConjugate.two_two
      hfm.aemeasurable (hgm x).aemeasurable
    rw [h1]
    calc (∫⁻ z in B, (f * g x) z) ^ 2 ≤ (A ^ (1 / (2 : ℝ)) * N x ^ (1 / (2 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ zero_le h2 2
      _ = A * N x := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
  -- the `x`-integral of `N`
  have hN : ∫⁻ x, N x ≤ ENNReal.ofReal C * ∫⁻ z in B, ENNReal.ofReal (‖z‖ ^ (-a)) := by
    have e : ∀ x z, g x z ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ (-(a + q))) *
        ENNReal.ofReal ((ρ (x - z) - ρ x) ^ 2) := by
      intro x z
      simp only [g]
      rw [ofReal_rpow_two (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_pow, sq_abs,
        show -((a + q) / 2) = (-(a + q)) / 2 by ring, rpow_half_sq (norm_nonneg _)]
    simp only [N, e]
    rw [lintegral_lintegral_swap]
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal (‖z‖ ^ (-(a + q))) * ∫⁻ x, ENNReal.ofReal ((ρ (x - z) - ρ x) ^ 2)
          ≤ ENNReal.ofReal (‖z‖ ^ (-(a + q))) * ENNReal.ofReal (C * ‖z‖ ^ q) :=
            mul_le_mul' le_rfl (hTr z)
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (‖z‖ ^ (-a)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
            by_cases hz : z = 0
            · subst hz
              rw [norm_zero, Real.zero_rpow (by linarith), zero_mul, ENNReal.ofReal_zero]
              exact zero_le
            have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
            have e2 : ‖z‖ ^ (-(a + q)) * (C * ‖z‖ ^ q) = C * ‖z‖ ^ (-a) := by
              rw [mul_left_comm, ← Real.rpow_add hz']; ring_nf
            rw [e2]
            by_cases hC : 0 ≤ C
            · rw [ENNReal.ofReal_mul hC]
            · rw [ENNReal.ofReal_of_nonpos (by
                have := Real.rpow_nonneg hz'.le (-a); nlinarith)]
              exact zero_le
    · exact ((ENNReal.measurable_ofReal.comp ((measurable_snd.norm.pow_const _))).mul
        (ENNReal.measurable_ofReal.comp (((hρm.comp (measurable_fst.sub measurable_snd)).sub
          (hρm.comp measurable_fst)).pow_const 2))).aemeasurable
  have hNf : ∫⁻ x, N x < ⊤ := by
    refine lt_of_le_of_lt hN (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    have := RieszPoincare.Providers.AgreeEuclid.lintegral_indicator_ball_rpow_lt_top hd had
    rwa [lintegral_indicator measurableSet_ball] at this
  calc ∫⁻ x, Mfun s b ρ x ^ 2 ≤ ∫⁻ x, A * N x := lintegral_mono hcs
    _ = A * ∫⁻ x, N x := lintegral_const_mul' _ _ hA.ne
    _ < ⊤ := ENNReal.mul_lt_top hA hNf

end RieszPoincare.EuclidPosCore
