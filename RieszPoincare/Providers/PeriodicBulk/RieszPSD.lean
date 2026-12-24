module

/-
Positive-definiteness of the periodic Riesz kernel (`prop:periodic-bulk#kernel-facts`,
App. A L4357–L4358 and L4512–L4515), by heat subordination (proof-route deviation: the source
uses the nonnegative Fourier coefficients `ĝ(k) = a(2π|k|)^{s-d}`; we use only the definition
`g(z) = a/Γ(α) ∫_0^∞ t^{α-1}(H_t(z) - 1) dt`, `α = (d-s)/2`, and the heat semigroup):

`∫∫ f(x) g(x - y) f(y) dx dy = a/Γ(α) ∫_0^∞ t^{α-1} ∫∫ f(x)(H_t(x-y) - 1) f(y) ≥ 0`.
-/
public import RieszPoincare.Providers.PeriodicBulk.HeatQuadratic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Filter

variable {d : ℕ}

local notation "𝕋" => UnitAddTorus (Fin d)

/-- Singletons are null on the circle. -/
lemma addCircle_singleton_null (c : AddCircle (1 : ℝ)) : volume ({c} : Set (AddCircle (1 : ℝ))) = 0 := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  have h : ({c} : Set (AddCircle (1 : ℝ))) ⊆ Metric.closedBall c (ε / 2) :=
    Set.singleton_subset_iff.2 (Metric.mem_closedBall_self (by positivity))
  refine (measure_mono h).trans ?_
  rw [AddCircle.volume_closedBall, zero_add]
  refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
  rw [show 2 * ((ε : ℝ) / 2) = ε by ring, ENNReal.ofReal_coe_nnreal]

/-- The diagonal of `𝕋^d × 𝕋^d` is null (`d ≥ 1`). -/
lemma torus_diag_null (hd : 1 ≤ d) :
    ((volume : Measure 𝕋).prod volume) {p : 𝕋 × 𝕋 | p.1 - p.2 = 0} = 0 := by
  have hsing : ∀ x : 𝕋, volume ({x} : Set 𝕋) = 0 := by
    intro x
    have : ({x} : Set 𝕋) = Set.univ.pi fun j => {x j} := by
      ext y; simp [funext_iff]
    rw [this, volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) (addCircle_singleton_null _)
  have hmeas : MeasurableSet {p : 𝕋 × 𝕋 | p.1 - p.2 = 0} :=
    measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const
  rw [Measure.prod_apply hmeas]
  have hpre : ∀ x : 𝕋, Prod.mk x ⁻¹' {p : 𝕋 × 𝕋 | p.1 - p.2 = 0} = {x} := by
    intro x; ext y; simp [sub_eq_zero, eq_comm]
  simp only [hpre, hsing, lintegral_zero]

end RieszPoincare.Providers.PeriodicBulk

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set Filter

variable {d : ℕ}

local notation "𝕋" => UnitAddTorus (Fin d)

lemma integral_comp_sub_left' (k : 𝕋 → ℝ) (x : 𝕋) : ∫ y, k (x - y) = ∫ z, k z :=
  (Measure.measurePreserving_sub_left (volume : Measure 𝕋) x).integral_comp'
    (f := MeasurableEquiv.subLeft x) k

lemma integral_comp_sub_right' (k : 𝕋 → ℝ) (y : 𝕋) : ∫ x, k (x - y) = ∫ z, k z :=
  (measurePreserving_sub_right (volume : Measure 𝕋) y).integral_comp'
    (f := MeasurableEquiv.subRight y) k

/-- Schur/Young bound: `∫∫ |f(x) k(x-y) f(y)| ≤ ‖f‖₂² ‖k‖₁` for bounded measurable `k`. -/
lemma quad_abs_bound (k : 𝕋 → ℝ) (hk : Measurable k) (K : ℝ) (hkb : ∀ z, |k z| ≤ K)
    (f : 𝕋 → ℝ) (hfm : Measurable f) (hf2 : Integrable (fun x => f x ^ 2)) :
    Integrable (fun p : 𝕋 × 𝕋 => f p.1 * k (p.1 - p.2) * f p.2) ((volume : Measure 𝕋).prod volume) ∧
      ∫ p : 𝕋 × 𝕋, ‖f p.1 * k (p.1 - p.2) * f p.2‖ ∂((volume : Measure 𝕋).prod volume) ≤
        (∫ x, f x ^ 2) * ∫ z, |k z| := by
  haveI := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have hK : 0 ≤ K := (abs_nonneg _).trans (hkb 0)
  have hkm : Measurable fun p : 𝕋 × 𝕋 => |k (p.1 - p.2)| :=
    continuous_abs.measurable.comp (hk.comp (measurable_fst.sub measurable_snd))
  have g1 : Integrable (fun p : 𝕋 × 𝕋 => f p.1 ^ 2 * |k (p.1 - p.2)|)
      ((volume : Measure 𝕋).prod volume) := by
    refine ((hf2.mul_prod (integrable_const (1 : ℝ))).const_mul K).mono
      (((hfm.comp measurable_fst).pow_const 2).mul hkm).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    simp only [Real.norm_eq_abs, mul_one]
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)),
      abs_of_nonneg (mul_nonneg hK (sq_nonneg _))]
    nlinarith [hkb (p.1 - p.2), sq_nonneg (f p.1)]
  have g2 : Integrable (fun p : 𝕋 × 𝕋 => f p.2 ^ 2 * |k (p.1 - p.2)|)
      ((volume : Measure 𝕋).prod volume) := by
    refine (((integrable_const (1 : ℝ)).mul_prod hf2).const_mul K).mono
      (((hfm.comp measurable_snd).pow_const 2).mul hkm).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    simp only [Real.norm_eq_abs, one_mul]
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)),
      abs_of_nonneg (mul_nonneg hK (sq_nonneg _))]
    nlinarith [hkb (p.1 - p.2), sq_nonneg (f p.2)]
  have hmeas : Measurable fun p : 𝕋 × 𝕋 => f p.1 * k (p.1 - p.2) * f p.2 :=
    ((hfm.comp measurable_fst).mul (hk.comp (measurable_fst.sub measurable_snd))).mul
      (hfm.comp measurable_snd)
  have hpt : ∀ p : 𝕋 × 𝕋, ‖f p.1 * k (p.1 - p.2) * f p.2‖ ≤
      (1 / 2) * (f p.1 ^ 2 * |k (p.1 - p.2)|) + (1 / 2) * (f p.2 ^ 2 * |k (p.1 - p.2)|) := by
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have := abs_nonneg (k (p.1 - p.2))
    nlinarith [mul_nonneg this (sq_nonneg (|f p.1| - |f p.2|)), sq_abs (f p.1), sq_abs (f p.2)]
  have hdom := (g1.const_mul (1 / 2)).add (g2.const_mul (1 / 2))
  refine ⟨hdom.mono hmeas.aestronglyMeasurable (Eventually.of_forall fun p => ?_), ?_⟩
  · refine (hpt p).trans ?_
    rw [Real.norm_eq_abs]
    exact le_abs_self _
  · have e1 : ∫ p : 𝕋 × 𝕋, f p.1 ^ 2 * |k (p.1 - p.2)| ∂((volume : Measure 𝕋).prod volume) =
        (∫ x, f x ^ 2) * ∫ z, |k z| := by
      rw [integral_prod _ g1, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [integral_const_mul, integral_comp_sub_left' (fun z => |k z|) x]
    have e2 : ∫ p : 𝕋 × 𝕋, f p.2 ^ 2 * |k (p.1 - p.2)| ∂((volume : Measure 𝕋).prod volume) =
        (∫ x, f x ^ 2) * ∫ z, |k z| := by
      rw [integral_prod_symm _ g2, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [integral_const_mul, integral_comp_sub_right' (fun z => |k z|) y]
    calc ∫ p : 𝕋 × 𝕋, ‖f p.1 * k (p.1 - p.2) * f p.2‖ ∂((volume : Measure 𝕋).prod volume)
        ≤ ∫ p : 𝕋 × 𝕋, ((1 / 2) * (f p.1 ^ 2 * |k (p.1 - p.2)|) +
            (1 / 2) * (f p.2 ^ 2 * |k (p.1 - p.2)|)) ∂((volume : Measure 𝕋).prod volume) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hdom
            (Eventually.of_forall hpt)
      _ = (∫ x, f x ^ 2) * ∫ z, |k z| := by
          rw [integral_add (g1.const_mul _) (g2.const_mul _), integral_const_mul,
            integral_const_mul, e1, e2]
          ring


lemma heat_L1_dist_le_two (t : ℝ) (ht : 0 < t) : ∫ z : 𝕋, |HeatKernel d t z - 1| ≤ 2 := by
  haveI := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  obtain ⟨hc, h0, -, h1, -⟩ := HeatKernelFacts d t ht
  obtain ⟨B, -, hB⟩ := heat_bounded (d := d) t ht
  have hHi : Integrable (HeatKernel d t) (volume : Measure 𝕋) :=
    Integrable.of_bound hc.measurable.aestronglyMeasurable B
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hB z)
  calc ∫ z : 𝕋, |HeatKernel d t z - 1| ≤ ∫ z : 𝕋, (HeatKernel d t z + 1) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (hHi.add (integrable_const 1)) (Eventually.of_forall fun z => by
            rw [abs_le]; constructor <;> linarith [h0 z])
    _ = 2 := by rw [integral_add hHi (integrable_const 1), h1]; simp; norm_num

lemma heat_L1_dist_le_exp (t : ℝ) (ht : 1 ≤ t) :
    ∫ z : 𝕋, |HeatKernel d t z - 1| ≤ heatTheta d * Real.exp 1 * Real.exp (-t) := by
  haveI := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hb : ∀ z : 𝕋, |HeatKernel d t z - 1| ≤ heatTheta d * Real.exp 1 * Real.exp (-t) := by
    intro z
    refine (heat_sub_one_le d t ht z).trans ?_
    have h1 : Real.exp (-(4 * Real.pi ^ 2) * (t - 1)) ≤ Real.exp 1 * Real.exp (-t) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith
    have := heatTheta_nonneg d
    nlinarith
  calc ∫ z : 𝕋, |HeatKernel d t z - 1| ≤ ∫ _z : 𝕋, heatTheta d * Real.exp 1 * Real.exp (-t) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Eventually.of_forall hb)
    _ = _ := by simp

/-- **Positive-definiteness of the periodic Riesz kernel** `g = RieszKernel d s a 0`:
`∫∫ f(x) g(x - y) f(y) ≥ 0` for every `f ∈ L²(𝕋^d)`. -/
theorem rieszKernel_quadratic_nonneg (hd : 2 ≤ d) (s a : ℝ) (hsd : s < (d : ℝ)) (ha : 0 ≤ a)
    (f : 𝕋 → ℝ) (hfm : Measurable f) (hf2 : Integrable (fun x => f x ^ 2)) :
    0 ≤ ∫ p : 𝕋 × 𝕋, f p.1 * RieszKernel d s a 0 (p.1 - p.2) * f p.2
      ∂((volume : Measure 𝕋).prod volume) := by
  haveI := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set α : ℝ := ((d : ℝ) - s) / 2 with hαdef
  have hα : 0 < α := by rw [hαdef]; linarith
  have hf1 : Integrable f (volume : Measure 𝕋) :=
    ((memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).2 hf2).integrable one_le_two
  set μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  set Φ : ℝ × (𝕋 × 𝕋) → ℝ := fun q =>
    q.1 ^ (α - 1) * (f q.2.1 * (heatPos d (q.1, q.2.1 - q.2.2) - 1) * f q.2.2)
  have hΦm : Measurable Φ :=
    (measurable_fst.pow_const _).mul (((hfm.comp (measurable_fst.comp measurable_snd)).mul
      (((measurable_heatPos d).comp (measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))).sub
        measurable_const)).mul (hfm.comp (measurable_snd.comp measurable_snd)))
  have hheat : ∀ t, 0 < t → ∀ z : 𝕋, heatPos d (t, z) = HeatKernel d t z := by
    intro t ht z; simp [heatPos, ht]
  -- per-time bound
  set Dfun : ℝ → ℝ := fun t => (∫ x, f x ^ 2) * ((Ioc (0 : ℝ) 1).indicator
    (fun t => 2 * t ^ (α - 1)) t + heatTheta d * Real.exp 1 * (Real.exp (-t) * t ^ (α - 1)))
  have hsec : ∀ t, 0 < t → Integrable (fun p => Φ (t, p)) ((volume : Measure 𝕋).prod volume) ∧
      ∫ p, ‖Φ (t, p)‖ ∂((volume : Measure 𝕋).prod volume) ≤ Dfun t := by
    intro t ht
    obtain ⟨B, hB0, hB⟩ := heat_bounded (d := d) t ht
    have hkm : Measurable fun z : 𝕋 => HeatKernel d t z - 1 :=
      (HeatKernelFacts d t ht).1.measurable.sub measurable_const
    obtain ⟨hI, hN⟩ := quad_abs_bound (fun z => HeatKernel d t z - 1) hkm (B + 1)
      (fun z => by have := hB z; rw [abs_le] at this ⊢; constructor <;> linarith [abs_le.1 (hB z)])
      f hfm hf2
    have hcongr : (fun p : 𝕋 × 𝕋 => Φ (t, p)) =
        fun p => t ^ (α - 1) * (f p.1 * (HeatKernel d t (p.1 - p.2) - 1) * f p.2) := by
      funext p; simp only [Φ, hheat t ht]
    have htp : 0 < t ^ (α - 1) := Real.rpow_pos_of_pos ht _
    refine ⟨by rw [hcongr]; exact hI.const_mul _, ?_⟩
    have heq : ∫ p, ‖Φ (t, p)‖ ∂((volume : Measure 𝕋).prod volume) = t ^ (α - 1) *
        ∫ p : 𝕋 × 𝕋, ‖f p.1‖ * ‖HeatKernel d t (p.1 - p.2) - 1‖ * ‖f p.2‖
          ∂((volume : Measure 𝕋).prod volume) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [Φ, hheat t ht, norm_mul, Real.norm_of_nonneg htp.le]
    rw [heq]
    have hS2 := heat_L1_dist_le_two (d := d) t ht
    have hf2nn : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hN' : ∫ p : 𝕋 × 𝕋, ‖f p.1‖ * ‖HeatKernel d t (p.1 - p.2) - 1‖ * ‖f p.2‖
        ∂((volume : Measure 𝕋).prod volume) ≤ (∫ x, f x ^ 2) * ∫ z, |HeatKernel d t z - 1| := by
      simpa [norm_mul] using hN
    have hθ := heatTheta_nonneg d
    have hpos2 : 0 ≤ heatTheta d * Real.exp 1 * (Real.exp (-t) * t ^ (α - 1)) := by positivity
    by_cases ht1 : t ≤ 1
    · have hind : (Ioc (0 : ℝ) 1).indicator (fun t => 2 * t ^ (α - 1)) t = 2 * t ^ (α - 1) :=
        indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, ht1⟩) _
      simp only [Dfun, hind]
      calc t ^ (α - 1) * ∫ p : 𝕋 × 𝕋, ‖f p.1‖ * ‖HeatKernel d t (p.1 - p.2) - 1‖ * ‖f p.2‖
            ∂((volume : Measure 𝕋).prod volume)
          ≤ t ^ (α - 1) * ((∫ x, f x ^ 2) * 2) := by
            gcongr; exact hN'.trans (mul_le_mul_of_nonneg_left hS2 hf2nn)
        _ ≤ _ := by nlinarith
    · have hind : (Ioc (0 : ℝ) 1).indicator (fun t => 2 * t ^ (α - 1)) t = 0 :=
        indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h => ht1 h.2) _
      have hSe := heat_L1_dist_le_exp (d := d) t (le_of_lt (not_le.1 ht1))
      simp only [Dfun, hind, zero_add]
      calc t ^ (α - 1) * ∫ p : 𝕋 × 𝕋, ‖f p.1‖ * ‖HeatKernel d t (p.1 - p.2) - 1‖ * ‖f p.2‖
            ∂((volume : Measure 𝕋).prod volume)
          ≤ t ^ (α - 1) * ((∫ x, f x ^ 2) * (heatTheta d * Real.exp 1 * Real.exp (-t))) := by
            gcongr; exact hN'.trans (mul_le_mul_of_nonneg_left hSe hf2nn)
        _ = _ := by ring
  -- integrability of the dominating function
  have hDint : Integrable Dfun μt := by
    have h1 : Integrable ((Ioc (0 : ℝ) 1).indicator (fun t => 2 * t ^ (α - 1))) volume :=
      (integrable_indicator_iff measurableSet_Ioc).2
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
          (by linarith : (-1 : ℝ) < α - 1)).1.const_mul 2)
    have h2 : Integrable (fun t : ℝ => Real.exp (-t) * t ^ (α - 1)) μt :=
      Real.GammaIntegral_convergent hα
    exact ((h1.restrict).add (h2.const_mul _)).const_mul _
  have hint : Integrable Φ (μt.prod ((volume : Measure 𝕋).prod volume)) := by
    rw [integrable_prod_iff hΦm.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hsec t ht).1
    · refine hDint.mono' hΦm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hsec t ht).2
  have hswap := integral_integral_swap (μ := μt) (ν := (volume : Measure 𝕋).prod volume)
    (f := fun t p => Φ (t, p)) hint
  -- nonnegativity of the time-integrated form
  have hnn : 0 ≤ ∫ t, ∫ p, Φ (t, p) ∂((volume : Measure 𝕋).prod volume) ∂μt := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have : ∫ p, Φ (t, p) ∂((volume : Measure 𝕋).prod volume) = t ^ (α - 1) *
        ∫ p : 𝕋 × 𝕋, f p.1 * (HeatKernel d t (p.1 - p.2) - 1) * f p.2
          ∂((volume : Measure 𝕋).prod volume) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [Φ, hheat t ht]
    rw [Pi.zero_apply, this]
    exact mul_nonneg (Real.rpow_pos_of_pos ht _).le (heat_quadratic_nonneg t ht f hfm hf1)
  -- identification with the Riesz kernel off the diagonal
  have hdiag : ∀ᵐ p ∂((volume : Measure 𝕋).prod volume), p.1 - p.2 ≠ 0 := by
    have := torus_diag_null (d := d) (by omega)
    rw [measure_eq_zero_iff_ae_notMem] at this
    exact this
  have hid : ∫ p : 𝕋 × 𝕋, f p.1 * RieszKernel d s a 0 (p.1 - p.2) * f p.2
      ∂((volume : Measure 𝕋).prod volume) =
      a / Real.Gamma α * ∫ p, ∫ t, Φ (t, p) ∂μt ∂((volume : Measure 𝕋).prod volume) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hdiag] with p hp
    have hR : RieszKernel d s a 0 (p.1 - p.2) = a / Real.Gamma α *
        ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * (HeatKernel d t (p.1 - p.2) - 1) := by
      unfold RieszKernel
      rw [if_neg (by simp [hp])]
      simp only [Real.rpow_eq_pow, add_zero, hαdef]
    have hT : ∫ t, Φ (t, p) ∂μt = (∫ t in Ioi (0 : ℝ), t ^ (α - 1) *
        (HeatKernel d t (p.1 - p.2) - 1)) * (f p.1 * f p.2) := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [Φ, hheat t ht]
      ring
    rw [hR, hT]
    ring
  rw [hid, ← hswap]
  exact mul_nonneg (div_nonneg ha (Real.Gamma_pos_of_pos hα).le) hnn


/-- Young-type integrability for an `L¹` kernel: `f(x) k(x-y) f(y)` is integrable and
`∫∫ |f(x) k(x-y) f(y)| ≤ ‖f‖₂² ‖k‖₁`. -/
lemma quad_L1_bound (k : 𝕋 → ℝ) (hk : Measurable k) (hki : Integrable k)
    (f : 𝕋 → ℝ) (hfm : Measurable f) (hf2 : Integrable (fun x => f x ^ 2)) :
    Integrable (fun p : 𝕋 × 𝕋 => f p.1 * k (p.1 - p.2) * f p.2) ((volume : Measure 𝕋).prod volume) := by
  haveI := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have hkm : Measurable fun p : 𝕋 × 𝕋 => |k (p.1 - p.2)| :=
    continuous_abs.measurable.comp (hk.comp (measurable_fst.sub measurable_snd))
  have hka : Integrable (fun z => |k z|) (volume : Measure 𝕋) := hki.abs
  have g1 : Integrable (fun p : 𝕋 × 𝕋 => f p.1 ^ 2 * |k (p.1 - p.2)|)
      ((volume : Measure 𝕋).prod volume) := by
    refine (integrable_prod_iff (f := fun p : 𝕋 × 𝕋 => f p.1 ^ 2 * |k (p.1 - p.2)|)
      (by exact (((hfm.comp measurable_fst).pow_const 2).mul hkm).aestronglyMeasurable)).2
      ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · have := (Measure.measurePreserving_sub_left (volume : Measure 𝕋) x).integrable_comp_of_integrable
        hka
      exact (this.const_mul (f x ^ 2)).congr (Eventually.of_forall fun y => rfl)
    · refine (hf2.mul_const (∫ z, |k z|)).congr (Eventually.of_forall fun x => ?_)
      simp only
      rw [show (fun y => ‖f x ^ 2 * |k (x - y)|‖) = fun y => f x ^ 2 * |k (x - y)| from
        funext fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)],
        integral_const_mul, integral_comp_sub_left' (fun z => |k z|) x]
  have h2 : Integrable (fun q : 𝕋 × 𝕋 => f q.1 ^ 2 * |k (q.2 - q.1)|)
      ((volume : Measure 𝕋).prod volume) := by
    have hkm' : Measurable fun q : 𝕋 × 𝕋 => |k (q.2 - q.1)| :=
      continuous_abs.measurable.comp (hk.comp (measurable_snd.sub measurable_fst))
    refine (integrable_prod_iff (f := fun q : 𝕋 × 𝕋 => f q.1 ^ 2 * |k (q.2 - q.1)|)
      (by exact (((hfm.comp measurable_fst).pow_const 2).mul hkm').aestronglyMeasurable)).2
      ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · have := (measurePreserving_sub_right (volume : Measure 𝕋) x).integrable_comp_of_integrable
        hka
      exact (this.const_mul (f x ^ 2)).congr (Eventually.of_forall fun y => rfl)
    · refine (hf2.mul_const (∫ z, |k z|)).congr (Eventually.of_forall fun x => ?_)
      simp only
      rw [show (fun y => ‖f x ^ 2 * |k (y - x)|‖) = fun y => f x ^ 2 * |k (y - x)| from
        funext fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)],
        integral_const_mul, integral_comp_sub_right' (fun z => |k z|) x]
  have g2 : Integrable (fun p : 𝕋 × 𝕋 => f p.2 ^ 2 * |k (p.1 - p.2)|)
      ((volume : Measure 𝕋).prod volume) := h2.swap
  have hmeas : Measurable fun p : 𝕋 × 𝕋 => f p.1 * k (p.1 - p.2) * f p.2 :=
    ((hfm.comp measurable_fst).mul (hk.comp (measurable_fst.sub measurable_snd))).mul
      (hfm.comp measurable_snd)
  refine ((g1.const_mul (1 / 2)).add (g2.const_mul (1 / 2))).mono hmeas.aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  have := abs_nonneg (k (p.1 - p.2))
  have hnn : 0 ≤ 1 / 2 * (f p.1 ^ 2 * |k (p.1 - p.2)|) + 1 / 2 * (f p.2 ^ 2 * |k (p.1 - p.2)|) := by
    positivity
  refine le_trans ?_ (le_abs_self _)
  simp only [Pi.add_apply]
  rw [← sq_abs (f p.1), ← sq_abs (f p.2)]
  nlinarith [mul_nonneg this (sq_nonneg (|f p.1| - |f p.2|))]

end RieszPoincare.Providers.PeriodicBulk
