module

public import RieszPoincare.Providers.PlanarCount.ModIBPStmt

@[expose] public section

/-!
# Proof of `LineIBPStmt` (App. B.4, `th:planar#modulus-ibp`, `lm:count#ibp-justification`)

The absolutely continuous (no-jump) case of the shared line integration by parts:
* `integral_deriv_mul_ac_periodic`: for `Φ ∈ C¹` with `Φ 1 = Φ 0` and `W` absolutely continuous
  on `[0,1]` with density `DW` and `W 1 = W 0`: `∫₀¹ Φ' W = -∫₀¹ Φ DW`
  (Mathlib's integration by parts for absolutely continuous functions);
* `lineIBP : ModIBP.LineIBPStmt`, via the Fubini split `integral_eq_integral_line` along `(i,k)`,
  collision-free lines (`ae_lineCollisionFree`), the derivative of the Gibbs factor along a line,
  and the cancellation of `q(x_i)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Finset
open scoped ENNReal ContDiff Topology

namespace RieszPoincare.Providers.PlanarCount

variable {d N : ℕ}

/-- **1D integration by parts, absolutely continuous case.** -/
theorem integral_deriv_mul_ac_periodic {Φ Wl DWl : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦp : Φ 1 = Φ 0) (hDW : IntervalIntegrable DWl volume 0 1)
    (hAC : ∀ t ∈ Icc (0 : ℝ) 1, Wl t - Wl 0 = ∫ u in (0 : ℝ)..t, DWl u) (hper : Wl 1 = Wl 0) :
    ∫ t in (0 : ℝ)..1, deriv Φ t * Wl t = -∫ t in (0 : ℝ)..1, Φ t * DWl t := by
  set F : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, DWl u with hFdef
  have hF : AbsolutelyContinuousOnInterval F 0 1 :=
    hDW.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hΦac : AbsolutelyContinuousOnInterval Φ 0 1 :=
    (hΦ.contDiffOn).absolutelyContinuousOnInterval
  have ibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hF hΦac
  have hF0 : F 0 = 0 := by simp [hFdef]
  have hF1 : F 1 = 0 := by
    have := hAC 1 ⟨zero_le_one, le_rfl⟩
    rw [hper, sub_self] at this
    simp only [hFdef]; linarith
  have hderF : ∫ x in (0 : ℝ)..1, deriv F x * Φ x = ∫ x in (0 : ℝ)..1, Φ x * DWl x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hDW.ae_hasDerivAt_integral] with x hx hxI
    have hx' : x ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc hxI
    rw [(hx hx' 0 (by simp)).deriv, mul_comm]
  rw [hF0, hF1, hderF] at ibp
  simp only [zero_mul, sub_zero, zero_sub] at ibp
  have hcΦ' : Continuous (deriv Φ) := hΦ.continuous_deriv le_rfl
  have hcongr : ∫ t in (0 : ℝ)..1, deriv Φ t * Wl t =
      ∫ t in (0 : ℝ)..1, (Wl 0 * deriv Φ t + F t * deriv Φ t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have := hAC t ht
    simp only [hFdef]; rw [← this]; ring
  have i1 : IntervalIntegrable (fun t => Wl 0 * deriv Φ t) volume 0 1 :=
    (continuous_const.mul hcΦ').intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => F t * deriv Φ t) volume 0 1 :=
    (hF.continuousOn.mul hcΦ'.continuousOn).intervalIntegrable
  rw [hcongr, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub' Φ rfl
      (fun x _ => (hΦ.differentiable one_ne_zero x)) hcΦ'.continuousOn, hΦp, sub_self, mul_zero,
    zero_add]
  exact ibp

/-- **`th:planar#modulus-ibp`**: the exact interface `LineIBPStmt` of the B.4 author. -/
theorem lineIBP : ModIBP.LineIBPStmt := by
  intro d hd s a hs hs1 ha N β hβ q hqm qlo qhi hqlo hq hq1 k i W DW hWm hDWm M K hWb
    hDWline hAC f hf
  have hlc : ∀ (X : Configuration d N) (t : ℝ),
      ModIBP.lineCfg X i k t = lineCfg X i k (t : UnitAddCircle) := fun _ _ => rfl
  simp only [hlc] at hDWline hAC ⊢
  have hsd : s < (d : ℝ) := by
    have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    linarith
  set g := RieszKernel d s a 0 with hgdef
  have hq0 : ∀ x, 0 < q x := fun x => hqlo.trans_le (hq x).1
  have hqhi : ∀ x, q x ≤ qhi := fun x => (hq x).2
  obtain ⟨c₀, hc₀, hR⟩ := RieszL1Foundation d hd s a hs.le hsd ha
  obtain ⟨hgm, -, -, -, hgl, -⟩ := hR 0 le_rfl
  obtain ⟨-, hZpos, -⟩ :=
    RieszPoincare.Providers.Misc.gibbsWeight_normalizer_of_pos (N := N) g q hgm c₀ hc₀ hgl
      (fun x => (hq0 x).le) (by rw [hq1]; norm_num) β hβ
  -- the reduced weight `w / q(x_i)`
  set Pr : Configuration d N → ℝ := fun X => ∏ j ∈ univ.erase i, q (X j) with hPr
  set wt : Configuration d N → ℝ := fun X => Real.exp (-β * PairEnergy g X) * Pr X with hwt
  have hwq : ∀ X, GibbsWeight g q β X = wt X * q (X i) := by
    intro X
    simp only [GibbsWeight, ProductDensity, hwt, hPr]
    rw [← Finset.mul_prod_erase univ (fun j => q (X j)) (Finset.mem_univ i)]; ring
  have hwtm : Measurable wt :=
    (measurable_const.mul (RieszPoincare.Providers.TorusKernel.pairEnergy_measurable g hgm)).exp.mul
      (Finset.measurable_prod _ fun j _ => hqm.comp (measurable_pi_apply j))
  have hwtb : Bdd wt := by
    obtain ⟨Wb, hWb'⟩ := gibbsWeight_bdd (N := N) g q hc₀ hgl (fun x => (hq0 x).le) hqhi hβ
    refine ⟨Wb / qlo, fun X => ?_⟩
    have h1 := hWb' X
    rw [hwq, abs_mul, abs_of_pos (hq0 _)] at h1
    rw [le_div_iff₀ hqlo]
    exact (mul_le_mul_of_nonneg_left (hq (X i)).1 (abs_nonneg _)).trans h1
  set pD : Configuration d N → ℝ := fun X => pairDrift g k X i with hpD
  -- `∂_{t_i} H_N = pairDrift` off collisions
  have hpE : ∀ᵐ X ∂(volume : Measure (Configuration d N)),
      ModIBP.partialEnergy g X i k = pD X := by
    filter_upwards [ae_lineCollisionFree (N := N) hd i k] with X hX
    have h := hasDerivAt_pairEnergy_line g (riesz_differentiableAt d s a hsd) X i k hX 1
      (ModIBP.coordT k X i)
    have hX0 : lineCfg X i k (((1 : ℝ) * ModIBP.coordT k X i : ℝ) : UnitAddCircle) = X := by
      rw [one_mul]; unfold lineCfg ModIBP.coordT
      rw [AddCircle.coe_equivIco, Function.update_eq_self, Function.update_eq_self]
    rw [hX0, one_mul] at h
    unfold ModIBP.partialEnergy
    have hfun : (fun t => PairEnergy g (ModIBP.lineCfg X i k t)) =
        fun u : ℝ => PairEnergy g (lineCfg X i k (((1 : ℝ) * u : ℝ) : UnitAddCircle)) := by
      funext u; rw [one_mul]; rfl
    rw [hfun, h.deriv]
  -- `DW` is integrable (per-line `L¹` bound and the Fubini split)
  have hDWint : Integrable DW := by
    refine ⟨hDWm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_eq_lintegral_circle_line hDWm.enorm i k]
    have hin : ∀ X : Configuration d N,
        ∫⁻ θ : UnitAddCircle, ‖DW (lineCfg X i k θ)‖ₑ ≤ ENNReal.ofReal K := by
      intro X
      rw [← UnitAddCircle.lintegral_preimage 0, zero_add]
      obtain ⟨hii, hK⟩ := hDWline X
      have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hii
      rw [← ofReal_integral_norm_eq_lintegral_enorm hint]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hK)
      rw [intervalIntegral.integral_of_le zero_le_one]
      simp only [Real.norm_eq_abs]
    calc ∫⁻ X, ∫⁻ θ : UnitAddCircle, ‖DW (lineCfg X i k θ)‖ₑ ≤ ∫⁻ _X, ENNReal.ofReal K :=
          lintegral_mono hin
      _ < (⊤ : ℝ≥0∞) := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  -- integrability of the three pieces
  obtain ⟨hfb, -, hgb⟩ := smoothCore_bdd hf
  have hfm := measurable_of_smoothCore hf
  have hf2b : Bdd fun X => f X ^ 2 := by
    obtain ⟨C', hC'⟩ := hfb.mul hfb
    exact ⟨C', fun X => by simpa only [sq] using hC' X⟩
  have hWbd : Bdd W := ⟨M, hWb⟩
  have hpDm : Measurable pD := measurable_pairDrift g k i
  have hs1d : s + 1 < (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpDi : Integrable pD := integrable_pairDrift (N := N) hd hs hs1d ha k i
  have hI1 : Integrable fun X => (wt X * f X ^ 2) * DW X := by
    obtain ⟨C1, hC1⟩ := hwtb.mul hf2b
    exact hDWint.bdd_mul (hwtm.mul (hfm.pow_const 2)).aestronglyMeasurable (c := C1)
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hC1 X)
  have hI2 : Integrable fun X => (wt X * f X ^ 2 * W X * β) * pD X := by
    obtain ⟨C1, hC1⟩ := ((hwtb.mul hf2b).mul hWbd).mul (Bdd.const β)
    exact hpDi.bdd_mul ((((hwtm.mul (hfm.pow_const 2)).mul hWm).mul
      measurable_const).aestronglyMeasurable) (c := C1)
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hC1 X)
  have hI3 : Integrable fun X => wt X * f X * W X * CoordinateGradient f X (i, k) :=
    Bdd.integrable (((hwtb.mul hfb).mul hWbd).mul (hgb (i, k)))
      (((hwtm.mul hfm).mul hWm).mul (measurable_coordGrad f (i, k)))
  -- the line identity `∫ (A₁ - A₂ + 2 A₃) = 0`
  set G : Configuration d N → ℝ := fun X => (wt X * f X ^ 2) * DW X -
      (wt X * f X ^ 2 * W X * β) * pD X +
      2 * (wt X * f X * W X * CoordinateGradient f X (i, k)) with hGdef
  have hGm : Measurable G :=
    (((hwtm.mul (hfm.pow_const 2)).mul hDWm).sub ((((hwtm.mul (hfm.pow_const 2)).mul hWm).mul
      measurable_const).mul hpDm)).add (measurable_const.mul (((hwtm.mul hfm).mul hWm).mul
        (measurable_coordGrad f (i, k))))
  have hGi : Integrable G := (hI1.sub hI2).add (hI3.const_mul 2)
  have hG0 : ∫ X, G X = 0 := by
    rw [integral_eq_integral_line hGm hGi i k 1 (Or.inl rfl)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_lineCollisionFree (N := N) hd i k] with X hX
    simp only [Pi.zero_apply]
    set Z : ℝ → Configuration d N := fun u => lineCfg X i k (((1 : ℝ) * u : ℝ) : UnitAddCircle)
      with hZ
    set E : ℝ → ℝ := fun u => Real.exp (-β * PairEnergy g (Z u)) with hE
    set Φ : ℝ → ℝ := fun u => f (Z u) ^ 2 * (E u * Pr X) with hΦ
    have hPrZ : ∀ u, Pr (Z u) = Pr X := fun u =>
      Finset.prod_congr rfl fun j hj => by
        show q (lineCfg X i k _ j) = q (X j)
        rw [lineCfg_apply_ne X k _ (Finset.ne_of_mem_erase hj)]
    have hFd : ∀ u, HasDerivAt (fun u => f (Z u)) (1 * CoordinateGradient f (Z u) (i, k)) u :=
      fun u => hasDerivAt_line_smoothCore hf X i k 1 u
    have hEd : ∀ u, HasDerivAt E (E u * (-β * (1 * pairDrift g k (Z u) i))) u := fun u =>
      ((hasDerivAt_pairEnergy_line g (riesz_differentiableAt d s a hsd) X i k hX 1 u).const_mul
        (-β)).exp
    have hΦd : ∀ u, HasDerivAt Φ (2 * f (Z u) * (1 * CoordinateGradient f (Z u) (i, k)) *
        (E u * Pr X) + f (Z u) ^ 2 * ((E u * (-β * (1 * pairDrift g k (Z u) i))) * Pr X)) u :=
      fun u => by
        have := ((hFd u).pow 2).mul ((hEd u).mul_const (Pr X))
        refine this.congr_deriv ?_
        simp only [Nat.cast_ofNat, Pi.mul_apply, Pi.pow_apply]; ring
    have hΦc : ContDiff ℝ 1 Φ := by
      have hFc : ContDiff ℝ 1 fun u => f (Z u) :=
        (contDiff_line_smoothCore hf X i k 1).of_le (by simp)
      have hEc : ContDiff ℝ 1 E := Real.contDiff_exp.comp (contDiff_const.mul
        ((contDiff_pairEnergy_line d s a hsd X i k hX 1).of_le (by simp)))
      exact (hFc.pow 2).mul (hEc.mul contDiff_const)
    have hZ1 : Z 1 = Z 0 := by
      have := lineCfg_periodic (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) X i k 0
      simpa [hZ] using this
    have hZu : ∀ u, Z u = lineCfg X i k (u : UnitAddCircle) := fun u => by simp [hZ]
    have hΦp : Φ 1 = Φ 0 := by simp only [hΦ, hE, hZ1]
    have hθc : Continuous (fun u : ℝ => (((1 : ℝ) * u : ℝ) : UnitAddCircle)) :=
      (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul continuous_id)
    have hWl : Measurable fun u : ℝ => W (Z u) :=
      hWm.comp ((measurable_lineCfg_uncurry i k).comp
        (hθc.measurable.prodMk measurable_const))
    have hWli : IntervalIntegrable (fun u => W (Z u)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact Measure.integrableOn_of_bounded (M := M) (by simp) hWl.aestronglyMeasurable
        (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hWb _)
    have hDWi : IntervalIntegrable (fun u => DW (Z u)) volume 0 1 := by
      simpa only [hZu] using (hDWline X).1
    have hACl : ∀ t ∈ Icc (0 : ℝ) 1, W (Z t) - W (Z 0) = ∫ u in (0 : ℝ)..t, DW (Z u) := by
      intro t ht; simpa only [hZu] using hAC X t ht
    have hIBP := integral_deriv_mul_ac_periodic hΦc hΦp hDWi hACl (by rw [hZ1])
    have hcΦ' : Continuous (deriv Φ) := hΦc.continuous_deriv le_rfl
    have j1 : IntervalIntegrable (fun u => deriv Φ u * W (Z u)) volume 0 1 :=
      hWli.continuousOn_mul hcΦ'.continuousOn
    have j2 : IntervalIntegrable (fun u => Φ u * DW (Z u)) volume 0 1 :=
      hDWi.continuousOn_mul hΦc.continuous.continuousOn
    have hpt : ∀ u, G (Z u) = deriv Φ u * W (Z u) + Φ u * DW (Z u) := by
      intro u
      rw [(hΦd u).deriv]
      simp only [hGdef, hwt, hPrZ u, hΦ, hE, hpD]
      ring
    have e : ∫ u in (0 : ℝ)..1, G (Z u) =
        ∫ u in (0 : ℝ)..1, (deriv Φ u * W (Z u) + Φ u * DW (Z u)) :=
      intervalIntegral.integral_congr fun u _ => hpt u
    change ∫ u in (0 : ℝ)..1, G (Z u) = 0
    rw [e, intervalIntegral.integral_add j1 j2, hIBP]
    ring
  -- back to the canonical law
  have hwm := measurable_gibbsWeight (N := N) g q hgm hqm β
  have hw0 : ∀ X, 0 ≤ GibbsWeight (N := N) g q β X := fun X =>
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => (hq0 _).le)
  set Z := ∫ X, GibbsWeight (N := N) g q β X with hZdef
  have hPw : ∀ h : Configuration d N → ℝ,
      ∫ X, h X ∂(CanonicalLaw (N := N) g q β) = Z⁻¹ * ∫ X, GibbsWeight (N := N) g q β X * h X := by
    intro h
    unfold CanonicalLaw NormalizedTilt
    rw [RieszPoincare.Providers.TorusIBP.integral_withDensity_ofReal
      (hwm.div_const _) (fun X => div_nonneg (hw0 X) hZpos.le) h, ← integral_const_mul]
    congr 1; funext X; ring
  have hcancel : ∀ X (c : ℝ), GibbsWeight (N := N) g q β X * (c / q (X i)) = wt X * c := by
    intro X c; rw [hwq]; field_simp [(hq0 (X i)).ne']
  have hae : (fun X => GibbsWeight (N := N) g q β X * (f X ^ 2 *
      ((DW X - W X * β * ModIBP.partialEnergy g X i k) / q (X i)))) =ᵐ[volume]
      fun X => (wt X * f X ^ 2) * DW X - (wt X * f X ^ 2 * W X * β) * pD X := by
    filter_upwards [hpE] with X hX
    rw [hX, mul_div_assoc', hcancel]; ring
  refine ⟨?_, ?_⟩
  · unfold CanonicalLaw NormalizedTilt
    rw [RieszPoincare.Providers.TorusIBP.integrable_withDensity_ofReal (hwm.div_const _)
      (fun X => div_nonneg (hw0 X) hZpos.le)]
    have h1 : Integrable fun X => Z⁻¹ * ((wt X * f X ^ 2) * DW X -
        (wt X * f X ^ 2 * W X * β) * pD X) := (hI1.sub hI2).const_mul _
    refine h1.congr ?_
    filter_upwards [hae] with X hX
    rw [← hX]; ring
  · rw [hPw, hPw, integral_congr_ae hae]
    have hR : (fun X => GibbsWeight (N := N) g q β X *
        (f X * (W X / q (X i)) * CoordinateGradient f X (i, k))) =
        fun X => wt X * f X * W X * CoordinateGradient f X (i, k) := by
      funext X
      rw [show f X * (W X / q (X i)) * CoordinateGradient f X (i, k) =
        (f X * W X * CoordinateGradient f X (i, k)) / q (X i) by ring, hcancel]; ring
    rw [hR, integral_sub hI1 hI2]
    have hI12 : Integrable fun X => (wt X * f X ^ 2) * DW X -
        (wt X * f X ^ 2 * W X * β) * pD X := hI1.sub hI2
    have hI3' : Integrable fun X => 2 * (wt X * f X * W X * CoordinateGradient f X (i, k)) :=
      hI3.const_mul 2
    have := hG0
    rw [hGdef, integral_add hI12 hI3', integral_sub hI1 hI2,
      integral_const_mul] at this
    linear_combination Z⁻¹ * this

end RieszPoincare.Providers.PlanarCount
