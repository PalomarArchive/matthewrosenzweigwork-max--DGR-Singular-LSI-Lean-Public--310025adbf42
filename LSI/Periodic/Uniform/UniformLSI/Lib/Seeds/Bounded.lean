module

public import Mathlib
public import UniformLSI.Lib.Seeds.Source

/-!
# `lem:coulomb-bounded-source`, the one-site form

`coulomb_bounded_source`: against the one-site law `condRef q U` (density `q e^{-U}/Z` with
`q₋ ≤ q ≤ q₊`), a weight `w` dominated by the positive source is form bounded:
`∫ w u² dν ≤ 2 (q₊/q₋) ∫ |∇u|² dν + 2 (q₊/q₋)(K_F + K_U) ∫ u² dν`.
It follows from `coulomb_source_fresh` and a two-sided comparison of `ν`-integrals with
`e^{-U} m`-integrals of nonnegative functions.
-/

@[expose] public section

open MeasureTheory

namespace UniformLSI.Lib.Seeds

open UniformLSI UniformLSI.Lib.PosSplit UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState
  UniformLSI.Lib.Kernel UniformLSI.Lib.UpperLap UniformLSI.Lib.GlobalPI

section Bounded

variable {d : ℕ}

private theorem ae_config_zero {P : Torus d → Prop} (h : ∀ᵐ z ∂torusHaar d, P z) :
    ∀ᵐ X ∂configHaar d 1, P (X 0) := by
  have hmp := measurePreserving_funUnique (torusHaar d) (Fin 1)
  exact hmp.quasiMeasurePreserving.ae h

theorem measurable_of_liftCont {F : Config d 1 → ℝ} (hF : LiftCont F) : Measurable F := by
  obtain ⟨h, hc, hh⟩ := hF
  have : F = h ∘ coverRep := funext hh
  rw [this]
  exact hc.measurable.comp Calculus.measurable_coverRep

/-- Integrals against the one-site law are integrals against its density. -/
theorem integral_condRef {q U : Torus d → ℝ} (hqm : Measurable q)
    (hq0 : ∀ᵐ x ∂torusHaar d, 0 ≤ q x)
    (hUm : Measurable (fun X : Config d 1 => U (X 0))) (g : Config d 1 → ℝ) :
    ∫ X, g X ∂condRef q U =
      ∫ X, (q (X 0) * Real.exp (-U (X 0)) / condZ q U) * g X ∂configHaar d 1 := by
  have hq0' : ∀ᵐ X ∂configHaar d 1, 0 ≤ q (X 0) := ae_config_zero hq0
  have hZ : 0 ≤ condZ q U := by
    unfold condZ
    exact integral_nonneg_of_ae (hq0'.mono fun X hX => mul_nonneg hX (Real.exp_pos _).le)
  have hqm' : Measurable fun X : Config d 1 => q (X 0) := hqm.comp (measurable_pi_apply 0)
  have hm : Measurable fun X : Config d 1 =>
      ENNReal.ofReal (q (X 0) * Real.exp (-U (X 0)) / condZ q U) :=
    ENNReal.measurable_ofReal.comp ((hqm'.mul hUm.neg.exp).div_const _)
  unfold condRef
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hq0'.mono fun X hX => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hX (Real.exp_pos _).le) hZ)]

/-- Two-sided comparison of one-site integrals of nonnegative functions with `e^{-U} m`-integrals. -/
theorem condRef_comparison {q U : Torus d → ℝ} (hqm : Measurable q) {qm qp : ℝ} (hqm0 : 0 < qm)
    (hq : ∀ᵐ x ∂torusHaar d, qm ≤ q x ∧ q x ≤ qp)
    (hU : IsSmoothTest (fun X : Config d 1 => U (X 0))) {g : Config d 1 → ℝ}
    (hgm : Measurable g) (hg0 : ∀ X, 0 ≤ g X) :
    qm / condZ q U * ∫ X, Real.exp (-U (X 0)) * g X ∂configHaar d 1 ≤
        ∫ X, g X ∂condRef q U ∧
      ∫ X, g X ∂condRef q U ≤
        qp / condZ q U * ∫ X, Real.exp (-U (X 0)) * g X ∂configHaar d 1 := by
  have hUm : Measurable fun X : Config d 1 => U (X 0) := measurable_of_isSmoothTest hU
  have hq' : ∀ᵐ X ∂configHaar d 1, qm ≤ q (X 0) ∧ q (X 0) ≤ qp := ae_config_zero hq
  have hq0 : ∀ᵐ x ∂torusHaar d, 0 ≤ q x := hq.mono fun x hx => hqm0.le.trans hx.1
  have hqp : 0 ≤ qp := by
    obtain ⟨x, hx⟩ := hq.exists
    exact hqm0.le.trans (hx.1.trans hx.2)
  have hqm' : Measurable fun X : Config d 1 => q (X 0) := hqm.comp (measurable_pi_apply 0)
  have hEm : Measurable fun X : Config d 1 => Real.exp (-U (X 0)) := hUm.neg.exp
  -- positivity of the normalizer
  have hEi : Integrable (fun X : Config d 1 => Real.exp (-U (X 0))) (configHaar d 1) :=
    integrable_exp_neg hU
  have hEpos : 0 < ∫ X, Real.exp (-U (X 0)) ∂configHaar d 1 := torusGroundZ_pos hU
  have hIaE : Integrable (fun X : Config d 1 => q (X 0) * Real.exp (-U (X 0))) (configHaar d 1) := by
    refine (hEi.const_mul qp).mono' (hqm'.mul hEm).aestronglyMeasurable ?_
    filter_upwards [hq'] with X hX
    rw [Real.norm_of_nonneg (mul_nonneg (hqm0.le.trans hX.1) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hX.2 (Real.exp_pos _).le
  have hZlow : qm * ∫ X, Real.exp (-U (X 0)) ∂configHaar d 1 ≤ condZ q U := by
    unfold condZ
    rw [← integral_const_mul]
    refine integral_mono_ae (hEi.const_mul qm) hIaE ?_
    filter_upwards [hq'] with X hX
    exact mul_le_mul_of_nonneg_right hX.1 (Real.exp_pos _).le
  have hZ : 0 < condZ q U := lt_of_lt_of_le (mul_pos hqm0 hEpos) hZlow
  rw [integral_condRef hqm hq0 hUm g]
  -- integrability transfer
  have hiff : Integrable (fun X => Real.exp (-U (X 0)) * g X) (configHaar d 1) ↔
      Integrable (fun X => (q (X 0) * Real.exp (-U (X 0)) / condZ q U) * g X) (configHaar d 1) := by
    have hm1 : Measurable fun X => Real.exp (-U (X 0)) * g X := hEm.mul hgm
    have hm2 : Measurable fun X => (q (X 0) * Real.exp (-U (X 0)) / condZ q U) * g X :=
      ((hqm'.mul hEm).div_const _).mul hgm
    constructor
    · intro h
      refine (h.const_mul (qp / condZ q U)).mono' hm2.aestronglyMeasurable ?_
      filter_upwards [hq'] with X hX
      have h1 : 0 ≤ (q (X 0) * Real.exp (-U (X 0)) / condZ q U) * g X :=
        mul_nonneg (div_nonneg (mul_nonneg (hqm0.le.trans hX.1) (Real.exp_pos _).le) hZ.le)
          (hg0 X)
      rw [Real.norm_of_nonneg h1]
      calc (q (X 0) * Real.exp (-U (X 0)) / condZ q U) * g X
          = (q (X 0) / condZ q U) * (Real.exp (-U (X 0)) * g X) := by ring
        _ ≤ (qp / condZ q U) * (Real.exp (-U (X 0)) * g X) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hX.2 hZ.le)
              (mul_nonneg (Real.exp_pos _).le (hg0 X))
    · intro h
      refine (h.const_mul (condZ q U / qm)).mono' hm1.aestronglyMeasurable ?_
      filter_upwards [hq'] with X hX
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg0 X))]
      have h2 : 0 ≤ Real.exp (-U (X 0)) * g X := mul_nonneg (Real.exp_pos _).le (hg0 X)
      calc Real.exp (-U (X 0)) * g X
          ≤ (condZ q U / qm) * ((q (X 0) * Real.exp (-U (X 0)) / condZ q U) * g X) := by
            have : (condZ q U / qm) * ((q (X 0) * Real.exp (-U (X 0)) / condZ q U) * g X) =
                (q (X 0) / qm) * (Real.exp (-U (X 0)) * g X) := by
              field_simp
            rw [this]
            have h3 : 1 ≤ q (X 0) / qm := by rw [le_div_iff₀ hqm0]; linarith [hX.1]
            nlinarith
        _ = _ := rfl
  by_cases hI : Integrable (fun X => Real.exp (-U (X 0)) * g X) (configHaar d 1)
  · have hI2 := hiff.1 hI
    constructor
    · rw [← integral_const_mul]
      refine integral_mono_ae (hI.const_mul _) hI2 ?_
      filter_upwards [hq'] with X hX
      have h2 : 0 ≤ Real.exp (-U (X 0)) * g X := mul_nonneg (Real.exp_pos _).le (hg0 X)
      calc qm / condZ q U * (Real.exp (-U (X 0)) * g X)
          ≤ (q (X 0) / condZ q U) * (Real.exp (-U (X 0)) * g X) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hX.1 hZ.le) h2
        _ = _ := by ring
    · rw [← integral_const_mul]
      refine integral_mono_ae hI2 (hI.const_mul _) ?_
      filter_upwards [hq'] with X hX
      have h2 : 0 ≤ Real.exp (-U (X 0)) * g X := mul_nonneg (Real.exp_pos _).le (hg0 X)
      calc (q (X 0) * Real.exp (-U (X 0)) / condZ q U) * g X
          = (q (X 0) / condZ q U) * (Real.exp (-U (X 0)) * g X) := by ring
        _ ≤ qp / condZ q U * (Real.exp (-U (X 0)) * g X) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hX.2 hZ.le) h2
  · have hI2 : ¬ Integrable (fun X => (q (X 0) * Real.exp (-U (X 0)) / condZ q U) * g X)
        (configHaar d 1) := fun h => hI (hiff.2 h)
    rw [integral_undef hI, integral_undef hI2]
    simp

theorem coulomb_bounded_source {d : ℕ} {F : Torus d → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1) {KF KU : ℝ}
    (hσ : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) → 0 ≤ sourcePair F KF φ)
    {U : Torus d → ℝ} (hU : IsSmoothTest (fun X : Config d 1 => U (X 0)))
    (hUL : ∀ X : Config d 1, covLap (fun Y : Config d 1 => U (Y 0)) X ≤ KU)
    {q : Torus d → ℝ} (hqm : Measurable q) {qm qp : ℝ} (hqm0 : 0 < qm)
    (hq : ∀ᵐ x ∂torusHaar d, qm ≤ q x ∧ q x ≤ qp)
    {w : Torus d → ℝ} (hwm : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hw : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
      ∫ X, w (X 0) * φ X ∂configHaar d 1 ≤ sourcePair F KF φ)
    (u : Config d 1 → ℝ) (hu : IsSmoothTest u) :
    ∫ X, w (X 0) * u X ^ 2 ∂condRef q U ≤
      2 * (qp / qm) * ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂condRef q U +
        2 * (qp / qm) * (KF + KU) * ∫ X, u X ^ 2 ∂condRef q U := by
  set Z := condZ q U with hZdef
  have hKF := sourceConst_nonneg hσ
  have hKU := covLapConst_nonneg hU hUL
  have hqp : qm ≤ qp := by
    obtain ⟨x, hx⟩ := hq.exists
    exact hx.1.trans hx.2
  -- the positivity of Z, as in `condRef_comparison`
  have hZpos : 0 < Z := by
    have hq' : ∀ᵐ X ∂configHaar d 1, qm ≤ q (X 0) ∧ q (X 0) ≤ qp := ae_config_zero hq
    have hqm' : Measurable fun X : Config d 1 => q (X 0) := hqm.comp (measurable_pi_apply 0)
    have hEm : Measurable fun X : Config d 1 => Real.exp (-U (X 0)) :=
      (measurable_of_isSmoothTest hU).neg.exp
    have hEi : Integrable (fun X : Config d 1 => Real.exp (-U (X 0))) (configHaar d 1) :=
      integrable_exp_neg hU
    have hIaE : Integrable (fun X : Config d 1 => q (X 0) * Real.exp (-U (X 0)))
        (configHaar d 1) := by
      refine (hEi.const_mul qp).mono' (hqm'.mul hEm).aestronglyMeasurable ?_
      filter_upwards [hq'] with X hX
      rw [Real.norm_of_nonneg (mul_nonneg (hqm0.le.trans hX.1) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right hX.2 (Real.exp_pos _).le
    have hZlow : qm * ∫ X, Real.exp (-U (X 0)) ∂configHaar d 1 ≤ Z := by
      rw [hZdef]; unfold condZ
      rw [← integral_const_mul]
      refine integral_mono_ae (hEi.const_mul qm) hIaE ?_
      filter_upwards [hq'] with X hX
      exact mul_le_mul_of_nonneg_right hX.1 (Real.exp_pos _).le
    exact lt_of_lt_of_le (mul_pos hqm0 (torusGroundZ_pos hU)) hZlow
  have hfresh := coulomb_source_fresh hFm hF0 hF1 hσ hU hUL u hu
  -- the three nonnegative test functions
  have hg1m : Measurable fun X : Config d 1 => w (X 0) * u X ^ 2 :=
    (hwm.comp (measurable_pi_apply 0)).mul ((measurable_of_isSmoothTest hu).pow_const 2)
  have hg1 : ∀ X : Config d 1, 0 ≤ w (X 0) * u X ^ 2 := fun X => mul_nonneg (hw0 _) (sq_nonneg _)
  have hg2l : LiftCont (fun X => ‖labeledGradient u hu X‖ ^ 2) :=
    (liftCont_norm_labeledGradient hu).pow 2
  have hg3l : LiftCont (fun X => u X ^ 2) := (liftCont_of_isSmoothTest hu).pow 2
  have c1 := (condRef_comparison hqm hqm0 hq hU hg1m hg1).2
  have c2 := (condRef_comparison hqm hqm0 hq hU (measurable_of_liftCont hg2l) fun X => sq_nonneg _).1
  have c3 := (condRef_comparison hqm hqm0 hq hU (measurable_of_liftCont hg3l) fun X => sq_nonneg _).1
  -- `∫ e^{-U} (w u²) ≤ σ(u² e^{-U})`
  have hphi : IsSmoothTest (fun X => u X ^ 2 * Real.exp (-(fun X : Config d 1 => U (X 0)) X)) :=
    isSmoothTest_sq_mul_exp hu hU
  have hwφ := hw _ hphi fun X => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have e1 : ∫ X, Real.exp (-U (X 0)) * (w (X 0) * u X ^ 2) ∂configHaar d 1 =
      ∫ X, w (X 0) * (u X ^ 2 * Real.exp (-(fun X : Config d 1 => U (X 0)) X)) ∂configHaar d 1 := by
    congr 1; funext X; ring
  rw [e1] at c1
  set T1 := ∫ X, Real.exp (-U (X 0)) * ‖labeledGradient u hu X‖ ^ 2 ∂configHaar d 1
  set T2 := ∫ X, Real.exp (-U (X 0)) * u X ^ 2 ∂configHaar d 1
  set I2 := ∫ X, ‖labeledGradient u hu X‖ ^ 2 ∂condRef q U
  set I3 := ∫ X, u X ^ 2 ∂condRef q U
  have hI3 : 0 ≤ I3 := integral_nonneg fun X => sq_nonneg _
  have hI2 : 0 ≤ I2 := integral_nonneg fun X => sq_nonneg _
  have hfresh' : ∫ X, w (X 0) * (u X ^ 2 * Real.exp (-(fun X : Config d 1 => U (X 0)) X))
      ∂configHaar d 1 ≤ 2 * T1 + (2 * KF + KU) * T2 := hwφ.trans hfresh
  -- `T1 ≤ (Z/qm) I2`, `T2 ≤ (Z/qm) I3`
  have hT1 : T1 ≤ Z / qm * I2 := by
    have := mul_le_mul_of_nonneg_left c2 (div_nonneg hZpos.le hqm0.le)
    have e : Z / qm * (qm / Z * T1) = T1 := by field_simp
    linarith
  have hT2 : T2 ≤ Z / qm * I3 := by
    have := mul_le_mul_of_nonneg_left c3 (div_nonneg hZpos.le hqm0.le)
    have e : Z / qm * (qm / Z * T2) = T2 := by field_simp
    linarith
  have hqpZ : 0 ≤ qp / Z := div_nonneg (hqm0.le.trans hqp) hZpos.le
  have hc : 0 ≤ 2 * KF + KU := by linarith
  have key : ∫ X, w (X 0) * u X ^ 2 ∂condRef q U ≤
      qp / Z * (2 * (Z / qm * I2) + (2 * KF + KU) * (Z / qm * I3)) := by
    refine c1.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hqpZ
    have := mul_le_mul_of_nonneg_left hT2 hc
    linarith
  have e2 : qp / Z * (2 * (Z / qm * I2) + (2 * KF + KU) * (Z / qm * I3)) =
      2 * (qp / qm) * I2 + (2 * KF + KU) * (qp / qm) * I3 := by
    field_simp
  rw [e2] at key
  have hqq : 0 ≤ qp / qm := div_nonneg (hqm0.le.trans hqp) hqm0.le
  have h4 : (2 * KF + KU) * (qp / qm) * I3 ≤ 2 * (qp / qm) * (KF + KU) * I3 := by
    have : (2 * KF + KU) ≤ 2 * (KF + KU) := by linarith
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hqq) hI3
    nlinarith [h5]
  linarith

end Bounded

end UniformLSI.Lib.Seeds

end
