module

public import Mathlib
public import UniformLSI.Lib.Regular.Defs
public import UniformLSI.Lib.GroundState.Conjugation
public import UniformLSI.Lib.GroundState.Identity
public import UniformLSI.Lib.LSI.Haar
public import UniformLSI.Lib.UpperLap.Main
public import UniformLSI.Lib.Completion.Tight

/-!
# The smooth-potential LSI

Defective LSI for `ρ_V = e^{-V} m / Z` under a form bound (ground-state conjugation, Haar LSI,
ground-source identity), tightening by Rothaus and Poincaré, and the multiplier comparison.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace UniformLSI.Lib.Regular

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.UpperLap

variable {d : ℕ}

theorem memLp_two_of_isSmoothTest {w : Config d 1 → ℝ} (hw : IsSmoothTest w)
    (μ : Measure (Config d 1)) [IsFiniteMeasure μ] : MemLp w 2 μ := by
  obtain ⟨C, hC⟩ := exists_bound_of_isSmoothTest hw
  exact MemLp.of_bound (measurable_of_isSmoothTest hw).aestronglyMeasurable C
    (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hC X)

/-- **Defective LSI** for `ρ_V = e^{-V} m / Z` under a form bound (smooth case). -/
theorem ground_defective {CH : ℝ} (hCH : 0 < CH)
    (hLSI : ∀ (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
      entropyExt (configHaar d 1) (fun X => (f X ^ 2).toNNReal) (LSI.hAEM f hf) ≤
        ENNReal.ofReal (CH * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d 1))
    {V : Config d 1 → ℝ} (hV : IsSmoothTest V) (hV0 : ∀ X, 0 ≤ V X) {L A' θ C' : ℝ}
    (hA' : 0 ≤ A') (hθ : 0 ≤ θ) (hVL : ∀ X, covLap V X ≤ L)
    (hFB : ∀ (ψ : Config d 1 → ℝ) (hψ : IsSmoothTest ψ),
      ∫ X, V X * ψ X ^ 2 ∂configHaar d 1 ≤
        A' * ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 +
        θ * ∫ X, (L - covLap V X) * ψ X ^ 2 ∂configHaar d 1 + C' * ∫ X, ψ X ^ 2 ∂configHaar d 1)
    (w : Config d 1 → ℝ) (hw : IsSmoothTest w) :
    @entropyExt _ _ (torusGroundRef V) (torusGroundRef_isProbability hV)
        (fun X => (w X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hw).pow_const 2).real_toNNReal.aemeasurable ≤
      ENNReal.ofReal ((CH + A' + 2 * θ) * ∫ X, ‖labeledGradient w hw X‖ ^ 2 ∂torusGroundRef V +
        ((CH + A' + 2 * θ) * L / 2 + C') * ∫ X, w X ^ 2 ∂torusGroundRef V) := by
  have hP := torusGroundRef_isProbability hV
  have hwm := measurable_of_isSmoothTest hw
  have hψ := isSmoothTest_torusGroundPsi hV hw
  set ψ := torusGroundPsi V w with hψdef
  obtain ⟨hiff, heq⟩ := torus_entropy_conjugation hV hwm (memLp_two_of_isSmoothTest hw _)
  have hH : entropyExt (configHaar d 1) (fun X => (ψ X ^ 2).toNNReal)
      ((measurable_torusGroundPsi hV hwm).pow_const 2).real_toNNReal.aemeasurable ≤
      ENNReal.ofReal (CH * ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1) := hLSI ψ hψ
  have hfin : entropyExt (configHaar d 1) (fun X => (ψ X ^ 2).toNNReal)
      ((measurable_torusGroundPsi hV hwm).pow_const 2).real_toNNReal.aemeasurable ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hH
  have hfinρ := fun h => hfin (hiff.1 h)
  rw [← ENNReal.ofReal_toReal hfinρ]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [heq hfin]
  set Z := torusGroundZ V with hZ
  have hZ0 : 0 < Z := torusGroundZ_pos hV
  have hZ1 : Z ≤ 1 := torusGroundZ_le_one hV hV0
  set G := ∫ X, ‖labeledGradient w hw X‖ ^ 2 ∂torusGroundRef V with hG
  set Q := ∫ X, w X ^ 2 ∂torusGroundRef V with hQ
  have hQ0 : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hG0 : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  -- the Haar entropy
  have h1 : (entropyExt (configHaar d 1) (fun X => (ψ X ^ 2).toNNReal)
      ((measurable_torusGroundPsi hV hwm).pow_const 2).real_toNNReal.aemeasurable).toReal ≤
      CH * ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCH.le (integral_nonneg fun _ => sq_nonneg _)) hH
  -- the potential term
  have h2 : ∫ X, w X ^ 2 * V X ∂torusGroundRef V = ∫ X, V X * ψ X ^ 2 ∂configHaar d 1 := by
    rw [integral_torusGroundRef hV]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [hψdef, torusGroundPsi_sq hV]
    ring
  have h3 : Real.log Z * Q ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hZ0.le hZ1) hQ0
  have hψ2 : ∫ X, ψ X ^ 2 ∂configHaar d 1 = Q := by
    rw [hQ, integral_torusGroundRef hV]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [hψdef, torusGroundPsi_sq hV]
  -- the ground-state source identity
  have hgs := torus_ground_source hV hw hVL
  rw [← hψdef] at hgs
  have lg : LiftCont fun X => ‖covGrad ψ X‖ := liftCont_norm_labeledGradient hψ
  have lV : LiftCont fun X => ‖covGrad V X‖ := liftCont_norm_labeledGradient hV
  have lψ : LiftCont ψ := liftCont_of_isSmoothTest hψ
  have lL : LiftCont (covLap V) := liftCont_covLap hV
  have i1 : Integrable (fun X => ‖covGrad ψ X‖ ^ 2) (configHaar d 1) := (lg.pow 2).integrable
  have i2 : Integrable (fun X => 1 / 4 * ‖covGrad V X‖ ^ 2 * ψ X ^ 2) (configHaar d 1) :=
    (((LiftCont.const (1 / 4)).mul (lV.pow 2)).mul (lψ.pow 2)).integrable
  have i3 : Integrable (fun X => 1 / 2 * (L - covLap V X) * ψ X ^ 2) (configHaar d 1) :=
    (((LiftCont.const (1 / 2)).mul ((LiftCont.const L).sub lL)).mul (lψ.pow 2)).integrable
  have i12 : Integrable (fun X => ‖covGrad ψ X‖ ^ 2 + 1 / 4 * ‖covGrad V X‖ ^ 2 * ψ X ^ 2)
      (configHaar d 1) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2] at hgs
  have n1 : 0 ≤ ∫ X, ‖covGrad ψ X‖ ^ 2 ∂configHaar d 1 := integral_nonneg fun _ => sq_nonneg _
  have n2 : 0 ≤ ∫ X, 1 / 4 * ‖covGrad V X‖ ^ 2 * ψ X ^ 2 ∂configHaar d 1 :=
    integral_nonneg fun _ => by positivity
  have n3 : 0 ≤ ∫ X, 1 / 2 * (L - covLap V X) * ψ X ^ 2 ∂configHaar d 1 :=
    integral_nonneg fun X => mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (hVL X)))
      (sq_nonneg _)
  have e3 : ∫ X, (L - covLap V X) * ψ X ^ 2 ∂configHaar d 1 =
      2 * ∫ X, 1 / 2 * (L - covLap V X) * ψ X ^ 2 ∂configHaar d 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    ring
  have hFB' := hFB ψ hψ
  rw [e3, hψ2] at hFB'
  have e4 : ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 =
      ∫ X, ‖covGrad ψ X‖ ^ 2 ∂configHaar d 1 := rfl
  rw [e4] at h1 hFB'
  rw [h2]
  have hR := hgs
  have hCH0 := hCH.le
  have k1 : CH * ∫ X, ‖covGrad ψ X‖ ^ 2 ∂configHaar d 1 ≤ CH * (G + L / 2 * Q) :=
    mul_le_mul_of_nonneg_left (by linarith) hCH0
  have k2 : A' * ∫ X, ‖covGrad ψ X‖ ^ 2 ∂configHaar d 1 ≤ A' * (G + L / 2 * Q) :=
    mul_le_mul_of_nonneg_left (by linarith) hA'
  have k3 : θ * (2 * ∫ X, 1 / 2 * (L - covLap V X) * ψ X ^ 2 ∂configHaar d 1) ≤
      θ * (2 * (G + L / 2 * Q)) :=
    mul_le_mul_of_nonneg_left (by linarith) hθ
  nlinarith


/-- **Tightening** on smooth tests: defective LSI plus Poincaré inequality. -/
theorem tight_smooth {P : Measure (Config d 1)} [IsProbabilityMeasure P] {D E CP : ℝ}
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hdef : ∀ (w : Config d 1 → ℝ) (hw : IsSmoothTest w),
      entropyExt P (fun X => (w X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hw).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (D * ∫ X, ‖labeledGradient w hw X‖ ^ 2 ∂P + E * ∫ X, w X ^ 2 ∂P))
    (hpi : ∀ (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
      ∫ X, (f X - ∫ Y, f Y ∂P) ^ 2 ∂P ≤ CP * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂P)
    (f : Config d 1 → ℝ) (hf : IsSmoothTest f) :
    entropyExt P (fun X => (f X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
      ENNReal.ofReal ((D + (E + 2) * CP) * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂P) := by
  have h1 := memLp_two_of_isSmoothTest hf P
  set c := ∫ X, f X ∂P with hc
  set G := ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂P with hG
  have hG0 : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  set Vr := ∫ X, (f X - c) ^ 2 ∂P with hVr
  have hV0 : 0 ≤ Vr := integral_nonneg fun _ => sq_nonneg _
  have hPI : Vr ≤ CP * G := hpi f hf
  have hw := Completion.isSmoothTest_sub_const hf c
  have hdw := hdef (fun X => f X - c) hw
  have eg : ∫ X, ‖labeledGradient (fun X => f X - c) hw X‖ ^ 2 ∂P = G := by
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [Completion.labeledGradient_sub_const hf c X]
  rw [eg] at hdw
  have hR := GroundState.rothaus h1
  have hvar : evariance f P = ENNReal.ofReal Vr := by
    rw [← ofReal_variance h1, variance_eq_integral h1.aestronglyMeasurable.aemeasurable]
  rw [hvar] at hR
  refine hR.trans ?_
  calc entropyExt P (fun x => ((f x - ∫ y, f y ∂P) ^ 2).toNNReal)
          ((h1.aestronglyMeasurable.aemeasurable.sub_const _).pow_const 2).real_toNNReal +
        2 * ENNReal.ofReal Vr
      ≤ ENNReal.ofReal (D * G + E * Vr) + ENNReal.ofReal (2 * Vr) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        exact add_le_add hdw le_rfl
    _ = ENNReal.ofReal (D * G + E * Vr + 2 * Vr) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal ((D + (E + 2) * CP) * G) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : (E + 2) * Vr ≤ (E + 2) * (CP * G) :=
          mul_le_mul_of_nonneg_left hPI (by linarith)
        nlinarith

/-- **Multiplier comparison**: from `ρ_V` to `condRef q V'` with `V = V' ∘ eval₀`. -/
theorem condRef_lsi_of_ground {V' : Torus d → ℝ}
    (hV : IsSmoothTest (fun X : Config d 1 => V' (X 0))) (hV0 : ∀ z, 0 ≤ V' z)
    {q : Torus d → ℝ} (hqm : Measurable q)
    {qm qp : ℝ} (hqm0 : 0 < qm) (hq : ∀ z, qm ≤ q z ∧ q z ≤ qp) {C : ℝ} (hC0 : 0 ≤ C)
    (hLSI : ∀ (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
      @entropyExt _ _ (torusGroundRef (fun X : Config d 1 => V' (X 0)))
          (torusGroundRef_isProbability hV) (fun X => (f X ^ 2).toNNReal)
          ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
        ENNReal.ofReal (C * ∫ X, ‖labeledGradient f hf X‖ ^ 2
          ∂torusGroundRef (fun X : Config d 1 => V' (X 0))))
    [IsProbabilityMeasure (condRef q V')] (f : Config d 1 → ℝ) (hf : IsSmoothTest f) :
    entropyExt (condRef q V') (fun X => (f X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
      ENNReal.ofReal (qp / qm * C * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂condRef q V') := by
  set V : Config d 1 → ℝ := fun X => V' (X 0) with hVdef
  have hP := torusGroundRef_isProbability hV
  set ρ := torusGroundRef V with hρ
  set ν := condRef q V' with hν
  have hZ := torusGroundZ_pos hV
  set Z := torusGroundZ V
  have hVm : Measurable V := measurable_of_isSmoothTest hV
  have hqp0 : 0 < qp := hqm0.trans_le ((hq 0).1.trans (hq 0).2)
  have hq0 : ∀ z, 0 < q z := fun z => hqm0.trans_le (hq z).1
  -- the normalizer of `ν`
  have hZq : 0 < condZ q V' :=
    (weight_facts (V := V') hVm hV0 hqm hqm0 hq).2.2
  set Zq := condZ q V'
  -- the comparison constants
  set b : ℝ≥0 := ⟨qp * Z / Zq, by positivity⟩ with hb
  set a : ℝ≥0 := ⟨qm * Z / Zq, by positivity⟩ with ha
  have ha0 : 0 < a := by
    show (0 : ℝ) < qm * Z / Zq
    positivity
  have hdens : ∀ (r : ℝ≥0), (r : ℝ≥0∞) • ρ = (configHaar d 1).withDensity
      (fun X => ENNReal.ofReal ((r : ℝ) * (Real.exp (-V X) / Z))) := by
    intro r
    rw [hρ, torusGroundRef, ← withDensity_smul' _ _ ENNReal.coe_ne_top]
    congr 1
    funext X
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg r), ENNReal.ofReal_coe_nnreal]
  have hb' : ν ≤ b • ρ := by
    rw [show b • ρ = (b : ℝ≥0∞) • ρ from rfl, hdens, hν, condRef]
    refine withDensity_mono (Eventually.of_forall fun X => ENNReal.ofReal_le_ofReal ?_)
    show q (X 0) * Real.exp (-V' (X 0)) / Zq ≤ qp * Z / Zq * (Real.exp (-V' (X 0)) / Z)
    rw [show qp * Z / Zq * (Real.exp (-V' (X 0)) / Z) = qp * Real.exp (-V' (X 0)) / Zq by
      field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hq _).2 (Real.exp_pos _).le)
      hZq.le
  have ha' : a • ρ ≤ ν := by
    rw [show a • ρ = (a : ℝ≥0∞) • ρ from rfl, hdens, hν, condRef]
    refine withDensity_mono (Eventually.of_forall fun X => ENNReal.ofReal_le_ofReal ?_)
    show qm * Z / Zq * (Real.exp (-V' (X 0)) / Z) ≤ q (X 0) * Real.exp (-V' (X 0)) / Zq
    rw [show qm * Z / Zq * (Real.exp (-V' (X 0)) / Z) = qm * Real.exp (-V' (X 0)) / Zq by
      field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hq _).1 (Real.exp_pos _).le)
      hZq.le
  have hfm := measurable_of_isSmoothTest hf
  have hent := ent_le_of_le_smul ha' hb' hfm
  -- the energies
  have lg := (liftCont_norm_labeledGradient hf).pow 2
  have hgi : ∀ μ : Measure (Config d 1), IsFiniteMeasure μ →
      Integrable (fun X => ‖labeledGradient f hf X‖ ^ 2) μ := by
    intro μ _
    obtain ⟨Cg, hCg⟩ := exists_bound_bddMeas (BddMeas.of_liftCont lg)
    exact Integrable.of_bound (BddMeas.of_liftCont lg).1.aestronglyMeasurable Cg
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hCg.2 X)
  set Gρ := ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂ρ with hGρ
  set Gν := ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂ν with hGν
  have hGν0 : 0 ≤ Gν := integral_nonneg fun _ => sq_nonneg _
  have hGρ0 : 0 ≤ Gρ := integral_nonneg fun _ => sq_nonneg _
  have hGle : Gρ ≤ Gν / a := by
    have h := lintegral_le_of_smul_le ha0 ha' (fun X => ENNReal.ofReal (‖labeledGradient f hf X‖ ^ 2))
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi ρ inferInstance)
        (Eventually.of_forall fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal (hgi ν inferInstance)
        (Eventually.of_forall fun _ => sq_nonneg _)] at h
    have e : ((a⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((a : ℝ)⁻¹) := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv]
    rw [e, ← ENNReal.ofReal_mul (inv_nonneg.2 (NNReal.coe_nonneg _))] at h
    rw [div_eq_inv_mul]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.2 (NNReal.coe_nonneg _)) hGν0)).1 h
  calc entropyExt ν (fun X => (f X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable
      ≤ (b : ℝ≥0∞) * ENNReal.ofReal (C * Gρ) := hent.trans (by gcongr; exact hLSI f hf)
    _ = ENNReal.ofReal ((b : ℝ) * (C * Gρ)) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal (qp / qm * C * Gν) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hb0 : (0 : ℝ) ≤ b := NNReal.coe_nonneg _
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGle hC0) hb0
        refine this.trans (le_of_eq ?_)
        show qp * Z / Zq * (C * (Gν / (qm * Z / Zq))) = qp / qm * C * Gν
        field_simp

end UniformLSI.Lib.Regular

end
