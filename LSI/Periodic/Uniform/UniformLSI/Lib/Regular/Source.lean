module

public import Mathlib
public import UniformLSI.Lib.Regular.Smooth
public import UniformLSI.Lib.Regular.Translate
public import UniformLSI.Lib.LSI.Entropy

/-!
# The source criterion (`prop:regular-source-criterion`, first assertion)

`source_lsi`: under the source/form bound (4.1) for `G`, the one-site laws
`condRef q (chargePotential G ε η)` with point charges `η` of mass `≤ B`, `ε > 0` and bounded
multipliers `q` satisfy an LSI with one constant.

Proof: Fejér mollification gives smooth potentials `moll n U` with the same form bound and
`Δ (moll n U) ≤ B M`; ground-state conjugation and the Haar LSI give a defective LSI for
`e^{-moll n U}`, tightened by Rothaus and the upper-Laplacian Poincaré inequality; the multiplier
costs `qp / qm`; and the unnormalized weighted entropies converge as the weights converge in `L¹`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace UniformLSI.Lib.Regular

open UniformLSI UniformLSI.Lib.CondPI UniformLSI.Lib.GroundState UniformLSI.Lib.UpperLap

variable {d : ℕ}

/-! ### Point charges -/

theorem pointCharges_univ {ι : Type} [Fintype ι] (γ : ι → ℝ≥0) (pin : ι → Torus d) :
    pointCharges γ pin Set.univ = ∑ l, (γ l : ℝ≥0∞) := by
  simp [pointCharges]

instance pointCharges_finite {ι : Type} [Fintype ι] (γ : ι → ℝ≥0) (pin : ι → Torus d) :
    IsFiniteMeasure (pointCharges γ pin) :=
  ⟨by rw [pointCharges_univ]; exact ENNReal.sum_lt_top.2 fun l _ => ENNReal.coe_lt_top⟩

theorem pointCharges_real_univ {ι : Type} [Fintype ι] (γ : ι → ℝ≥0) (pin : ι → Torus d) :
    (pointCharges γ pin).real Set.univ = ∑ l, (γ l : ℝ) := by
  rw [measureReal_def, pointCharges_univ, ENNReal.toReal_sum fun l _ => ENNReal.coe_ne_top]
  rfl

/-! ### Averaging against a probability density -/

theorem sourceForm_density {G : Torus d → ℝ} (hGm : Measurable G)
    (hGi : Integrable G (torusHaar d)) {M A θ C₀ : ℝ} (hF : SourceForm G M A θ C₀)
    {ρ : Torus d → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ t, 0 ≤ ρ t)
    (hρ1 : ∫ t, ρ t ∂torusHaar d = 1) :
    SourceForm (fun x => ∫ t, ρ t * G (x - t) ∂torusHaar d) M A θ C₀ := by
  have hρi : Integrable ρ (torusHaar d) :=
    Integrable.of_integral_ne_zero (by rw [hρ1]; exact one_ne_zero)
  set lam := (torusHaar d).withDensity fun t => ((ρ t).toNNReal : ℝ≥0∞) with hlam
  have hmass : lam Set.univ = 1 := by
    rw [hlam, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change ∫⁻ t, ENNReal.ofReal (ρ t) ∂torusHaar d = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hρi (Eventually.of_forall hρ0), hρ1,
      ENNReal.ofReal_one]
  have : IsFiniteMeasure lam := ⟨by rw [hmass]; exact ENNReal.one_lt_top⟩
  have hm1 : lam.real Set.univ = 1 := by rw [measureReal_def, hmass, ENNReal.toReal_one]
  have h := sourceForm_conv hGm hGi hF lam
  rw [hm1, one_mul, one_mul, one_mul] at h
  have e : (fun x => ∫ t, G (x - t) ∂lam) = fun x => ∫ t, ρ t * G (x - t) ∂torusHaar d := by
    funext x
    rw [hlam, integral_withDensity_eq_integral_smul hρm.real_toNNReal]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hρ0 t)]
  rwa [e] at h

theorem heatSmooth_eq_conv (G : Torus d → ℝ) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) :
    heatSmooth G ε = fun x => ∫ t, Kernel.hk d ε t * G (x - t) ∂torusHaar d := by
  rw [heatSmooth_of_pos G hε]
  funext x
  have : (torusHaar d).IsAddHaarMeasure := by unfold torusHaar; infer_instance
  have : (torusHaar d).Regular := inferInstance
  have : (torusHaar d).IsNegInvariant := inferInstance
  rw [← integral_sub_left_eq_self (fun w => Kernel.hk d ε (x - w) * G w) (μ := torusHaar d) x]
  simp only [sub_sub_cancel]

theorem moll_eq_conv (n : ℕ) (U : Torus d → ℝ) :
    moll n U = fun x => ∫ t, fejer n (-t) * U (x - t) ∂torusHaar d := by
  funext x
  have : (torusHaar d).IsAddHaarMeasure := by unfold torusHaar; infer_instance
  have : (torusHaar d).Regular := inferInstance
  have : (torusHaar d).IsNegInvariant := inferInstance
  rw [moll_eq, ← integral_sub_left_eq_self (fun s => fejer n (s - x) * U s)
    (μ := torusHaar d) x]
  simp only [sub_sub_cancel_left]

/-! ### Form bound and the ground-state input -/

theorem fb_of_sourceForm {V' : Torus d → ℝ} (hV : IsSmoothTest (fun X : Config d 1 => V' (X 0)))
    {M A θ C₀ : ℝ} (hF : SourceForm V' M A θ C₀) (ψ : Config d 1 → ℝ) (hψ : IsSmoothTest ψ) :
    ∫ X, V' (X 0) * ψ X ^ 2 ∂configHaar d 1 ≤
      A * ∫ X, ‖labeledGradient ψ hψ X‖ ^ 2 ∂configHaar d 1 +
      θ * ∫ X, (M - covLap (fun X : Config d 1 => V' (X 0)) X) * ψ X ^ 2 ∂configHaar d 1 +
      C₀ * ∫ X, ψ X ^ 2 ∂configHaar d 1 := by
  have h := hF ψ hψ
  have hψ2 := isSmoothTest_sq hψ
  have hswap : ∫ X, V' (X 0) * covLap (fun Y => ψ Y ^ 2) X ∂configHaar d 1 =
      ∫ X, covLap (fun X : Config d 1 => V' (X 0)) X * ψ X ^ 2 ∂configHaar d 1 := by
    rw [integral_mul_covLap hV hψ2]
    have := integral_mul_covLap hψ2 hV
    rw [show (∫ X, covLap (fun X : Config d 1 => V' (X 0)) X * ψ X ^ 2 ∂configHaar d 1) =
      ∫ X, ψ X ^ 2 * covLap (fun X : Config d 1 => V' (X 0)) X ∂configHaar d 1 from
        integral_congr_ae (Eventually.of_forall fun X => mul_comm _ _), this]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have b2 : BddMeas (fun X => ψ X ^ 2) := bddMeas_of_isSmoothTest hψ2
  have bL : BddMeas (covLap (fun X : Config d 1 => V' (X 0))) :=
    BddMeas.of_liftCont (liftCont_covLap hV)
  have hsplit : ∫ X, (M - covLap (fun X : Config d 1 => V' (X 0)) X) * ψ X ^ 2 ∂configHaar d 1 =
      M * ∫ X, ψ X ^ 2 ∂configHaar d 1 -
        ∫ X, covLap (fun X : Config d 1 => V' (X 0)) X * ψ X ^ 2 ∂configHaar d 1 := by
    have I1 : Integrable (fun X => M * ψ X ^ 2) (configHaar d 1) := b2.integrable.const_mul M
    have I2 : Integrable (fun X => covLap (fun X : Config d 1 => V' (X 0)) X * ψ X ^ 2)
        (configHaar d 1) := (bL.mul b2).integrable
    rw [← integral_const_mul, ← integral_sub I1 I2]
    exact integral_congr_ae (Eventually.of_forall fun X => by simp only; ring)
  rw [hsplit, ← hswap]
  exact h

/-! ### Unnormalized weighted entropy -/

/-- `∫ W g log g - (∫ W g) log (∫ W g / ∫ W)`. -/
noncomputable def wEnt (W g : Config d 1 → ℝ) : ℝ :=
  ∫ X, W X * (g X * Real.log (g X)) ∂configHaar d 1 -
    (∫ X, W X * g X ∂configHaar d 1) *
      Real.log ((∫ X, W X * g X ∂configHaar d 1) / ∫ X, W X ∂configHaar d 1)

theorem isProbabilityMeasure_condRef {q U : Torus d → ℝ}
    (hW : BddMeas (fun X : Config d 1 => q (X 0) * Real.exp (-U (X 0))))
    (hW0 : ∀ X : Config d 1, 0 ≤ q (X 0) * Real.exp (-U (X 0))) (hZ : 0 < condZ q U) :
    IsProbabilityMeasure (condRef q U) := by
  constructor
  rw [condRef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hW.integrable.div_const _)
      (Eventually.of_forall fun X => div_nonneg (hW0 X) hZ.le), integral_div]
  rw [show (∫ X, q (X 0) * Real.exp (-U (X 0)) ∂configHaar d 1) = condZ q U from rfl,
    div_self hZ.ne', ENNReal.ofReal_one]

theorem integral_condRef_eq {q U : Torus d → ℝ}
    (hW : BddMeas (fun X : Config d 1 => q (X 0) * Real.exp (-U (X 0))))
    (hW0 : ∀ X : Config d 1, 0 ≤ q (X 0) * Real.exp (-U (X 0))) (hZ : 0 < condZ q U)
    (F : Config d 1 → ℝ) :
    ∫ X, F X ∂condRef q U =
      (∫ X, q (X 0) * Real.exp (-U (X 0)) * F X ∂configHaar d 1) / condZ q U := by
  have hm : Measurable fun X : Config d 1 =>
      ENNReal.ofReal (q (X 0) * Real.exp (-U (X 0)) / condZ q U) :=
    ENNReal.measurable_ofReal.comp (hW.1.div_const _)
  rw [condRef, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (hW0 X) hZ.le)]
  ring

theorem entropyExt_condRef_eq {q U : Torus d → ℝ}
    (hW : BddMeas (fun X : Config d 1 => q (X 0) * Real.exp (-U (X 0))))
    (hW0 : ∀ X : Config d 1, 0 ≤ q (X 0) * Real.exp (-U (X 0))) (hZ : 0 < condZ q U)
    [IsProbabilityMeasure (condRef q U)] (f : Config d 1 → ℝ) (hf : IsSmoothTest f) :
    entropyExt (condRef q U) (fun X => (f X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable =
      ENNReal.ofReal (wEnt (fun X : Config d 1 => q (X 0) * Real.exp (-U (X 0)))
        (fun X => f X ^ 2) / condZ q U) := by
  have bf : BddMeas f := BddMeas.of_liftCont (liftCont_of_isSmoothTest hf)
  obtain ⟨Mf, -, hMf⟩ := exists_bound_bddMeas bf
  have hK : ∀ X, f X ^ 2 ≤ Mf ^ 2 := fun X => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMf X) 2
  rw [LSI.entropyExt_eq_ofReal_entR _ (fun X => f X ^ 2)
    ((measurable_of_isSmoothTest hf).pow_const 2) (fun X => sq_nonneg _) hK]
  congr 1
  rw [LSI.entR, integral_condRef_eq hW hW0 hZ, integral_condRef_eq hW hW0 hZ, wEnt]
  rw [show (∫ X, q (X 0) * Real.exp (-U (X 0)) ∂configHaar d 1) = condZ q U from rfl]
  ring

theorem integral_mul_log_bdd {g : Config d 1 → ℝ} (hg : BddMeas g) :
    BddMeas (fun X => g X * Real.log (g X)) := by
  obtain ⟨hgm, C, hC⟩ := hg
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn
    (f := fun y : ℝ => y * Real.log y) Real.continuous_mul_log.continuousOn
  refine ⟨hgm.mul (Real.measurable_log.comp hgm), K, fun X => ?_⟩
  have := hK (g X) (abs_le.1 (hC X))
  rwa [Real.norm_eq_abs] at this

theorem tendsto_integral_mul_of_L1 {W : Config d 1 → ℝ} {Wn : ℕ → Config d 1 → ℝ}
    (hW : BddMeas W) (hWn : ∀ n, BddMeas (Wn n))
    (hlim : Tendsto (fun n => ∫ X, |Wn n X - W X| ∂configHaar d 1) atTop (𝓝 0))
    {h : Config d 1 → ℝ} (hh : BddMeas h) :
    Tendsto (fun n => ∫ X, Wn n X * h X ∂configHaar d 1) atTop
      (𝓝 (∫ X, W X * h X ∂configHaar d 1)) := by
  obtain ⟨Mh, hMh0, hMh⟩ := exists_bound_bddMeas hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hup := hlim.const_mul Mh
  rw [mul_zero] at hup
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hup
  have I1 := ((hWn n).mul hh).integrable
  have I2 := (hW.mul hh).integrable
  rw [← integral_sub I1 I2, Real.norm_eq_abs, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (I1.sub I2).abs
    ((((hWn n).sub hW).abs).integrable.const_mul Mh) fun X => ?_)
  simp only
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hMh X) (abs_nonneg _)

theorem mul_log_div_eq (b c : ℝ) (hc : c ≠ 0) :
    b * Real.log (b / c) = b * Real.log b - b * Real.log c := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [Real.log_div hb hc]; ring

theorem tendsto_wEnt {W : Config d 1 → ℝ} {Wn : ℕ → Config d 1 → ℝ}
    (hW : BddMeas W) (hWpos : 0 < ∫ X, W X ∂configHaar d 1) (hWn : ∀ n, BddMeas (Wn n))
    (hWnpos : ∀ n, 0 < ∫ X, Wn n X ∂configHaar d 1)
    (hlim : Tendsto (fun n => ∫ X, |Wn n X - W X| ∂configHaar d 1) atTop (𝓝 0))
    {g : Config d 1 → ℝ} (hg : BddMeas g) :
    Tendsto (fun n => wEnt (Wn n) g) atTop (𝓝 (wEnt W g)) := by
  have ha := tendsto_integral_mul_of_L1 hW hWn hlim (integral_mul_log_bdd hg)
  have hb := tendsto_integral_mul_of_L1 hW hWn hlim hg
  have hc := tendsto_integral_mul_of_L1 hW hWn hlim (BddMeas.const 1)
  simp only [mul_one] at hc
  have e : ∀ n, wEnt (Wn n) g = ∫ X, Wn n X * (g X * Real.log (g X)) ∂configHaar d 1 -
      ((∫ X, Wn n X * g X ∂configHaar d 1) * Real.log (∫ X, Wn n X * g X ∂configHaar d 1) -
        (∫ X, Wn n X * g X ∂configHaar d 1) * Real.log (∫ X, Wn n X ∂configHaar d 1)) :=
    fun n => by rw [wEnt, mul_log_div_eq _ _ (hWnpos n).ne']
  have e0 : wEnt W g = ∫ X, W X * (g X * Real.log (g X)) ∂configHaar d 1 -
      ((∫ X, W X * g X ∂configHaar d 1) * Real.log (∫ X, W X * g X ∂configHaar d 1) -
        (∫ X, W X * g X ∂configHaar d 1) * Real.log (∫ X, W X ∂configHaar d 1)) := by
    rw [wEnt, mul_log_div_eq _ _ hWpos.ne']
  simp_rw [e]
  rw [e0]
  exact ha.sub (((Real.continuous_mul_log.tendsto _).comp hb).sub
    (hb.mul (hc.log hWpos.ne')))

/-! ### The smooth case with uniform constants -/

theorem ground_lsi_of_form {CH : ℝ} (hCH : 0 < CH)
    (hLSI : ∀ (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
      entropyExt (configHaar d 1) (fun X => (f X ^ 2).toNNReal) (LSI.hAEM f hf) ≤
        ENNReal.ofReal (CH * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂configHaar d 1))
    {K L A' θ C' C0 : ℝ} (hL : 0 ≤ L) (hA' : 0 ≤ A') (hθ : 0 ≤ θ) (hC' : 0 ≤ C')
    (hC0 : ∀ (V : Config d 1 → ℝ) (_hV : IsSmoothTest V), (∀ X, 0 ≤ V X) →
      ∫ X, V X ∂configHaar d 1 ≤ K → (∀ X, covLap V X ≤ L) →
      ∀ (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
        ∫ X, (f X - ∫ Y, f Y ∂torusGroundRef V) ^ 2 ∂torusGroundRef V ≤
          C0 * ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂torusGroundRef V)
    {V' : Torus d → ℝ} (hV : IsSmoothTest (fun X : Config d 1 => V' (X 0))) (hV0 : ∀ z, 0 ≤ V' z)
    (hVK : ∫ X, V' (X 0) ∂configHaar d 1 ≤ K)
    (hVL : ∀ X, covLap (fun X : Config d 1 => V' (X 0)) X ≤ L)
    (hF : SourceForm V' L A' θ C') (f : Config d 1 → ℝ) (hf : IsSmoothTest f) :
    @entropyExt _ _ (torusGroundRef (fun X : Config d 1 => V' (X 0)))
        (torusGroundRef_isProbability hV) (fun X => (f X ^ 2).toNNReal)
        ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
      ENNReal.ofReal (((CH + A' + 2 * θ) + (((CH + A' + 2 * θ) * L / 2 + C') + 2) * C0) *
        ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂torusGroundRef (fun X : Config d 1 => V' (X 0))) := by
  have := torusGroundRef_isProbability hV
  have hD : 0 ≤ CH + A' + 2 * θ := by positivity
  have hE : 0 ≤ (CH + A' + 2 * θ) * L / 2 + C' := by positivity
  exact tight_smooth hD hE
    (fun w hw => ground_defective hCH hLSI hV (fun X => hV0 (X 0)) hA' hθ hVL
      (fb_of_sourceForm hV hF) w hw)
    (hC0 _ hV (fun X => hV0 (X 0)) hVK hVL) f hf

/-! ### The source criterion -/

theorem source_lsi (d : ℕ) {G : Torus d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G (torusHaar d)) {M A θ C₀ : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hθ : 0 ≤ θ)
    (hC₀ : 0 ≤ C₀)
    (hμ : ∀ φ : Config d 1 → ℝ, IsSmoothTest φ → (∀ X, 0 ≤ φ X) →
      ∫ X, G (X 0) * covLap φ X ∂configHaar d 1 ≤ M * ∫ X, φ X ∂configHaar d 1)
    (hform : SourceForm G M A θ C₀) (B qm qp : ℝ) (hqm : 0 < qm) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] (γ : ι → ℝ≥0) (pin : ι → Torus d),
      (∑ l, (γ l : ℝ)) ≤ B → ∀ ε : ℝ≥0, 0 < (ε : ℝ) →
      ∀ q : Torus d → ℝ, Measurable q → (∀ z, qm ≤ q z ∧ q z ≤ qp) →
      ∀ [IsProbabilityMeasure (condRef q (chargePotential G ε (pointCharges γ pin)))]
        (f : Config d 1 → ℝ) (hf : IsSmoothTest f),
        entropyExt (condRef q (chargePotential G ε (pointCharges γ pin)))
            (fun X => (f X ^ 2).toNNReal)
            ((measurable_of_isSmoothTest hf).pow_const 2).real_toNNReal.aemeasurable ≤
          ENNReal.ofReal (C * ∫ X, ‖labeledGradient f hf X‖ ^ 2
            ∂condRef q (chargePotential G ε (pointCharges γ pin))) := by
  obtain ⟨CH, hCH, hLSI⟩ := LSI.lsi_configHaar
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  obtain ⟨C0, hC00, hC0⟩ := torus_upper_laplacian_pi d 1
    (max B 0 * max (∫ z, G z ∂torusHaar d) 0) (max B 0 * M)
  have hL0 : 0 ≤ max B 0 * M := mul_nonneg hB0 hM
  have hA' : 0 ≤ max B 0 * A := mul_nonneg hB0 hA
  have hC' : 0 ≤ max B 0 * C₀ := mul_nonneg hB0 hC₀
  have hCρ : 0 ≤ (CH + max B 0 * A + 2 * θ) +
      (((CH + max B 0 * A + 2 * θ) * (max B 0 * M) / 2 + max B 0 * C₀) + 2) * C0 := by
    have := hCH.le
    positivity
  set Cρ := (CH + max B 0 * A + 2 * θ) +
      (((CH + max B 0 * A + 2 * θ) * (max B 0 * M) / 2 + max B 0 * C₀) + 2) * C0 with hCρdef
  set qp' := max qp qm with hqp'
  have hqp'0 : 0 < qp' := hqm.trans_le (le_max_right _ _)
  have hC : 0 ≤ qp' / qm * Cρ := mul_nonneg (div_nonneg hqp'0.le hqm.le) hCρ
  refine ⟨qp' / qm * Cρ, hC, ?_⟩
  intro ι _ γ pin hγ ε hε q hq hqb _ f hf
  set η := pointCharges γ pin with hηdef
  have hηr : η.real Set.univ ≤ max B 0 := by
    rw [hηdef, pointCharges_real_univ]; exact hγ.trans (le_max_left _ _)
  have hηr0 : 0 ≤ η.real Set.univ := measureReal_nonneg
  have hqb' : ∀ z, qm ≤ q z ∧ q z ≤ qp' := fun z => ⟨(hqb z).1, (hqb z).2.trans (le_max_left _ _)⟩
  set U := chargePotential G ε η with hU
  have hUm : Measurable U := measurable_chargePotential hGm ε
  have hU0 : ∀ z, 0 ≤ U z := chargePotential_nonneg hG0 ε
  have hUi : Integrable U (torusHaar d) := integrable_chargePotential hGm hG0 hGi ε
  have hUint : ∫ z, U z ∂torusHaar d ≤ max B 0 * max (∫ z, G z ∂torusHaar d) 0 := by
    rw [hU, integral_chargePotential hGm hG0 hGi ε]
    have hGint : 0 ≤ ∫ z, G z ∂torusHaar d := integral_nonneg hG0
    calc η.real Set.univ * ∫ z, G z ∂torusHaar d ≤ max B 0 * ∫ z, G z ∂torusHaar d :=
          mul_le_mul_of_nonneg_right hηr hGint
      _ ≤ max B 0 * max (∫ z, G z ∂torusHaar d) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hB0
  have hG : LapLeTrig G M := lapLeTrig_of_covLap hμ
  have hD : DistLapTrig U (max B 0 * M) := by
    intro ι' _ κ c φ hφ hφ0
    have h := chargePotential_lap hGm hG0 hGi hG ε (η := η) κ c hφ hφ0
    have hI : 0 ≤ ∫ z, φ z ∂torusHaar d := integral_nonneg hφ0
    calc ∫ z, U z * trigLap κ c z ∂torusHaar d ≤ η.real Set.univ * (M * ∫ z, φ z ∂torusHaar d) :=
          h
      _ ≤ max B 0 * (M * ∫ z, φ z ∂torusHaar d) :=
          mul_le_mul_of_nonneg_right hηr (mul_nonneg hM hI)
      _ = max B 0 * M * ∫ z, φ z ∂torusHaar d := by ring
  -- the source form for `U` and its mollifications
  have hF1 : SourceForm (heatSmooth G ε) M A θ C₀ := by
    rw [heatSmooth_eq_conv G hε]
    exact sourceForm_density hGm hGi hform (Kernel.continuous_hk hε).measurable
      (fun t => (Kernel.hk_pos hε t).le) (Kernel.integral_hk hε)
  have hF2 : SourceForm U (η.real Set.univ * M) (η.real Set.univ * A) θ
      (η.real Set.univ * C₀) :=
    sourceForm_conv (measurable_heatSmooth hGm ε) (integrable_heatSmooth hGm hG0 hGi ε) hF1 η
  have hF3 : SourceForm U (max B 0 * M) (max B 0 * A) θ (max B 0 * C₀) :=
    sourceForm_mono hF2 hθ (mul_le_mul_of_nonneg_right hηr hM)
      (mul_le_mul_of_nonneg_right hηr hA) (mul_le_mul_of_nonneg_right hηr hC₀)
  have hFn : ∀ n, SourceForm (moll n U) (max B 0 * M) (max B 0 * A) θ (max B 0 * C₀) := by
    intro n
    have : (torusHaar d).IsAddHaarMeasure := by unfold torusHaar; infer_instance
    have : (torusHaar d).Regular := inferInstance
    have : (torusHaar d).IsNegInvariant := inferInstance
    rw [moll_eq_conv]
    exact sourceForm_density hUm hUi hF3 ((continuous_fejer n).measurable.comp measurable_neg)
      (fun t => fejer_nonneg n _)
      (by rw [integral_neg_eq_self (fejer n)]; exact integral_fejer n)
  -- the smooth LSI for each mollification
  have hVs : ∀ n, IsSmoothTest (fun X : Config d 1 => moll n U (X 0)) := fun n =>
    isSmoothTest_moll hUi n
  have hWn := fun n => weight_facts (V := moll n U) (measurable_of_isSmoothTest (hVs n))
    (moll_nonneg hU0 n) hq hqm hqb'
  have hW := weight_facts (V := U) (hUm.comp (measurable_pi_apply 0)) hU0 hq hqm hqb'
  have bf : BddMeas f := BddMeas.of_liftCont (liftCont_of_isSmoothTest hf)
  have bg : BddMeas (fun X => ‖labeledGradient f hf X‖) :=
    BddMeas.of_liftCont (liftCont_norm_labeledGradient hf)
  have hn : ∀ n, wEnt (fun X : Config d 1 => q (X 0) * Real.exp (-moll n U (X 0)))
      (fun X => f X ^ 2) ≤ qp' / qm * Cρ *
        ∫ X, q (X 0) * Real.exp (-moll n U (X 0)) * ‖labeledGradient f hf X‖ ^ 2
          ∂configHaar d 1 := by
    intro n
    have := isProbabilityMeasure_condRef (hWn n).1 (fun X => ((hWn n).2.1 X).le) (hWn n).2.2
    have h := condRef_lsi_of_ground (hVs n) (moll_nonneg hU0 n) hq hqm hqb' hCρ
      (ground_lsi_of_form hCH (fun f hf => hLSI f hf) hL0 hA' hθ hC' hC0 (hVs n)
        (moll_nonneg hU0 n) (by rw [integral_config_moll hUm hUi n]; exact hUint)
        (covLap_moll_le hUi hD n) (hFn n)) f hf
    rw [entropyExt_condRef_eq (hWn n).1 (fun X => ((hWn n).2.1 X).le) (hWn n).2.2 f hf,
      integral_condRef_eq (hWn n).1 (fun X => ((hWn n).2.1 X).le) (hWn n).2.2] at h
    have hR : 0 ≤ qp' / qm * Cρ *
        ((∫ X, q (X 0) * Real.exp (-moll n U (X 0)) * ‖labeledGradient f hf X‖ ^ 2
          ∂configHaar d 1) / condZ q (moll n U)) :=
      mul_nonneg hC (div_nonneg (integral_nonneg fun X =>
        mul_nonneg ((hWn n).2.1 X).le (sq_nonneg _)) (hWn n).2.2.le)
    rw [ENNReal.ofReal_le_ofReal_iff hR, ← mul_div_assoc,
      div_le_div_iff_of_pos_right (show 0 < condZ q (moll n U) from (hWn n).2.2)] at h
    exact h
  -- the limit
  have hLim : Tendsto (fun n => ∫ X, |q (X 0) * Real.exp (-moll n U (X 0)) -
      q (X 0) * Real.exp (-U (X 0))| ∂configHaar d 1) atTop (𝓝 0) := by
    have hup := (tendsto_integral_abs_moll_sub hUm hUi).const_mul qp'
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => integral_nonneg fun X => abs_nonneg _) (fun n => ?_)
    show ∫ X, |q (X 0) * Real.exp (-moll n U (X 0)) - q (X 0) * Real.exp (-U (X 0))|
        ∂configHaar d 1 ≤ qp' * ∫ x, |moll n U x - U x| ∂torusHaar d
    rw [integral_config_one (fun z => |q z * Real.exp (-moll n U z) - q z * Real.exp (-U z)|),
      ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
      (((integrable_moll hUm hUi n).sub hUi).abs.const_mul qp') (Eventually.of_forall fun z => ?_)
    show |q z * Real.exp (-moll n U z) - q z * Real.exp (-U z)| ≤ qp' * |moll n U z - U z|
    rw [← mul_sub, abs_mul, abs_of_pos (hqm.trans_le (hqb' z).1)]
    exact mul_le_mul (hqb' z).2 (abs_exp_neg_sub_le (moll_nonneg hU0 n z) (hU0 z))
      (abs_nonneg _) hqp'0.le
  have hT := tendsto_wEnt (Wn := fun n X => q (X 0) * Real.exp (-moll n U (X 0))) hW.1 hW.2.2
    (fun n => (hWn n).1) (fun n => (hWn n).2.2) hLim (bf.pow 2)
  have hT' := (tendsto_integral_mul_of_L1 (Wn := fun n X => q (X 0) * Real.exp (-moll n U (X 0)))
    hW.1 (fun n => (hWn n).1) hLim (bg.pow 2)).const_mul (qp' / qm * Cρ)
  have hlim := le_of_tendsto_of_tendsto' hT hT' hn
  have hZ : 0 < condZ q U := hW.2.2
  rw [entropyExt_condRef_eq hW.1 (fun X => (hW.2.1 X).le) hZ f hf,
    integral_condRef_eq hW.1 (fun X => (hW.2.1 X).le) hZ]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hlim hZ.le

end UniformLSI.Lib.Regular

end
