import RieszPoincare.Providers.EuclidPosCore.Main
import RieszPoincare.Providers.PLimLog.Steps

set_option autoImplicit false

/-!
# The marked log-density equation at `β > 0` (sub-lane 4a)

Source: §4.6 L3550–L3557 (re-running `pr:macroeu` L2824–L2857 with the well `V − b`, mark
`F_b`).  For a probability measure `μ ≪ dx` with the lane-(b) regularity, the marked first-order
equation gives `ρ = dμ/dx > 0` a.e. and `θ = log ρ + V + β g*ρ ∈ L¹_loc` with weak gradient the
mark `F_b`.

**Copy-adaptation record.** `markedLogPos_prob` is copy-adapted from
`RieszPoincare.EuclidPosCore.posCore_of_steps`, file

`67f098aa850c474c1af9c35e0ea5b88914afd1f85f181a93b4712b2c3a5fba31`).  Substitutions:
* the step Props are not premises: the proved `plancherelStep`, `forceStep`, `logDensityStep` are
  applied directly (imported, not copied);
* `StationaryPosCore` data (`ProbabilityMeasure`, `WellSeq`, `FirstOrderEq`) ↦ a probability
  `μ : Measure`, `WeakWell V` (conjunct 2 replaces `limitWell_fderiv_le`/`hDVR` with the
  constant `KV R`, conjunct 3 replaces `wellWeakStep`, conjunct 1 replaces
  `limitWell_continuous`) and `MarkedFirstOrderEq` with the mark `Fm`, `‖Fm‖ ≤ L`;
* the field `G = −∇V − βF` ↦ `G = −∇V − βF + Fm` (`hGinner`, `hGL2` gain the bounded `Fm`
  term; `hint` gains the two `Fm` integrability facts; `hweakρ`, `e3`, `e2` gain the `Fm` term);
* the final `ae_eq_const_of_weakFDeriv_eq_zero` step is removed: the conclusion stops at
  "`θ ∈ L¹_loc` with weak gradient `Fm`" (the constant step is replaced by the Lipschitz
  representative, `LipRep.lean`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.MarkLog

open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidPosCore
  RieszPoincare.EuclidStationary RieszPoincare.Providers.PLimLog

variable {d : ℕ}

/-- The test field `ψ • w`. -/
lemma contDiff_smul_const {ψ : OneParticle d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (w : OneParticle d) :
    ContDiff ℝ ∞ (fun y => ψ y • w) := hψ.smul contDiff_const

lemma hasCompactSupport_smul_const {ψ : OneParticle d → ℝ} (hψs : HasCompactSupport ψ)
    (w : OneParticle d) : HasCompactSupport (fun y => ψ y • w) := by
  change HasCompactSupport (ψ • fun _ : OneParticle d => w)
  exact hψs.smul_right

/-- The integrand of `MarkedFirstOrderEq` on the field `ψ • w`. -/
lemma marked_integrand_smul {ψ : OneParticle d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (V : OneParticle d → ℝ)
    (Fm : OneParticle d → OneParticle d) (w x : OneParticle d) :
    divergence (fun y => ψ y • w) x - ⟪ψ x • w, gradient V x - Fm x⟫ =
      fderiv ℝ ψ x w - ψ x * fderiv ℝ V x w + ψ x * ⟪Fm x, w⟫ := by
  rw [divergence_smul_const (hψ.differentiable (by simp)), real_inner_smul_left, inner_sub_right,
    fderiv_apply_eq_inner_gradient V x w, real_inner_comm w (gradient V x),
    real_inner_comm w (Fm x)]
  ring

/-- **Marked log density at `β > 0`** (probability `μ`; copy-adapted from
`EuclidPosCore.posCore_of_steps`, see the module docstring). -/
theorem markedLogPos_prob {s b β L : ℝ} {V : OneParticle d → ℝ} (hK : KernelRange d s b)
    (hβ : 0 < β) (hW : WeakWell V) (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hpe : ∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ μ < ⊤)
    (hhf : highFreqEnergy d s μ < ⊤) {Fm : OneParticle d → OneParticle d}
    (hFmm : Measurable Fm) (hFmL : ∀ x, ‖Fm x‖ ≤ L)
    (hFO : ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      MarkedFirstOrderEq s b β V Fm v μ) :
    (∀ᵐ x ∂volume, 0 < dens μ x) ∧
    LocallyIntegrable (fun x => Real.log (dens μ x) + V x + β * rieszConv s b (dens μ) x)
      volume ∧
    ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ w : OneParticle d,
      ∫ x, fderiv ℝ ψ x w * (Real.log (dens μ x) + V x + β * rieszConv s b (dens μ) x) =
        -∫ x, ψ x * ⟪Fm x, w⟫ := by
  have hK' := hK
  obtain ⟨hd, hs, hsd, hb⟩ := hK'
  have hd1 : 1 ≤ d := by omega
  set ρ : OneParticle d → ℝ := dens μ with hρdef
  have hρm : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => ENNReal.toReal_nonneg
  have hρi : Integrable ρ := Measure.integrable_toReal_rnDeriv
  have hρ1 : ∫ x, ρ x = 1 := by
    simp only [ρ, dens]
    rw [Measure.integral_toReal_rnDeriv hac]
    simp
  obtain ⟨hL2, hTr⟩ := plancherelStep d s hd hs hsd μ inferInstance hac hhf
  obtain ⟨F, hFm, hFL2, hUloc, hUweak, hDesym⟩ :=
    forceStep d s b hK μ inferInstance hac hpe hL2 hTr
  -- the well
  obtain ⟨hVc, hVK, hVW⟩ := hW
  choose KV hKV using hVK
  set KV' : ℝ → ℝ := fun R => max (KV R) 0 with hKV'
  have hKV0 : ∀ R, 0 ≤ KV' R := fun R => le_max_right _ _
  have hDVR : ∀ (R : ℝ) (x : OneParticle d), x ∈ ball (0 : OneParticle d) R →
      ‖fderiv ℝ V x‖ ≤ KV' R := by
    intro R x hx
    rw [mem_ball_zero_iff] at hx
    exact (hKV R x hx.le).trans (le_max_left _ _)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hFmL 0)
  have hgradm : Measurable (gradient V) :=
    (InnerProductSpace.toDual ℝ (OneParticle d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ V)
  -- the total field `G = −∇V − β F + Fm`
  set G : OneParticle d → OneParticle d := fun x => -(gradient V x) - β • F x + Fm x with hGdef
  have hGm : AEStronglyMeasurable G volume :=
    ((hgradm.aestronglyMeasurable.neg).sub (hFm.const_smul β)).add hFmm.aestronglyMeasurable
  have hGinner : ∀ x w, ⟪G x, w⟫ = -(fderiv ℝ V x w) - β * ⟪F x, w⟫ + ⟪Fm x, w⟫ := by
    intro x w
    simp only [G, inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left,
      fderiv_apply_eq_inner_gradient V x w]
  have hGL2 : ∀ R : ℝ, ∫⁻ x in ball 0 R, ENNReal.ofReal (‖G x‖ ^ 2) < ⊤ := by
    intro R
    refine setLIntegral_ball_lt_top (c := ENNReal.ofReal (2 * (KV' R + L) ^ 2))
      (c' := ENNReal.ofReal (2 * β ^ 2)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (fun x hx => ?_) (hFL2 R)
    have hgr : ‖gradient V x‖ ≤ KV' R := by
      rw [← norm_fderiv_eq_norm_gradient]; exact hDVR R x hx
    have hnG : ‖G x‖ ≤ (KV' R + L) + β * ‖F x‖ := by
      calc ‖G x‖ ≤ ‖-(gradient V x) - β • F x‖ + ‖Fm x‖ := norm_add_le _ _
        _ ≤ (‖-(gradient V x)‖ + ‖β • F x‖) + ‖Fm x‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖gradient V x‖ + β * ‖F x‖ + ‖Fm x‖ := by
            rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ.le]
        _ ≤ _ := by linarith [hFmL x]
    have hsq : ‖G x‖ ^ 2 ≤ 2 * (KV' R + L) ^ 2 + 2 * β ^ 2 * ‖F x‖ ^ 2 := by
      have h0 : 0 ≤ ‖G x‖ := norm_nonneg _
      nlinarith [sq_nonneg ((KV' R + L) - β * ‖F x‖), mul_self_le_mul_self h0 hnG]
    refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
    refine (ENNReal.ofReal_add_le).trans ?_
    rw [ENNReal.ofReal_mul (p := 2 * β ^ 2) (by positivity)]
  -- integrability facts for a test function
  have hFw : ∀ w : OneParticle d, AEStronglyMeasurable (fun x => ⟪F x, w⟫) volume :=
    fun w => hFm.inner aestronglyMeasurable_const
  have hFmw : ∀ w : OneParticle d, AEStronglyMeasurable (fun x => ⟪Fm x, w⟫) volume :=
    fun w => hFmm.aestronglyMeasurable.inner aestronglyMeasurable_const
  have hFmwb : ∀ (w x : OneParticle d), ‖⟪Fm x, w⟫‖ ≤ L * ‖w‖ := fun w x => by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hFmL x) (norm_nonneg _))
  have hFwL2 : ∀ (w : OneParticle d) (R : ℝ),
      ∫⁻ x in ball 0 R, ENNReal.ofReal (⟪F x, w⟫ ^ 2) < ⊤ := by
    intro w R
    refine setLIntegral_ball_lt_top (c := 0) (c' := ENNReal.ofReal (‖w‖ ^ 2))
      ENNReal.zero_ne_top ENNReal.ofReal_ne_top (fun x _ => ?_) (hFL2 R)
    rw [zero_add, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := abs_real_inner_le_norm (F x) w
    calc ⟪F x, w⟫ ^ 2 = |⟪F x, w⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖F x‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = ‖w‖ ^ 2 * ‖F x‖ ^ 2 := by ring
  have hDVm : ∀ w : OneParticle d, Measurable fun x => fderiv ℝ V x w :=
    fun w => measurable_fderiv_apply_const ℝ V w
  have hint : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ w : OneParticle d,
      Integrable (fun x => ψ x * fderiv ℝ V x w) ∧ Integrable (fun x => ψ x * ⟪F x, w⟫) ∧
      Integrable (fun x => ρ x * (ψ x * fderiv ℝ V x w)) ∧
      Integrable (fun x => ρ x * (ψ x * ⟪F x, w⟫)) ∧
      Integrable (fun x => ψ x * ⟪Fm x, w⟫) ∧
      Integrable (fun x => ρ x * (ψ x * ⟪Fm x, w⟫)) := by
    intro ψ hψ hψs w
    obtain ⟨R, hRpos, hR⟩ := exists_ball_of_hasCompactSupport hψs
    obtain ⟨Mψ, hMψ⟩ := hψ.continuous.bounded_above_of_compact_support hψs
    have hψm : Measurable ψ := hψ.continuous.measurable
    have hM0 : 0 ≤ Mψ := (norm_nonneg _).trans (hMψ 0)
    have hb1 : ∀ x, ‖ψ x * fderiv ℝ V x w‖ ≤ Mψ * (KV' R * ‖w‖) := by
      intro x
      by_cases hx : x ∈ ball (0 : OneParticle d) R
      · rw [norm_mul]
        refine mul_le_mul (hMψ x) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hMψ x))
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (hDVR R x hx) (norm_nonneg _)
      · rw [hR x hx, zero_mul, norm_zero]
        exact mul_nonneg hM0 (mul_nonneg (hKV0 R) (norm_nonneg _))
    have hψDVi : Integrable (fun x => ψ x * fderiv ℝ V x w) := by
      refine integrable_mul_of_L2loc hψm.aestronglyMeasurable (hDVm w).aestronglyMeasurable
        (M := Mψ) (fun x => by rw [← Real.norm_eq_abs]; exact hMψ x) hR ?_
      refine setLIntegral_ball_lt_top (c := ENNReal.ofReal ((KV' R * ‖w‖) ^ 2)) (c' := 0)
        (g := fun _ => 0) ENNReal.ofReal_ne_top ENNReal.zero_ne_top (fun x hx => ?_) (by simp)
      rw [zero_mul, add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |fderiv ℝ V x w| ≤ KV' R * ‖w‖ := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hDVR R x hx) (norm_nonneg _))
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have iψF : Integrable fun x => ψ x * ⟪F x, w⟫ :=
      integrable_mul_of_L2loc hψm.aestronglyMeasurable (hFw w) (M := Mψ)
        (fun x => by rw [← Real.norm_eq_abs]; exact hMψ x) hR (hFwL2 w R)
    have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψs
    have iψFm : Integrable fun x => ψ x * ⟪Fm x, w⟫ :=
      hψi.mul_bdd (hFmw w) (ae_of_all _ (hFmwb w))
    have hbm : ∀ x, ‖ψ x * ⟪Fm x, w⟫‖ ≤ Mψ * (L * ‖w‖) := fun x => by
      rw [norm_mul]
      exact mul_le_mul (hMψ x) (hFmwb w x) (norm_nonneg _) hM0
    refine ⟨hψDVi, iψF, hρi.mul_bdd (hψDVi.aestronglyMeasurable) (ae_of_all _ hb1), ?_, iψFm,
      hρi.mul_bdd iψFm.aestronglyMeasurable (ae_of_all _ hbm)⟩
    -- `|ρ ψ ⟪F,w⟫| ≤ M (ρ² + 1_B ⟪F,w⟫²)`
    refine integrable_of_abs_le (hρm.aestronglyMeasurable.mul iψF.aestronglyMeasurable)
      (g := fun x => Mψ * (ρ x ^ 2 + (ball (0 : OneParticle d) R).indicator
        (fun x => ⟪F x, w⟫ ^ 2) x)) (ae_of_all _ fun x => ?_) ?_
    · by_cases hx : x ∈ ball (0 : OneParticle d) R
      · rw [indicator_of_mem hx, abs_mul, abs_mul, abs_of_nonneg (hρ0 x)]
        have hψx : |ψ x| ≤ Mψ := by rw [← Real.norm_eq_abs]; exact hMψ x
        calc ρ x * (|ψ x| * |⟪F x, w⟫|) ≤ ρ x * (Mψ * |⟪F x, w⟫|) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hψx (abs_nonneg _)) (hρ0 x)
          _ = Mψ * (ρ x * |⟪F x, w⟫|) := by ring
          _ ≤ Mψ * (ρ x ^ 2 + ⟪F x, w⟫ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hM0
              nlinarith [sq_abs ⟪F x, w⟫, sq_nonneg (ρ x - |⟪F x, w⟫|), abs_nonneg ⟪F x, w⟫,
                hρ0 x]
      · rw [hR x hx, zero_mul, mul_zero, abs_zero, indicator_of_notMem hx, add_zero]
        exact mul_nonneg hM0 (sq_nonneg _)
    · calc ∫⁻ x, ENNReal.ofReal (Mψ * (ρ x ^ 2 + (ball (0 : OneParticle d) R).indicator
            (fun x => ⟪F x, w⟫ ^ 2) x))
          ≤ ∫⁻ x, ENNReal.ofReal Mψ * (ENNReal.ofReal (ρ x ^ 2) +
              (ball (0 : OneParticle d) R).indicator
                (fun x => ENNReal.ofReal (⟪F x, w⟫ ^ 2)) x) := by
            refine lintegral_mono fun x => ?_
            rw [ENNReal.ofReal_mul hM0]
            refine mul_le_mul' le_rfl ((ENNReal.ofReal_add_le).trans (le_of_eq ?_))
            congr 1
            by_cases hx : x ∈ ball (0 : OneParticle d) R
            · simp [indicator_of_mem hx]
            · simp [indicator_of_notMem hx]
        _ = ENNReal.ofReal Mψ * ((∫⁻ x, ENNReal.ofReal (ρ x ^ 2)) +
              ∫⁻ x in ball 0 R, ENNReal.ofReal (⟪F x, w⟫ ^ 2)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_left (by fun_prop), lintegral_indicator measurableSet_ball]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.add_lt_top.2 ⟨hL2, hFwL2 w R⟩)
  -- the weak equation for `ρ`
  have hweakρ : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ w : OneParticle d, ∫ x, fderiv ℝ ψ x w * ρ x = -∫ x, ψ x * (ρ x * ⟪G x, w⟫) := by
    intro ψ hψ hψs w
    obtain ⟨-, -, i2, i3, -, i5⟩ := hint ψ hψ hψs w
    have hv := contDiff_smul_const hψ w
    have hvs := hasCompactSupport_smul_const hψs w
    have hFOv := hFO _ hv hvs
    unfold MarkedFirstOrderEq at hFOv
    rw [hDesym _ hv hvs] at hFOv
    have hl : ∫ x, (divergence (fun y => ψ y • w) x - ⟪ψ x • w, gradient V x - Fm x⟫) ∂μ =
        ∫ x, ρ x * (fderiv ℝ ψ x w - ψ x * fderiv ℝ V x w + ψ x * ⟪Fm x, w⟫) := by
      simp only [ρ, dens]
      rw [integral_toReal_rnDeriv_mul hac]
      congr 1
      ext x
      rw [marked_integrand_smul hψ V Fm w x]
    rw [hl] at hFOv
    have hdψc : Continuous fun x => fderiv ℝ ψ x w :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨Md, hMd⟩ := hdψc.bounded_above_of_compact_support
      ((hψs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : OneParticle d →L[ℝ] ℝ => L w) (by simp))
    have i1 : Integrable fun x => ρ x * fderiv ℝ ψ x w :=
      hρi.mul_bdd hdψc.aestronglyMeasurable (ae_of_all _ hMd)
    have e1 : ∫ x, ρ x * (fderiv ℝ ψ x w - ψ x * fderiv ℝ V x w + ψ x * ⟪Fm x, w⟫) =
        (∫ x, ρ x * fderiv ℝ ψ x w) - (∫ x, ρ x * (ψ x * fderiv ℝ V x w)) +
          ∫ x, ρ x * (ψ x * ⟪Fm x, w⟫) := by
      have i12 : Integrable fun x => ρ x * fderiv ℝ ψ x w - ρ x * (ψ x * fderiv ℝ V x w) :=
        i1.sub i2
      rw [← integral_sub i1 i2, ← integral_add i12 i5]; congr 1; ext x; ring
    have e2 : ∫ x, dens μ x * ⟪ψ x • w, F x⟫ = ∫ x, ρ x * (ψ x * ⟪F x, w⟫) := by
      congr 1; ext x; rw [real_inner_smul_left, real_inner_comm]
    have e3 : ∫ x, ψ x * (ρ x * ⟪G x, w⟫) =
        -(∫ x, ρ x * (ψ x * fderiv ℝ V x w)) - β * (∫ x, ρ x * (ψ x * ⟪F x, w⟫)) +
          ∫ x, ρ x * (ψ x * ⟪Fm x, w⟫) := by
      have : ∫ x, ψ x * (ρ x * ⟪G x, w⟫) = ∫ x, (-(ρ x * (ψ x * fderiv ℝ V x w)) -
          β * (ρ x * (ψ x * ⟪F x, w⟫)) + ρ x * (ψ x * ⟪Fm x, w⟫)) := by
        congr 1; ext x; rw [hGinner]; ring
      have i2' : Integrable fun x => -(ρ x * (ψ x * fderiv ℝ V x w)) := i2.neg
      have i23 : Integrable fun x => -(ρ x * (ψ x * fderiv ℝ V x w)) -
          β * (ρ x * (ψ x * ⟪F x, w⟫)) := i2'.sub (i3.const_mul β)
      rw [this, integral_add i23 i5, integral_sub i2' (i3.const_mul β),
        integral_neg, integral_const_mul]
    have e4 : ∫ x, fderiv ℝ ψ x w * ρ x = ∫ x, ρ x * fderiv ℝ ψ x w := by
      congr 1; ext x; ring
    rw [e1, e2] at hFOv
    rw [e3, e4]
    linarith
  -- the log density
  obtain ⟨hpos, hlogLI, hlogW⟩ := logDensityStep d hd1 ρ G hρm hρ0 hρi hL2
    (by rw [hρ1]; norm_num) hGm hGL2 hweakρ
  set θ : OneParticle d → ℝ := fun x => Real.log (ρ x) + V x + β * rieszConv s b ρ x with hθ
  have hUβ : LocallyIntegrable (fun x => β * rieszConv s b ρ x) volume := hUloc.smul β
  have hθLI : LocallyIntegrable θ volume := (hlogLI.add hVc.locallyIntegrable).add hUβ
  refine ⟨hpos, hθLI, ?_⟩
  intro ψ hψ hψs w
  obtain ⟨j1, j2, -, -, j5, -⟩ := hint ψ hψ hψs w
  have hdψc : Continuous fun x => fderiv ℝ ψ x w :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψs : HasCompactSupport fun x => fderiv ℝ ψ x w :=
    (hψs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : OneParticle d →L[ℝ] ℝ => L w) (by simp)
  have iL : Integrable fun x => fderiv ℝ ψ x w * Real.log (ρ x) :=
    hlogLI.integrable_smul_left_of_hasCompactSupport hdψc hdψs
  have iV : Integrable fun x => fderiv ℝ ψ x w * V x :=
    hVc.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hdψc hdψs
  have iU : Integrable fun x => fderiv ℝ ψ x w * (β * rieszConv s b ρ x) :=
    hUβ.integrable_smul_left_of_hasCompactSupport hdψc hdψs
  have e1 : ∫ x, fderiv ℝ ψ x w * θ x = (∫ x, fderiv ℝ ψ x w * Real.log (ρ x)) +
      (∫ x, fderiv ℝ ψ x w * V x) + β * ∫ x, fderiv ℝ ψ x w * rieszConv s b ρ x := by
    have h1 : ∫ x, fderiv ℝ ψ x w * θ x = ∫ x, ((fderiv ℝ ψ x w * Real.log (ρ x) +
        fderiv ℝ ψ x w * V x) + β * (fderiv ℝ ψ x w * rieszConv s b ρ x)) := by
      congr 1; ext x; simp only [θ]; ring
    have iU' : Integrable fun x => β * (fderiv ℝ ψ x w * rieszConv s b ρ x) :=
      iU.congr (ae_of_all _ fun x => by simp only; ring)
    have iLV : Integrable fun x => fderiv ℝ ψ x w * Real.log (ρ x) +
        fderiv ℝ ψ x w * V x := iL.add iV
    rw [h1, integral_add iLV iU', integral_add iL iV, integral_const_mul]
  have e2 : ∫ x, ψ x * ⟪G x, w⟫ =
      -(∫ x, ψ x * fderiv ℝ V x w) - β * (∫ x, ψ x * ⟪F x, w⟫) + ∫ x, ψ x * ⟪Fm x, w⟫ := by
    have : ∫ x, ψ x * ⟪G x, w⟫ = ∫ x, (-(ψ x * fderiv ℝ V x w) -
        β * (ψ x * ⟪F x, w⟫) + ψ x * ⟪Fm x, w⟫) := by
      congr 1; ext x; rw [hGinner]; ring
    have j1' : Integrable fun x => -(ψ x * fderiv ℝ V x w) := j1.neg
    have j12 : Integrable fun x => -(ψ x * fderiv ℝ V x w) - β * (ψ x * ⟪F x, w⟫) :=
      j1'.sub (j2.const_mul β)
    rw [this, integral_add j12 j5, integral_sub j1' (j2.const_mul β),
      integral_neg, integral_const_mul]
  change ∫ x, fderiv ℝ ψ x w * θ x = _
  rw [e1, hlogW ψ hψ hψs w, hVW ψ hψ hψs w, hUweak ψ hψ hψs w, e2]
  ring

end RieszPoincare.Providers.MarkLog
