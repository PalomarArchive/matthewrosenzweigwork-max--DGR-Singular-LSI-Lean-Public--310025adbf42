import RieszPoincare.Providers.MarkLog.ZeroCore
import RieszPoincare.Providers.MarkLog.LipRep

set_option autoImplicit false

/-!
# `MarkedLogDensityStep` (R1 form): proved (sub-lane 4d and assembly)

Source: §4.6 L3550–L3557 (with L3542–L3549 at `β = 0`).
* `expForm_of_weakGrad`: if `ρ > 0` a.e. and `θ = log ρ + V + βU ∈ L¹_loc` has weak gradient
  the mark `F`, `‖F‖ ≤ L`, then `ρ = c e^{−(V − Ψ) − βU}` a.e. with `Ψ` `L`-Lipschitz,
  `Ψ(0) = 0` (Lipschitz representative `LipRep.lean`, normalised at `0`).
* `markedLogDensity_prob`: probability `μ`; `β > 0` by `markedLogPos_prob` (4a), `β = 0` by
  `markedLogZero` (4b).
* `markedLogDensityStep : MarkedLogDensityStep`: `μ = 0` is trivial (`c = 0`, `Ψ = 0`); otherwise
  `ν = μ/m`, `m = μ(ℝ^d)`, with coupling `mβ` (the pair term is quadratic in `μ`), and
  `ρ_μ = m ρ_ν`, `g*ρ_μ = m g*ρ_ν` (pointwise, Bochner integral linear).
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.MarkLog

open RieszPoincare.EuclidMacro RieszPoincare.EuclidMacroCore RieszPoincare.EuclidPosCore
  RieszPoincare.Providers.PLimLog RieszPoincare.Providers.PFixedScale

variable {d : ℕ}

/-- **Exponential form from the weak log equation.** -/
theorem expForm_of_weakGrad {ρ V U : OneParticle d → ℝ} {β L : ℝ}
    {Fm : OneParticle d → OneParticle d} (hFmL : ∀ x, ‖Fm x‖ ≤ L)
    (hpos : ∀ᵐ x ∂volume, 0 < ρ x)
    (hLI : LocallyIntegrable (fun x => Real.log (ρ x) + V x + β * U x) volume)
    (hW : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ w : OneParticle d,
      ∫ x, fderiv ℝ ψ x w * (Real.log (ρ x) + V x + β * U x) = -∫ x, ψ x * ⟪Fm x, w⟫) :
    ∃ (c : ℝ) (Ψ : OneParticle d → ℝ), LipschitzWith (Real.toNNReal L) Ψ ∧ Ψ 0 = 0 ∧
      ρ =ᵐ[volume] fun x => c * Real.exp (-pertWell V Ψ x - β * U x) := by
  obtain ⟨Ψ₀, hΨ₀, hae⟩ := exists_lipschitzWith_ae_eq_of_weakGrad hLI hFmL hW
  refine ⟨Real.exp (Ψ₀ 0), fun x => Ψ₀ x - Ψ₀ 0, ?_, sub_self _, ?_⟩
  · simpa using hΨ₀.sub (LipschitzWith.const (Ψ₀ 0))
  · filter_upwards [hae, hpos] with x hx hx'
    have hx2 : Real.log (ρ x) + V x + β * U x = Ψ₀ x := hx
    rw [← Real.exp_add, ← Real.exp_log hx']
    congr 1
    show Real.log (ρ x) = Ψ₀ 0 + (-(V x - (Ψ₀ x - Ψ₀ 0)) - β * U x)
    linarith

/-- `MarkedLogDensityStep` for a probability measure (distinct helper name). -/
theorem markedLogDensity_prob {s b β L : ℝ} {V : OneParticle d → ℝ} (hK : KernelRange d s b)
    (hβ : 0 ≤ β) (hW : WeakWell V) (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ]
    (hac : 0 < β → μ ≪ volume)
    (hreg : 0 < β → (∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ μ < ⊤) ∧
      highFreqEnergy d s μ < ⊤)
    {Fm : OneParticle d → OneParticle d} (hFmm : Measurable Fm) (hFmL : ∀ x, ‖Fm x‖ ≤ L)
    (hFO : ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      MarkedFirstOrderEq s b β V Fm v μ) :
    μ ≪ volume ∧ ∃ (c : ℝ) (Ψ : OneParticle d → ℝ), LipschitzWith (Real.toNNReal L) Ψ ∧
      Ψ 0 = 0 ∧ dens μ =ᵐ[volume]
        fun x => c * Real.exp (-pertWell V Ψ x - β * rieszConv s b (dens μ) x) := by
  rcases hβ.lt_or_eq with hβp | hβ0
  · obtain ⟨hpos, hLI, hWk⟩ := markedLogPos_prob hK hβp hW μ (hac hβp) (hreg hβp).1
      (hreg hβp).2 hFmm hFmL hFO
    exact ⟨hac hβp, expForm_of_weakGrad hFmL hpos hLI hWk⟩
  · subst hβ0
    obtain ⟨hac', hpos, hLI, hWk⟩ := markedLogZero hW μ (IsProbabilityMeasure.ne_zero μ)
      hFmm hFmL hFO
    refine ⟨hac', expForm_of_weakGrad (U := rieszConv s b (dens μ)) hFmL hpos ?_ ?_⟩
    · simpa only [zero_mul, add_zero] using hLI
    · intro ψ hψ hψs w
      simpa only [zero_mul, add_zero] using hWk ψ hψ hψs w

/-- **`MarkedLogDensityStep`** (R1 form; source L3542–L3557). -/
theorem markedLogDensityStep : MarkedLogDensityStep := by
  intro d s b β L V hK hβ hW μ hfin hac hreg F hFm hFL hFO
  have := hfin
  by_cases hμ0 : μ = 0
  · subst hμ0
    refine ⟨Measure.AbsolutelyContinuous.zero _, 0, fun _ => 0,
      (LipschitzWith.const 0).weaken zero_le, rfl, ?_⟩
    filter_upwards [Measure.rnDeriv_zero (volume : Measure (OneParticle d))] with x hx
    rw [hx]
    simp
  set m : ℝ≥0∞ := μ univ with hm
  have hm0 : m ≠ 0 := fun h => hμ0 (Measure.measure_univ_eq_zero.1 h)
  have hmt : m ≠ ⊤ := measure_ne_top μ univ
  set ν : Measure (OneParticle d) := m⁻¹ • μ with hν
  have : IsProbabilityMeasure ν :=
    ⟨by rw [hν, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hm0 hmt]⟩
  have hμν : μ = m • ν := by
    rw [hν, smul_smul, ENNReal.mul_inv_cancel hm0 hmt, one_smul]
  set r : ℝ := m.toReal with hr
  have hr0 : 0 < r := ENNReal.toReal_pos hm0 hmt
  have hrinv : (m⁻¹).toReal = r⁻¹ := ENNReal.toReal_inv m
  have hmi : m⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hm0
  -- scaling of the integrals
  have hint : ∀ f : OneParticle d → ℝ, ∫ x, f x ∂ν = r⁻¹ * ∫ x, f x ∂μ := fun f => by
    rw [hν, integral_smul_measure, hrinv, smul_eq_mul]
  have hint2 : ∀ g : OneParticle d × OneParticle d → ℝ,
      ∫ p, g p ∂(ν.prod ν) = r⁻¹ * (r⁻¹ * ∫ p, g p ∂(μ.prod μ)) := fun g => by
    rw [hν, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, integral_smul_measure,
      ENNReal.toReal_mul, hrinv, smul_eq_mul]
    ring
  have hβpos : 0 < r * β → 0 < β := fun h => pos_of_mul_pos_right h hr0.le
  -- hypotheses for `ν` with coupling `r β`
  have hνac : 0 < r * β → ν ≪ volume := fun h => (hac (hβpos h)).smul_left m⁻¹
  have hνreg : 0 < r * β → (∃ t₁ : ℝ, s < t₁ ∧ t₁ < d ∧ pairEnergy t₁ ν < ⊤) ∧
      highFreqEnergy d s ν < ⊤ := by
    intro h
    obtain ⟨⟨t₁, h1, h2, h3⟩, h4⟩ := hreg (hβpos h)
    refine ⟨⟨t₁, h1, h2, ?_⟩, ?_⟩
    · unfold pairEnergy at h3 ⊢
      rw [hν]
      simp only [lintegral_smul_measure, smul_eq_mul]
      rw [lintegral_const_mul' _ _ hmi]
      exact ENNReal.mul_lt_top hmi.lt_top (ENNReal.mul_lt_top hmi.lt_top h3)
    · have hchar : ∀ ℓ : OneParticle d, ‖charFun ν ℓ‖ = r⁻¹ * ‖charFun μ ℓ‖ := by
        intro ℓ
        have e : charFun ν ℓ = (m⁻¹).toReal • charFun μ ℓ := by
          rw [hν]; exact integral_smul_measure _ _
        rw [e, norm_smul, hrinv, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr0)]
      have e2 : highFreqEnergy d s ν = ENNReal.ofReal (r⁻¹ ^ 2) * highFreqEnergy d s μ := by
        unfold highFreqEnergy
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ℓ => ?_
        rw [hchar ℓ, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        ring
      rw [e2]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h4
  have hνFO : ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      MarkedFirstOrderEq s b (r * β) V F v ν := by
    intro v hv hvs
    have h := hFO v hv hvs
    unfold MarkedFirstOrderEq at h ⊢
    rw [hint, hint2, h]
    field_simp
  obtain ⟨hνac', c, Ψ, hΨ, hΨ0, heq⟩ := markedLogDensity_prob hK (by positivity) hW ν hνac
    hνreg hFm hFL hνFO
  -- back to `μ`
  have hμac : μ ≪ volume := by
    have := hνac'.smul_left m
    rwa [← hμν] at this
  have hd : μ.rnDeriv volume =ᵐ[volume] m • ν.rnDeriv volume := by
    have := Measure.rnDeriv_smul_left_of_ne_top ν volume hmt
    rwa [← hμν] at this
  have hdr : ∀ᵐ x ∂volume, dens μ x = r * dens ν x := by
    filter_upwards [hd] with x hx
    simp only [dens]
    rw [hx, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  have hconv : ∀ x, rieszConv s b (dens μ) x = r * rieszConv s b (dens ν) x := by
    intro x
    unfold rieszConv
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hdr] with y hy
    rw [hy]
    ring
  refine ⟨hμac, r * c, Ψ, hΨ, hΨ0, ?_⟩
  show dens μ =ᵐ[volume]
    fun x => r * c * Real.exp (-pertWell V Ψ x - β * rieszConv s b (dens μ) x)
  filter_upwards [hdr, heq] with x hx hx'
  have e : β * (r * rieszConv s b (dens ν) x) = r * β * rieszConv s b (dens ν) x := by ring
  rw [hx, hx', hconv x, e]
  ring

end RieszPoincare.Providers.MarkLog
