import RieszPoincare.Providers.EuclidStationary.BetaZero

/-!
# Assembly of `StationarySolutionStmt`

* `solution_of_density_eq`: if the density `ρ₀ = dμ/dx` of an absolutely continuous probability
  measure satisfies `ρ₀ = c e^{-V-β g*ρ₀}` a.e. (the log-density equation integrated,
  `pr:macroeu#log-density-fixed-point`), then the representative
  `ρ := q e^{-β g*ρ₀}/∫ q e^{-β g*ρ₀}` is a probability solution of the fixed-point equation at
  every point, with `g*ρ` a genuine integral everywhere and `μ = ρ dx`.
* `stationarySolution_beta_zero`: `StationarySolutionStmt` at `β = 0`, proved.
* `StationaryPosCore` (NOT proved; the residual at `β > 0`): the a.e. log-density identity
  `ρ₀ = c e^{-V-β g*ρ₀}` from the hypotheses of `StationarySolutionStmt` with `β > 0`
  (`pr:macroeu#desymmetrized-equation`, `#anchored-ball-poincare`, `#log-density-fixed-point`
  at `β > 0`).
* `stationarySolution_of_posCore : StationaryPosCore → StationarySolutionStmt`.
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.EuclidStationary

open RieszPoincare.EuclidMacro RieszPoincare.WholeTail RieszPoincare.EuclidMacroCore

variable {d : ℕ}

/-- **Residual at `β > 0`** (NOT proved; an explicit premise of `stationarySolution_of_posCore`,
never presented as a source node).  Same binders and hypotheses as `StationarySolutionStmt`
with `0 < β`; conclusion: the density `ρ₀ = dμ/dx` satisfies `ρ₀ = c e^{-V-β g*ρ₀}` a.e. -/
def StationaryPosCore : Prop :=
  ∀ (d : ℕ) (s b β lam Lam C₀ : ℝ) (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ),
    KernelRange d s b → 0 < β → WellSeq lam Lam C₀ Vs V →
  ∀ μ : ProbabilityMeasure (OneParticle d), (μ : Measure (OneParticle d)) ≪ volume →
    ((∃ t₀ : ℝ, s < t₀ ∧ t₀ < d ∧ pairEnergy t₀ (μ : Measure (OneParticle d)) < ⊤) ∧
      highFreqEnergy d s (μ : Measure (OneParticle d)) < ⊤) →
    (∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      FirstOrderEq s b β V v (μ : Measure (OneParticle d))) →
  ∃ c : ℝ, (fun x => ((μ : Measure (OneParticle d)).rnDeriv volume x).toReal) =ᵐ[volume]
    fun x => c * Real.exp (-V x - β *
      rieszConv s b (fun y => ((μ : Measure (OneParticle d)).rnDeriv volume y).toReal) x)

/-- **From the integrated log-density equation to a pointwise probability fixed point.** -/
theorem solution_of_density_eq {s b β lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ}
    {V : OneParticle d → ℝ} (hK : KernelRange d s b) (hβ : 0 ≤ β)
    (hW : WellSeq lam Lam C₀ Vs V) (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (c : ℝ)
    (hkey : (fun x => (μ.rnDeriv volume x).toReal) =ᵐ[volume]
      fun x => c * Real.exp (-V x - β *
        rieszConv s b (fun y => (μ.rnDeriv volume y).toReal) x)) :
    ∃ ρ : OneParticle d → ℝ, IsMacroSolution s b β V ρ ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  obtain ⟨hd, hs, hsd, hb⟩ := hK
  obtain ⟨hlam, hLam, hC₀, hVs, hH, hrad, h0, hVlim⟩ := hW
  obtain ⟨hVc, -, hlow, hup⟩ := limitWell_bounds hlam hLam hC₀ hVs hH hrad h0 hVlim
  have hd1 : 1 ≤ d := by omega
  have hs0 : 0 ≤ s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set ρ₀ : OneParticle d → ℝ := fun x => (μ.rnDeriv volume x).toReal with hρ₀def
  have hρ₀m : Measurable ρ₀ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hρ₀0 : ∀ x, 0 ≤ ρ₀ x := fun x => ENNReal.toReal_nonneg
  have hρ₀1 : ∫ x, ρ₀ x = 1 := by
    rw [Measure.integral_toReal_rnDeriv hac]
    simp
  set q := refDensity V with hqdef
  have hqm := measurable_refDensity hVc
  have hq0 := refDensity_nonneg V
  have hqi := integrable_refDensity hVc hlam hlow
  have hq1 := integral_refDensity hd1 hVc hlam hLam.le (Real.sqrt_nonneg _) hlow hup
  have hcq := fun x => rieszConv_refDensity_le hd1 hs0 hsd hb.le hVc hlam hLam.le
    (Real.sqrt_nonneg _) hlow hup x
  -- `Z_V > 0`
  set ZV := ∫ y, Real.exp (-V y) with hZVdef
  have hZV : 0 < ZV := by
    rcases (integral_nonneg fun y => (Real.exp_pos (-V y)).le :
      (0 : ℝ) ≤ ∫ y, Real.exp (-V y)).lt_or_eq with h | h
    · exact h
    · exfalso
      have : ∫ x, refDensity V x = 0 := by
        simp only [refDensity, ← h, inv_zero, zero_mul, integral_zero]
      linarith
  -- the convolution and the tilted reference density
  set u := rieszConv s b ρ₀ with hudef
  have hu0 : ∀ x, 0 ≤ u x := rieszConv_nonneg hb.le hρ₀0
  have hum : Measurable u := (measurable_rieszConv hρ₀m).measurable
  set h : OneParticle d → ℝ := fun x => q x * Real.exp (-β * u x) with hhdef
  have he1 : ∀ x, Real.exp (-β * u x) ≤ 1 := fun x => by
    rw [Real.exp_le_one_iff]; nlinarith [hu0 x]
  have hh0 : ∀ x, 0 ≤ h x := fun x => mul_nonneg (hq0 x) (Real.exp_pos _).le
  have hhq : ∀ x, h x ≤ q x := fun x => by
    have := mul_le_mul_of_nonneg_left (he1 x) (hq0 x)
    simpa [h] using this
  have hhm : Measurable h := hqm.mul ((measurable_const.mul hum).exp)
  have hhi : Integrable h := hqi.mono' hhm.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh0 x)]; exact hhq x)
  set Z := ∫ x, h x with hZdef
  -- the key identity in the form `ρ₀ = (c Z_V) h`
  have hkey' : ρ₀ =ᵐ[volume] fun x => c * ZV * h x := by
    filter_upwards [hkey] with x hx
    rw [hx]
    simp only [h, q, refDensity]
    rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]
    field_simp
    rw [← hZVdef, mul_div_assoc, div_self hZV.ne', mul_one]
  have hcZ : c * ZV * Z = 1 := by
    rw [← hρ₀1, integral_congr_ae hkey', integral_const_mul]
  have hZ : 0 < Z := by
    rcases (integral_nonneg hh0 : (0 : ℝ) ≤ Z).lt_or_eq with hz | hz
    · exact hz
    · have hz' : Z = 0 := hz.symm
      rw [hz', mul_zero] at hcZ; exact absurd hcZ zero_ne_one
  set ρ : OneParticle d → ℝ := fun x => h x / Z with hρdef
  have hρeq : ρ₀ =ᵐ[volume] ρ := by
    filter_upwards [hkey'] with x hx
    rw [hx]
    simp only [ρ]
    have : c * ZV = Z⁻¹ := by
      field_simp
      linarith
    rw [this, div_eq_inv_mul]
  have hconv : rieszConv s b ρ = u := by
    funext x
    simp only [u, rieszConv]
    refine integral_congr_ae ?_
    filter_upwards [hρeq] with y hy
    rw [hy]
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => div_nonneg (hh0 x) hZ.le
  have hρq : ∀ x, ρ x ≤ q x / Z := fun x => div_le_div_of_nonneg_right (hhq x) hZ.le
  have hρm : Measurable ρ := hhm.div_const Z
  refine ⟨ρ, ⟨hρm, hρ0, hhi.div_const Z, ?_, fun x => ?_, fun x => ?_⟩, ?_⟩
  · simp only [ρ]
    rw [integral_div, div_self hZ.ne']
  · refine ((hcq x).1.div_const Z).mono'
      (((measurable_rieszG s b).comp (measurable_const.sub measurable_id)).mul
        hρm).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have hg := rieszG_nonneg (s := s) hb.le (x - y)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg (hρ0 y)), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hρq y) hg
  · rw [hconv]
  · rw [← Measure.withDensity_rnDeriv_eq μ volume hac]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top μ volume, hρeq] with x hx hx'
    rw [← hx', ENNReal.ofReal_toReal hx.ne]

/-- **`StationarySolutionStmt` at `β = 0`** (proved): the source's `β = 0` case
(L2829–L2830, "also at `β = 0` with the interaction omitted"), where `ρ = q`. -/
theorem stationarySolution_beta_zero :
    ∀ (d : ℕ) (s b lam Lam C₀ : ℝ) (Vs : ℕ → OneParticle d → ℝ) (V : OneParticle d → ℝ),
      KernelRange d s b → WellSeq lam Lam C₀ Vs V →
    ∀ μ : ProbabilityMeasure (OneParticle d), (μ : Measure (OneParticle d)) ≪ volume →
      (∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
        FirstOrderEq s b 0 V v (μ : Measure (OneParticle d))) →
    ∃ ρ : OneParticle d → ℝ, IsMacroSolution s b 0 V ρ ∧
      (μ : Measure (OneParticle d)) = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  intro d s b lam Lam C₀ Vs V hK hW μ hac hFO
  obtain ⟨c, hc⟩ := density_eq_const_mul_exp_zero hW (μ : Measure (OneParticle d)) hac hFO
  refine solution_of_density_eq hK le_rfl hW (μ : Measure (OneParticle d)) hac c ?_
  filter_upwards [hc] with x hx
  rw [hx]
  simp

/-- **`StationarySolutionStmt` from the `β > 0` residual.** -/
theorem stationarySolution_of_posCore (hcore : StationaryPosCore) : StationarySolutionStmt := by
  intro d s b β lam Lam C₀ Vs V hK hβ hW μ hac hen hFO
  rcases hβ.lt_or_eq with hβ' | hβ'
  · obtain ⟨c, hc⟩ := hcore d s b β lam Lam C₀ Vs V hK hβ' hW μ hac (hen hβ') hFO
    exact solution_of_density_eq hK hβ hW (μ : Measure (OneParticle d)) hac c hc
  · subst hβ'
    exact stationarySolution_beta_zero d s b lam Lam C₀ Vs V hK hW μ hac hFO

end RieszPoincare.EuclidStationary
