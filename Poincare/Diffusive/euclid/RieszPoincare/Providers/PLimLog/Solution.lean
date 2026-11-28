import RieszPoincare.Providers.PLimLog.Steps
import RieszPoincare.Providers.PFixedScale.DensityBound
import RieszPoincare.Providers.EuclidStationary.Assembly

set_option autoImplicit false

/-!
# The pointwise representative for the perturbed well (L3555–L3562)

* `solution_of_density_eq_gen`: if the density `ρ₀ = dμ/dx` of an absolutely continuous
  probability measure satisfies `ρ₀ = c e^{-V-β g*ρ₀}` a.e. for a continuous well `V` with
  `λ|y|²/2 − K|y| ≤ V(y) ≤ G|y| + Λ|y|²/2`, then `ρ := q e^{-β g*ρ₀}/∫ q e^{-β g*ρ₀}` is a
  probability solution of the fixed-point equation at every point, and `μ = ρ dx`.
* `solution_of_density_eq_pert`: the same for `V = V₀ − Ψ`, `V₀` a `WellSeq` limit and `Ψ`
  `L`-Lipschitz with `Ψ(0) = 0` (constants `K = C₀+Λ+L`, `G = √(2Λ·wellA1)+L`, as in the audited
  `PFixedScale.pUniformDensityBound`).

Provenance (copy-adapt, same root): the body of `solution_of_density_eq_gen` is the body of
`RieszPoincare.EuclidStationary.solution_of_density_eq`, file
`RieszPoincare/Providers/EuclidStationary/Assembly.lean`, sha256
`75ab2657f92d175b9503144493d7b13dce5d74425f8e48f691637fce67d37e94`, copied by script.
Substitutions: the premise `hW : WellSeq lam Lam C₀ Vs V` (and its destructuring through
`limitWell_bounds`) is replaced by the premises `hVc`, `hlow` (constant `K` for `C₀ + Lam`) and
`hup` (constant `G`, with `hG : 0 ≤ G`, for `√(2Λ·wellA1)`); the two `(Real.sqrt_nonneg _)`
arguments become `hG`.  Nothing else changed.
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RieszPoincare.Providers.PLimLog

open RieszPoincare.EuclidMacro RieszPoincare.WholeTail RieszPoincare.EuclidMacroCore
open RieszPoincare.Providers.PFixedScale

variable {d : ℕ}

/-- **From the integrated log-density equation to a pointwise probability fixed point**, for a
continuous well with two-sided quadratic bounds. -/
theorem solution_of_density_eq_gen {s b β lam Lam K G : ℝ} {V : OneParticle d → ℝ}
    (hK : KernelRange d s b) (hβ : 0 ≤ β) (hlam : 0 < lam) (hLam : 0 < Lam) (hG : 0 ≤ G)
    (hVc : Continuous V) (hlow : ∀ y, lam / 2 * ‖y‖ ^ 2 - K * ‖y‖ ≤ V y)
    (hup : ∀ y, V y ≤ G * ‖y‖ + Lam / 2 * ‖y‖ ^ 2)
    (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (c : ℝ)
    (hkey : (fun x => (μ.rnDeriv volume x).toReal) =ᵐ[volume]
      fun x => c * Real.exp (-V x - β *
        rieszConv s b (fun y => (μ.rnDeriv volume y).toReal) x)) :
    ∃ ρ : OneParticle d → ℝ, IsMacroSolution s b β V ρ ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  obtain ⟨hd, hs, hsd, hb⟩ := hK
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
  have hq1 := integral_refDensity hd1 hVc hlam hLam.le hG hlow hup
  have hcq := fun x => rieszConv_refDensity_le hd1 hs0 hsd hb.le hVc hlam hLam.le
    hG hlow hup x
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

/-- **The pointwise representative for the perturbed well `V₀ − Ψ`** (L3555–L3562). -/
theorem solution_of_density_eq_pert {s b β lam Lam C₀ L : ℝ} {V₀s : ℕ → OneParticle d → ℝ}
    {V₀ : OneParticle d → ℝ} (hK : KernelRange d s b) (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hW : WellSeq lam Lam C₀ V₀s V₀) {Ψ : OneParticle d → ℝ}
    (hΨ : LipschitzWith (Real.toNNReal L) Ψ) (hΨ0 : Ψ 0 = 0)
    (μ : Measure (OneParticle d)) [IsProbabilityMeasure μ] (hac : μ ≪ volume) (c : ℝ)
    (hkey : (fun x => (μ.rnDeriv volume x).toReal) =ᵐ[volume]
      fun x => c * Real.exp (-pertWell V₀ Ψ x - β *
        rieszConv s b (fun y => (μ.rnDeriv volume y).toReal) x)) :
    ∃ ρ : OneParticle d → ℝ, IsMacroSolution s b β (pertWell V₀ Ψ) ρ ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  obtain ⟨hlam, hLam, hC₀, hVs, hH, hrad, h0, hVlim⟩ := hW
  obtain ⟨hV₀c, -, hlow₀, hup₀⟩ := limitWell_bounds hlam hLam hC₀ hVs hH hrad h0 hVlim
  set Kc := C₀ + Lam + L with hKc
  set G := Real.sqrt (2 * Lam * wellA1 lam Lam C₀) + L with hGdef
  have hlow : ∀ y, lam / 2 * ‖y‖ ^ 2 - Kc * ‖y‖ ≤ pertWell V₀ Ψ y := by
    intro y
    have h1 := hlow₀ y
    have h2 := (abs_le.1 (abs_le_of_lipschitz_zero hL hΨ hΨ0 y)).2
    have e : Kc * ‖y‖ = (C₀ + Lam) * ‖y‖ + L * ‖y‖ := by rw [hKc]; ring
    simp only [pertWell]
    linarith
  have hup : ∀ y, pertWell V₀ Ψ y ≤ G * ‖y‖ + Lam / 2 * ‖y‖ ^ 2 := by
    intro y
    have h1 := hup₀ y
    have h2 := (abs_le.1 (abs_le_of_lipschitz_zero hL hΨ hΨ0 y)).1
    have e : G * ‖y‖ = Real.sqrt (2 * Lam * wellA1 lam Lam C₀) * ‖y‖ + L * ‖y‖ := by
      rw [hGdef]; ring
    simp only [pertWell]
    linarith
  exact solution_of_density_eq_gen hK hβ hlam hLam (add_nonneg (Real.sqrt_nonneg _) hL)
    (hV₀c.sub hΨ.continuous) hlow hup μ hac c hkey

end RieszPoincare.Providers.PLimLog
