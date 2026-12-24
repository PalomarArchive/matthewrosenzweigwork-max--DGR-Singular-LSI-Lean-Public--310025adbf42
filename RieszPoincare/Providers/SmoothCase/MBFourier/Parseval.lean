module

public import RieszPoincare.Providers.SmoothCase.MBFourier.LimitTR

@[expose] public section

set_option autoImplicit false

/-!
# Fourier tools for `eq:macrobnd#fourier-sobolev-bound` (L704–L714)

* `hasSum_pairEnergy`: for an even integrable kernel `T` and a bounded measurable `ρ` on `𝕋^d`,
  `∬ T(x - y) ρ(x) ρ(y) dx dy = ∑_ℓ Re T̂(ℓ) |ρ̂(ℓ)|²` (Parseval for `⟨ρ, T * ρ⟩`, with
  `(T * ρ)^ = T̂ ρ̂`).
* `mFourierCoeff_mollify`: `(η * μ)^(ℓ) = η̂(ℓ) μ̂(ℓ)`.
* `norm_mFourierCoeff_sub_one_le`: `|η̂(ℓ) - 1| ≤ 2π|ℓ| ε` for a mollifier supported within `ε`.
-/

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace RieszPoincare.Providers.SmoothCase.MBFourier

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.SmoothCase.MacroBnd RieszPoincare.Providers.TorusPair

variable {d : ℕ}

local notation "𝕋" d => UnitAddTorus (Fin d)

lemma mFourierCoeff_congr_ae {f g : (𝕋 d) → ℂ} (h : f =ᵐ[volume] g) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f n = UnitAddTorus.mFourierCoeff g n := by
  rw [Ann.mFourierCoeff_eq, Ann.mFourierCoeff_eq]
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

/-- The characters are multiplicative in the point. -/
lemma mFourier_apply_add (n : Fin d → ℤ) (x y : 𝕋 d) :
    UnitAddTorus.mFourier n (x + y) = UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  have hx := RieszPoincare.Providers.TorusKernel.torusProj_torusRep d x
  have hy := RieszPoincare.Providers.TorusKernel.torusProj_torusRep d y
  have h := Ann.ex_eq_mFourier n (torusRep d x + torusRep d y)
  rw [torusProj_add, hx, hy] at h
  rw [← h, ← hx, ← hy, ← Ann.ex_eq_mFourier, ← Ann.ex_eq_mFourier, hx, hy]
  unfold Ann.ex
  rw [map_add, Complex.exp_add]

lemma mFourier_apply_sub (n : Fin d → ℤ) (x y : 𝕋 d) :
    UnitAddTorus.mFourier n x = UnitAddTorus.mFourier n (x - y) * UnitAddTorus.mFourier n y := by
  rw [← mFourier_apply_add, sub_add_cancel]

lemma norm_mFourier (n : Fin d → ℤ) (x : 𝕋 d) : ‖UnitAddTorus.mFourier n x‖ = 1 :=
  Ann.norm_mFourier_apply n x

/-- `∫ |T(x - y)| d(x, y) < ∞` on `𝕋^d × 𝕋^d`. -/
lemma integrable_comp_sub_prod {T : (𝕋 d) → ℝ} (hTi : Integrable T) :
    Integrable (fun p : (𝕋 d) × (𝕋 d) => T (p.1 - p.2)) (volume.prod volume) := by
  have hmp := measurePreserving_sub_prod (volume : Measure (𝕋 d)) volume
  have h1 : Integrable (fun p : (𝕋 d) × (𝕋 d) => T p.1) (volume.prod volume) :=
    hTi.comp_fst volume
  exact (hmp.integrable_comp h1.aestronglyMeasurable).2 h1

/-- Fourier coefficients of `T * ρ`. -/
lemma mFourierCoeff_conv {T ρ : (𝕋 d) → ℝ} (hTm : Measurable T) (hTi : Integrable T)
    (hρm : Measurable ρ) {M : ℝ} (hρM : ∀ x, |ρ x| ≤ M) (ℓ : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => ((∫ y, T (x - y) * ρ y : ℝ) : ℂ)) ℓ =
      UnitAddTorus.mFourierCoeff (fun z => (T z : ℂ)) ℓ *
        UnitAddTorus.mFourierCoeff (fun x => (ρ x : ℂ)) ℓ := by
  rw [Ann.mFourierCoeff_eq, Ann.mFourierCoeff_eq, Ann.mFourierCoeff_eq]
  set e := UnitAddTorus.mFourier (-ℓ)
  have hint : Integrable (Function.uncurry fun (x y : 𝕋 d) =>
      e x * ((T (x - y) * ρ y : ℝ) : ℂ)) (volume.prod volume) := by
    refine ((integrable_comp_sub_prod hTi).norm.mul_const M).mono' ?_
      (Eventually.of_forall fun p => ?_)
    · refine (e.continuous.comp continuous_fst).aestronglyMeasurable.mul ?_
      exact (Complex.continuous_ofReal.measurable.comp ((hTm.comp measurable_sub).mul
        (hρm.comp measurable_snd))).aestronglyMeasurable
    · show ‖e p.1 * ((T (p.1 - p.2) * ρ p.2 : ℝ) : ℂ)‖ ≤ ‖T (p.1 - p.2)‖ * M
      rw [norm_mul, norm_mFourier, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hρM _) (abs_nonneg _)
  calc ∫ x, e x * ((∫ y, T (x - y) * ρ y : ℝ) : ℂ)
      = ∫ x, ∫ y, e x * ((T (x - y) * ρ y : ℝ) : ℂ) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        rw [integral_const_mul, integral_complex_ofReal]
    _ = ∫ y, ∫ x, e x * ((T (x - y) * ρ y : ℝ) : ℂ) := integral_integral_swap hint
    _ = ∫ y, (∫ z, e z * (T z : ℂ)) * (e y * (ρ y : ℂ)) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        have h1 : (fun x => e x * ((T (x - y) * ρ y : ℝ) : ℂ)) =
            fun x => (e y * (ρ y : ℂ)) * ((fun z => e z * (T z : ℂ)) (x - y)) := by
          funext x
          rw [mFourier_apply_sub (-ℓ) x y]
          push_cast
          ring
        rw [h1, integral_const_mul, integral_sub_right_eq_self (fun z => e z * (T z : ℂ)) y]
        ring
    _ = (∫ z, e z * (T z : ℂ)) * ∫ y, e y * (ρ y : ℂ) := integral_const_mul _ _

/-- **Parseval for the pair energy.**  For an even integrable kernel `T` and a bounded measurable
`ρ`: `∬ T(x - y) ρ(x) ρ(y) = ∑_ℓ Re T̂(ℓ) |ρ̂(ℓ)|²`. -/
theorem hasSum_pairEnergy {T ρ : (𝕋 d) → ℝ} (hTm : Measurable T) (hTi : Integrable T)
    (hTe : ∀ z, T (-z) = T z) (hρm : Measurable ρ) {M : ℝ} (hρM : ∀ x, |ρ x| ≤ M) :
    HasSum (fun ℓ => (UnitAddTorus.mFourierCoeff (fun z => (T z : ℂ)) ℓ).re *
        ‖UnitAddTorus.mFourierCoeff (fun x => (ρ x : ℂ)) ℓ‖ ^ 2)
      (∫ x, ∫ y, T (x - y) * ρ x * ρ y) := by
  set F : (𝕋 d) → ℝ := fun x => ∫ y, T (x - y) * ρ y with hF
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hρM 0)
  -- `F` is bounded and measurable
  have hFb : ∀ x, ‖F x‖ ≤ M * ∫ z, |T z| := by
    intro x
    have heq : ∫ y, |T (x - y)| = ∫ z, |T z| := by
      have : (fun y => |T (x - y)|) = fun y => (fun z => |T z|) (y - x) := by
        funext y; rw [← neg_sub, hTe]
      rw [this, integral_sub_right_eq_self (fun z => |T z|) x]
    calc ‖F x‖ ≤ ∫ y, |T (x - y)| * M := by
          refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun y => ?_)
          · have : (fun y => |T (x - y)|) = fun y => (fun z => |T z|) (y - x) := by
              funext y; rw [← neg_sub, hTe]
            have hI : Integrable (fun y => |T (x - y)|) := by
              rw [this]; exact hTi.abs.comp_sub_right x
            exact hI.mul_const M
          · rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hρM y) (abs_nonneg _)
      _ = M * ∫ z, |T z| := by rw [integral_mul_const, heq, mul_comm]
  have hFm : AEStronglyMeasurable F volume :=
    AEStronglyMeasurable.integral_prod_right' (f := fun p : (𝕋 d) × (𝕋 d) => T (p.1 - p.2) * ρ p.2)
      ((hTm.comp measurable_sub).mul (hρm.comp measurable_snd)).aestronglyMeasurable
  have hF2 : MemLp (fun x => (F x : ℂ)) 2 volume :=
    MemLp.of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable hFm) (M * ∫ z, |T z|)
      (Eventually.of_forall fun x => by rw [Complex.norm_real]; exact hFb x)
  have hρ2 : MemLp (fun x => (ρ x : ℂ)) 2 volume :=
    MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hρm).aestronglyMeasurable M
      (Eventually.of_forall fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hρM x)
  rw [Ann.volume_eq_pi_haar] at hF2 hρ2
  have hP := UnitAddTorus.hasSum_prod_mFourierCoeff (d := Fin d) (hρ2.toLp _) (hF2.toLp _)
  have hc1 : ∀ ℓ, UnitAddTorus.mFourierCoeff (⇑(hρ2.toLp _)) ℓ =
      UnitAddTorus.mFourierCoeff (fun x => (ρ x : ℂ)) ℓ := fun ℓ => by
    refine mFourierCoeff_congr_ae ?_ ℓ
    rw [Ann.volume_eq_pi_haar]; exact hρ2.coeFn_toLp
  have hc2 : ∀ ℓ, UnitAddTorus.mFourierCoeff (⇑(hF2.toLp _)) ℓ =
      UnitAddTorus.mFourierCoeff (fun x => (F x : ℂ)) ℓ := fun ℓ => by
    refine mFourierCoeff_congr_ae ?_ ℓ
    rw [Ann.volume_eq_pi_haar]; exact hF2.coeFn_toLp
  have hval : (∫ t, conj ((hρ2.toLp _) t) * (hF2.toLp _) t
      ∂(Measure.pi fun _ : Fin d => AddCircle.haarAddCircle (T := (1 : ℝ)))) =
      ((∫ x, ∫ y, T (x - y) * ρ x * ρ y : ℝ) : ℂ) := by
    have hae : (fun t => conj ((hρ2.toLp _) t) * (hF2.toLp _) t) =ᵐ[Measure.pi fun _ : Fin d =>
        AddCircle.haarAddCircle (T := (1 : ℝ))] fun t => conj ((ρ t : ℂ)) * (F t : ℂ) := by
      filter_upwards [hρ2.coeFn_toLp, hF2.coeFn_toLp] with t h1 h2
      rw [h1, h2]
    rw [integral_congr_ae hae, ← Ann.volume_eq_pi_haar, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.conj_ofReal, hF]
    rw [← Complex.ofReal_mul, ← integral_const_mul]
    congr 2
    funext y
    ring
  have hP' : HasSum (fun ℓ => conj (UnitAddTorus.mFourierCoeff (fun x => (ρ x : ℂ)) ℓ) *
      (UnitAddTorus.mFourierCoeff (fun z => (T z : ℂ)) ℓ *
        UnitAddTorus.mFourierCoeff (fun x => (ρ x : ℂ)) ℓ))
      ((∫ x, ∫ y, T (x - y) * ρ x * ρ y : ℝ) : ℂ) := by
    convert hP using 1
    · funext ℓ
      rw [hc1, hc2, hF, mFourierCoeff_conv hTm hTi hρm hρM]
    · exact hval.symm
  have hre := Complex.hasSum_re hP'
  simp only [Complex.ofReal_re] at hre
  convert hre using 1
  funext ℓ
  set A := UnitAddTorus.mFourierCoeff (fun z => (T z : ℂ)) ℓ
  set B := UnitAddTorus.mFourierCoeff (fun x => (ρ x : ℂ)) ℓ
  have : conj B * (A * B) = A * ((‖B‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.conj_mul']; push_cast; ring
  rw [this, Complex.re_mul_ofReal]

/-- `(η * μ)^(ℓ) = η̂(ℓ) μ̂(ℓ)`. -/
theorem mFourierCoeff_mollify {η : (𝕋 d) → ℝ} (hη : Continuous η) (μ : EmpSpace d)
    (ℓ : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => (mollify η μ x : ℂ)) ℓ =
      UnitAddTorus.mFourierCoeff (fun z => (η z : ℂ)) ℓ * measFourier μ.toMeasure ℓ := by
  rw [Ann.mFourierCoeff_eq, Ann.mFourierCoeff_eq]
  unfold mollify measFourier
  set e := UnitAddTorus.mFourier (-ℓ)
  obtain ⟨M, hM⟩ : ∃ M, ∀ z, |η z| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_univ (X := 𝕋 d)).exists_bound_of_continuousOn hη.continuousOn
    exact ⟨M, fun z => (Real.norm_eq_abs _ ▸ hM z (mem_univ _))⟩
  have hint : Integrable (Function.uncurry fun (x : 𝕋 d) (y : 𝕋 d) =>
      e x * ((η (x - y) : ℝ) : ℂ)) (volume.prod μ.toMeasure) := by
    refine (integrable_const M).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((e.continuous.comp continuous_fst).mul (Complex.continuous_ofReal.comp
        (hη.comp (continuous_fst.sub continuous_snd)))).aestronglyMeasurable
    · show ‖e p.1 * ((η (p.1 - p.2) : ℝ) : ℂ)‖ ≤ M
      rw [norm_mul, norm_mFourier, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hM _
  calc ∫ x, e x * ((∫ y, η (x - y) ∂μ.toMeasure : ℝ) : ℂ)
      = ∫ x, ∫ y, e x * ((η (x - y) : ℝ) : ℂ) ∂μ.toMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        rw [integral_const_mul, integral_complex_ofReal]
    _ = ∫ y, (∫ x, e x * ((η (x - y) : ℝ) : ℂ)) ∂μ.toMeasure := integral_integral_swap hint
    _ = ∫ y, (∫ z, e z * (η z : ℂ)) * e y ∂μ.toMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        have h1 : (fun x => e x * ((η (x - y) : ℝ) : ℂ)) =
            fun x => e y * ((fun z => e z * (η z : ℂ)) (x - y)) := by
          funext x
          rw [mFourier_apply_sub (-ℓ) x y]
          ring
        rw [h1, integral_const_mul, integral_sub_right_eq_self (fun z => e z * (η z : ℂ)) y]
        ring
    _ = (∫ z, e z * (η z : ℂ)) * ∫ y, e y ∂μ.toMeasure := integral_const_mul _ _

/-- `|e_{-ℓ}(z) - 1| ≤ 2π|ℓ| |z|`. -/
lemma norm_mFourier_sub_one_le (ℓ : Fin d → ℤ) (z : 𝕋 d) :
    ‖UnitAddTorus.mFourier (-ℓ) z - 1‖ ≤ 2 * Real.pi * ‖freqVec ℓ‖ * torusDist z 0 := by
  have hz := torusProj_shortLift z
  rw [← hz, ← Ann.ex_eq_mFourier, hz, torusDist_eq, sub_zero]
  unfold Ann.ex
  rw [Ann.freqCLM_apply]
  set θ : ℝ := 2 * Real.pi * inner ℝ (freqVec (-ℓ)) (shortLift d z)
  have e : (2 * Real.pi * Complex.I * (inner ℝ (freqVec (-ℓ)) (shortLift d z) : ℂ)) =
      Complex.I * (θ : ℂ) := by
    simp only [θ]; push_cast; ring
  rw [e]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
  have := abs_real_inner_le_norm (freqVec (-ℓ)) (shortLift d z)
  rw [show ‖freqVec (-ℓ)‖ = ‖freqVec ℓ‖ by rw [Ann.freqVec_neg, norm_neg]] at this
  calc 2 * Real.pi * |inner ℝ (freqVec (-ℓ)) (shortLift d z)|
      ≤ 2 * Real.pi * (‖freqVec ℓ‖ * ‖shortLift d z‖) :=
        mul_le_mul_of_nonneg_left this Real.two_pi_pos.le
    _ = _ := by ring

/-- `|η̂(ℓ) - 1| ≤ 2π|ℓ| ε` for a mollifier supported within distance `ε`. -/
theorem norm_mFourierCoeff_sub_one_le {η : (𝕋 d) → ℝ} {ε : ℝ} (hηc : Continuous η)
    (hη : IsMollifier η ε) (ℓ : Fin d → ℤ) :
    ‖UnitAddTorus.mFourierCoeff (fun z => (η z : ℂ)) ℓ - 1‖ ≤ 2 * Real.pi * ‖freqVec ℓ‖ * ε := by
  obtain ⟨-, hη0, hη1, hηs⟩ := hη
  rw [Ann.mFourierCoeff_eq]
  set e := UnitAddTorus.mFourier (-ℓ)
  have hηi : Integrable η := hηc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hηiC : Integrable (fun z => (η z : ℂ)) := hηi.ofReal
  have he : Integrable (fun z => e z * (η z : ℂ)) :=
    hηiC.bdd_mul (c := 1) e.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z => (norm_mFourier _ z).le)
  have h1 : (1 : ℂ) = ∫ z, (η z : ℂ) := by rw [integral_complex_ofReal, hη1]; simp
  rw [h1, ← integral_sub he hηiC]
  have hε : 0 ≤ ε := by
    by_contra h
    push Not at h
    have : ∀ z, η z = 0 := fun z => hηs z (h.le.trans (torusDist_nonneg _ _))
    simp [this] at hη1
  calc ‖∫ z, (e z * (η z : ℂ) - (η z : ℂ))‖
      ≤ ∫ z, 2 * Real.pi * ‖freqVec ℓ‖ * ε * η z := by
        refine norm_integral_le_of_norm_le (hηi.const_mul _) (Eventually.of_forall fun z => ?_)
        rw [← sub_one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hη0 z)]
        by_cases hz : ε ≤ torusDist z 0
        · rw [hηs z hz]; simp
        · push Not at hz
          refine mul_le_mul_of_nonneg_right ((norm_mFourier_sub_one_le ℓ z).trans ?_) (hη0 z)
          exact mul_le_mul_of_nonneg_left hz.le (by positivity)
    _ = 2 * Real.pi * ‖freqVec ℓ‖ * ε := by rw [integral_const_mul, hη1, mul_one]

end RieszPoincare.Providers.SmoothCase.MBFourier
