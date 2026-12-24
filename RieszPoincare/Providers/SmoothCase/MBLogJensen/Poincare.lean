module

public import RieszPoincare.Providers.SmoothCase.MBLogJensen.ChainRule

@[expose] public section

set_option autoImplicit false

/-!
# Poincaré inequality on `𝕋^d` for weak gradients (Fourier route)

Part of `eq:macrobnd#log-density-H1` (the Poincaré step at L815–L825): for `u ∈ L²(𝕋^d)` with
weak gradient `w ∈ L²`, `∫ (u - ∫ u)² ≤ (4π²)⁻¹ ∫ |w|²`.

Route: test the weak-gradient identity with `Re/Im e^{2πiℓ·x} e_j` to get `ŵ_j(ℓ) = 2πiℓ_j û(ℓ)`
(in norm), then Parseval (`UnitAddTorus.hasSum_sq_mFourierCoeff`) and `|ℓ| ≥ 1` for `ℓ ≠ 0`.
-/

open MeasureTheory Filter Topology Set UnitAddTorus
open scoped ENNReal ContDiff RealInnerProductSpace Real

namespace RieszPoincare.Providers.SmoothCase.MBLogJensen

open RieszPoincareDraft RieszPoincare.Providers.TorusPair RieszPoincare.Providers.TorusKernel
open RieszPoincare.Providers.SmoothCase.MacroBnd (HasWeakGrad SmoothField)

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

lemma inner_freqVec (ℓ : Fin d → ℤ) (z : E d) : ⟪freqVec ℓ, z⟫ = ∑ k, (ℓ k : ℝ) * z k := by
  simp [freqVec, PiLp.inner_apply, mul_comm]

lemma mFourier_torusProj (ℓ : Fin d → ℤ) (z : E d) :
    mFourier ℓ (torusProj d z) = Complex.exp (((2 * π * ⟪freqVec ℓ, z⟫ : ℝ) : ℂ) * Complex.I) := by
  simp only [mFourier, ContinuousMap.coe_mk, torusProj]
  simp_rw [fourier_coe_apply]
  rw [← Complex.exp_sum, inner_freqVec]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma mFourier_re_lift (ℓ : Fin d → ℤ) (z : E d) :
    (mFourier ℓ (torusProj d z)).re = Real.cos (2 * π * ⟪freqVec ℓ, z⟫) := by
  rw [mFourier_torusProj, Complex.exp_ofReal_mul_I_re]

lemma mFourier_im_lift (ℓ : Fin d → ℤ) (z : E d) :
    (mFourier ℓ (torusProj d z)).im = Real.sin (2 * π * ⟪freqVec ℓ, z⟫) := by
  rw [mFourier_torusProj, Complex.exp_ofReal_mul_I_im]

lemma norm_mFourier_le (ℓ : Fin d → ℤ) (x : UnitAddTorus (Fin d)) : ‖mFourier ℓ x‖ ≤ 1 := by
  have := (mFourier ℓ).norm_coe_le_norm x
  rwa [mFourier_norm] at this

lemma hasFDerivAt_theta (ℓ : Fin d → ℤ) (z : E d) :
    HasFDerivAt (fun z : E d => 2 * π * ⟪freqVec ℓ, z⟫)
      ((2 * π) • innerSL ℝ (freqVec ℓ)) z := by
  have h := (innerSL ℝ (freqVec ℓ)).hasFDerivAt (x := z)
  exact h.const_mul (2 * π)

lemma innerSL_freqVec_single (ℓ : Fin d → ℤ) (j : Fin d) :
    innerSL ℝ (freqVec ℓ) (EuclideanSpace.single j 1) = ℓ j := by
  simp [freqVec, EuclideanSpace.inner_single_right]

lemma theta_single (ℓ : Fin d → ℤ) (j : Fin d) :
    ((2 * π) • innerSL ℝ (freqVec ℓ)) (EuclideanSpace.single j 1) = 2 * π * ℓ j := by
  simp [innerSL_freqVec_single]

/-- Mathlib's Fourier API on `UnitAddTorus` uses the Haar probability `haarAddCircle` on each
factor; the ambient `volume` uses `AddCircle.measureSpace 1`.  They agree. -/
noncomputable abbrev volF (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  @volume _ (@MeasureSpace.pi (Fin d) _ (fun _ => UnitAddCircle)
    fun _ => instMeasureSpaceUnitAddCircle)

lemma volume_eq_volF (d : ℕ) : (volume : Measure (UnitAddTorus (Fin d))) = volF d := by
  show Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) =
    Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)
  congr 1
  funext _
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

lemma mFourierCoeff_eq_vol {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : UnitAddTorus (Fin d) → X) (ℓ : Fin d → ℤ) :
    mFourierCoeff f ℓ = ∫ t, mFourier (-ℓ) t • f t := by
  show (∫ t, mFourier (-ℓ) t • f t ∂(volF d)) = _
  rw [← volume_eq_volF]

/-- Parseval in the ambient measure. -/
lemma hasSum_sq_mFourierCoeff_vol {f : UnitAddTorus (Fin d) → ℂ} (hf : MemLp f 2) :
    HasSum (fun ℓ => ‖mFourierCoeff f ℓ‖ ^ 2) (∫ t, ‖f t‖ ^ 2) := by
  have hf' : MemLp f 2 (volF d) := by rw [← volume_eq_volF]; exact hf
  have h := hasSum_sq_mFourierCoeff (d := Fin d) (hf'.toLp f)
  have hc : ∀ ℓ, mFourierCoeff (⇑(hf'.toLp f)) ℓ = mFourierCoeff f ℓ := fun ℓ =>
    integral_congr_ae (by filter_upwards [hf'.coeFn_toLp] with x hx; rw [hx])
  have hn : (∫ t, ‖(hf'.toLp f : UnitAddTorus (Fin d) → ℂ) t‖ ^ 2 ∂(volF d)) =
      ∫ t, ‖f t‖ ^ 2 ∂(volF d) :=
    integral_congr_ae (by filter_upwards [hf'.coeFn_toLp] with x hx; rw [hx])
  simp_rw [hc] at h
  rw [hn, ← volume_eq_volF] at h
  exact h

/-- The Fourier identity `|ŵ_j(ℓ)| = 2π|ℓ_j| |û(ℓ)|` (squared). -/
theorem norm_sq_fourier_grad {u : UnitAddTorus (Fin d) → ℝ} {w : UnitAddTorus (Fin d) → E d}
    (hW : HasWeakGrad u w) (ℓ : Fin d → ℤ) (j : Fin d) :
    ‖mFourierCoeff (fun x => (w x j : ℂ)) ℓ‖ ^ 2 =
      (2 * π * ℓ j) ^ 2 * ‖mFourierCoeff (fun x => (u x : ℂ)) ℓ‖ ^ 2 := by
  have hui : Integrable u := hW.1
  have hwj : Integrable fun x => w x j :=
    Integrable.mono' hW.2.1.norm ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
      hW.2.1.aestronglyMeasurable) (ae_of_all _ fun x => by
        simpa using PiLp.norm_apply_le (w x) j)
  set fr : UnitAddTorus (Fin d) → ℝ := fun x => (mFourier ℓ x).re with hfr
  set fi : UnitAddTorus (Fin d) → ℝ := fun x => (mFourier ℓ x).im with hfi
  have hfrc : Continuous fr := Complex.continuous_re.comp (mFourier ℓ).continuous
  have hfic : Continuous fi := Complex.continuous_im.comp (mFourier ℓ).continuous
  have hfrb : ∀ x, ‖fr x‖ ≤ 1 := fun x =>
    (Complex.abs_re_le_norm _).trans (norm_mFourier_le ℓ x)
  have hfib : ∀ x, ‖fi x‖ ≤ 1 := fun x =>
    (Complex.abs_im_le_norm _).trans (norm_mFourier_le ℓ x)
  have hI : ∀ {g : UnitAddTorus (Fin d) → ℝ} {f : UnitAddTorus (Fin d) → ℝ}, Integrable f →
      Continuous g → (∀ x, ‖g x‖ ≤ 1) → Integrable fun x => g x * f x := fun hf hg hgb =>
    hf.bdd_mul (c := 1) hg.aestronglyMeasurable (ae_of_all _ hgb)
  -- the two test fields
  set P : (E d) → ℝ := fun z => Real.cos (2 * π * ⟪freqVec ℓ, z⟫) with hP
  set Q : (E d) → ℝ := fun z => Real.sin (2 * π * ⟪freqVec ℓ, z⟫) with hQ
  have hPd : ∀ z, HasFDerivAt P (-Real.sin (2 * π * ⟪freqVec ℓ, z⟫) •
      ((2 * π) • innerSL ℝ (freqVec ℓ))) z := fun z => (hasFDerivAt_theta ℓ z).cos
  have hQd : ∀ z, HasFDerivAt Q (Real.cos (2 * π * ⟪freqVec ℓ, z⟫) •
      ((2 * π) • innerSL ℝ (freqVec ℓ))) z := fun z => (hasFDerivAt_theta ℓ z).sin
  set vc : UnitAddTorus (Fin d) → E d := fun x => fr x • EuclideanSpace.single j 1 with hvc
  set vs : UnitAddTorus (Fin d) → E d := fun x => fi x • EuclideanSpace.single j 1 with hvs
  have hvcl : ∀ z, vc (torusProj d z) = P z • EuclideanSpace.single j 1 := fun z => by
    simp only [hvc, hfr, hP, mFourier_re_lift]
  have hvsl : ∀ z, vs (torusProj d z) = Q z • EuclideanSpace.single j 1 := fun z => by
    simp only [hvs, hfi, hQ, mFourier_im_lift]
  have hθc : ContDiff ℝ ∞ fun z : E d => 2 * π * ⟪freqVec ℓ, z⟫ :=
    contDiff_const.mul (innerSL ℝ (freqVec ℓ)).contDiff
  have hvcs : SmoothField vc := by
    unfold SmoothField; simp_rw [hvcl]
    exact (Real.contDiff_cos.comp hθc).smul contDiff_const
  have hvss : SmoothField vs := by
    unfold SmoothField; simp_rw [hvsl]
    exact (Real.contDiff_sin.comp hθc).smul contDiff_const
  have hdivc : ∀ x, torusDiv vc x = -fi x * (2 * π * ℓ j) := fun x => by
    rw [torusDiv_smul_const (fun z => (hPd z).differentiableAt) _ hvcl, (hPd _).fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_freqVec_single]
    have h := mFourier_im_lift ℓ (torusRep d x)
    rw [torusProj_torusRep] at h
    rw [show fi x = _ from h]
  have hdivs : ∀ x, torusDiv vs x = fr x * (2 * π * ℓ j) := fun x => by
    rw [torusDiv_smul_const (fun z => (hQd z).differentiableAt) _ hvsl, (hQd _).fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_freqVec_single]
    have h := mFourier_re_lift ℓ (torusRep d x)
    rw [torusProj_torusRep] at h
    rw [show fr x = _ from h]
  have hinc : ∀ x, ⟪w x, vc x⟫ = fr x * w x j := fun x => by
    simp [hvc, inner_smul_right, EuclideanSpace.inner_single_right]
  have hins : ∀ x, ⟪w x, vs x⟫ = fi x * w x j := fun x => by
    simp [hvs, inner_smul_right, EuclideanSpace.inner_single_right]
  have hc := hW.2.2 vc hvcs
  have hs := hW.2.2 vs hvss
  simp_rw [hdivc, hinc] at hc
  simp_rw [hdivs, hins] at hs
  -- real and imaginary parts
  set Cr := ∫ x, fr x * u x
  set Ci := ∫ x, fi x * u x
  set Wr := ∫ x, fr x * w x j
  set Wi := ∫ x, fi x * w x j
  have hc' : Wr = 2 * π * ℓ j * Ci := by
    have : ∫ x, u x * (-fi x * (2 * π * ℓ j)) = -(2 * π * ℓ j) * Ci := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_); ring
    rw [this] at hc; linarith
  have hs' : Wi = -(2 * π * ℓ j) * Cr := by
    have : ∫ x, u x * (fr x * (2 * π * ℓ j)) = (2 * π * ℓ j) * Cr := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_); ring
    rw [this] at hs; linarith
  -- Fourier coefficients
  have hcoef : ∀ {f : UnitAddTorus (Fin d) → ℝ}, Integrable f →
      (mFourierCoeff (fun x => (f x : ℂ)) ℓ).re = ∫ x, fr x * f x ∧
        (mFourierCoeff (fun x => (f x : ℂ)) ℓ).im = -∫ x, fi x * f x := by
    intro f hf
    have hint : Integrable fun x => mFourier (-ℓ) x • (f x : ℂ) := by
      refine Integrable.mono' hf.norm
        (((mFourier (-ℓ)).continuous.aestronglyMeasurable).smul hf.ofReal.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [norm_smul, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_mFourier_le _ x)
    rw [mFourierCoeff_eq_vol]
    constructor
    · rw [← RCLike.re_eq_complex_re, ← integral_re hint]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [mFourier_neg, hfr, smul_eq_mul]
    · rw [← RCLike.im_eq_complex_im, ← integral_im hint, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [mFourier_neg, hfi, smul_eq_mul]
  obtain ⟨hur, hui'⟩ := hcoef hui
  obtain ⟨hwr, hwi⟩ := hcoef hwj
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hur, hui',
    hwr, hwi]
  rw [show (∫ x, fr x * w x j) = Wr from rfl, show (∫ x, fi x * w x j) = Wi from rfl, hc', hs']
  ring

/-- **Poincaré inequality on `𝕋^d`** for an `L²` function with `L²` weak gradient. -/
theorem poincare_torus {u : UnitAddTorus (Fin d) → ℝ} {w : UnitAddTorus (Fin d) → E d}
    (hu : MemLp u 2) (hw : MemLp w 2) (hW : HasWeakGrad u w) :
    ∫ x, (u x - ∫ y, u y) ^ 2 ≤ (4 * π ^ 2)⁻¹ * ∫ x, ‖w x‖ ^ 2 := by
  haveI := torus_volume_isProbability d
  -- Parseval for `u`
  have hU : MemLp (fun x => (u x : ℂ)) 2 := hu.ofReal
  have hPu := hasSum_sq_mFourierCoeff_vol hU
  have hnu : ∫ t, ‖(u t : ℂ)‖ ^ 2 = ∫ t, u t ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x => by simp)
  rw [hnu] at hPu
  -- Parseval for `w_j`
  have hwj : ∀ j, MemLp (fun x => w x j) 2 := fun j =>
    hw.of_le ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable)
      (ae_of_all _ fun x => by simpa using PiLp.norm_apply_le (w x) j)
  have hPw : ∀ j, HasSum (fun ℓ => ‖mFourierCoeff (fun x => (w x j : ℂ)) ℓ‖ ^ 2)
      (∫ t, w t j ^ 2) := fun j => by
    have hWj : MemLp (fun x => (w x j : ℂ)) 2 := (hwj j).ofReal
    have h := hasSum_sq_mFourierCoeff_vol hWj
    have hn : ∫ t, ‖(w t j : ℂ)‖ ^ 2 = ∫ t, w t j ^ 2 :=
      integral_congr_ae (ae_of_all _ fun x => by simp)
    rwa [hn] at h
  set c : ℝ := (4 * π ^ 2)⁻¹ with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hB : HasSum (fun ℓ => c * ∑ j, ‖mFourierCoeff (fun x => (w x j : ℂ)) ℓ‖ ^ 2)
      (c * ∑ j, ∫ t, w t j ^ 2) := (hasSum_sum fun j _ => hPw j).mul_left c
  set a0 := ‖mFourierCoeff (fun x => (u x : ℂ)) 0‖ ^ 2 with ha0
  have hle : ∀ ℓ, ‖mFourierCoeff (fun x => (u x : ℂ)) ℓ‖ ^ 2 ≤
      (if ℓ = 0 then a0 else 0) + c * ∑ j, ‖mFourierCoeff (fun x => (w x j : ℂ)) ℓ‖ ^ 2 := by
    intro ℓ
    have hsum : 0 ≤ c * ∑ j, ‖mFourierCoeff (fun x => (w x j : ℂ)) ℓ‖ ^ 2 :=
      mul_nonneg hc0 (Finset.sum_nonneg fun j _ => by positivity)
    by_cases hℓ : ℓ = 0
    · subst hℓ; simp only [if_true, ha0]; linarith
    · simp only [hℓ, if_false, zero_add]
      simp_rw [norm_sq_fourier_grad hW ℓ]
      rw [← Finset.sum_mul, ← mul_assoc]
      have hl : (1 : ℝ) ≤ ∑ j, (ℓ j : ℝ) ^ 2 := by
        obtain ⟨j, hj⟩ : ∃ j, ℓ j ≠ 0 := by
          by_contra h; push_neg at h; exact hℓ (funext h)
        have h1 : (1 : ℝ) ≤ (ℓ j : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ (ℓ j) ^ 2 := by
            have := Int.one_le_abs hj
            nlinarith [sq_abs (ℓ j)]
          exact_mod_cast this
        exact h1.trans (Finset.single_le_sum (f := fun j => (ℓ j : ℝ) ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ j))
      have : c * ∑ j, (2 * π * ℓ j) ^ 2 = ∑ j, (ℓ j : ℝ) ^ 2 := by
        rw [hcdef, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
        ring
      rw [this]
      have := sq_nonneg ‖mFourierCoeff (fun x => (u x : ℂ)) ℓ‖
      nlinarith
  have hmain := hasSum_le hle hPu ((hasSum_ite_eq (0 : Fin d → ℤ) a0).add hB)
  -- identify the zero mode and the gradient norm
  have hu1 : Integrable u := hu.integrable one_le_two
  have h0 : mFourierCoeff (fun x => (u x : ℂ)) 0 = ((∫ x, u x : ℝ) : ℂ) := by
    rw [mFourierCoeff_eq_vol]
    simp [mFourier_zero, integral_complex_ofReal]
  have ha0' : a0 = (∫ x, u x) ^ 2 := by
    rw [ha0, h0, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hw2 : ∑ j, ∫ t, w t j ^ 2 = ∫ t, ‖w t‖ ^ 2 := by
    rw [← integral_finset_sum _ fun j _ => (memLp_two_iff_integrable_sq
      (hwj j).aestronglyMeasurable).1 (hwj j)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hu2 : Integrable fun x => u x ^ 2 := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
  have hvar : ∫ x, (u x - ∫ y, u y) ^ 2 = (∫ x, u x ^ 2) - (∫ x, u x) ^ 2 := by
    have e : ∀ x, (u x - ∫ y, u y) ^ 2 = u x ^ 2 - 2 * (∫ y, u y) * u x + (∫ y, u y) ^ 2 :=
      fun x => by ring
    simp_rw [e]
    have h1 : Integrable fun x => u x ^ 2 - 2 * (∫ y, u y) * u x := hu2.sub (hu1.const_mul _)
    have h2 : Integrable fun x => 2 * (∫ y, u y) * u x := hu1.const_mul _
    rw [integral_add h1 (integrable_const _), integral_sub hu2 h2, integral_const_mul,
      integral_const]
    simp
    ring
  rw [hvar, ← hw2]
  rw [ha0'] at hmain
  linarith

end RieszPoincare.Providers.SmoothCase.MBLogJensen
