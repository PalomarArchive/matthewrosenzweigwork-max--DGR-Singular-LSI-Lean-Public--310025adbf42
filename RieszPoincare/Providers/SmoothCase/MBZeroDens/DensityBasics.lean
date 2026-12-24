module

public import RieszPoincare.Providers.SmoothCase.MBZeroDens.FourierTools

@[expose] public section

set_option autoImplicit false

/-!
# A probability measure with `ℓ²` Fourier coefficients has an `L²` density

Part of `eq:macrobnd#density-regularity` (L722–L725): if `∑ |μ̂(ℓ)|² < ∞` then `μ = ρ dm` with
`ρ ≥ 0`, `ρ ∈ L²`, and `ρ̂ = μ̂`.  Route: Riesz–Fischer (`mFourierBasis`) gives `f ∈ L²` with
`f̂ = μ̂`; trigonometric polynomials are dense in `C(𝕋^d)`, so `∫ φ dμ = ∫ φ f dm` for continuous
`φ`; hence `μ + (Re f)₋ dm = (Re f)₊ dm` and `(Re f)₋ = 0` a.e.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff ComplexConjugate BoundedContinuousFunction

namespace RieszPoincare.Providers.SmoothCase.MBZeroDens

open RieszPoincareDraft RieszPoincare.Providers.SmoothCase.Macro
open RieszPoincare.Providers.SmoothCase.MacroBnd RieszPoincare.Providers.TorusPair UnitAddTorus

variable {d : ℕ}

lemma norm_measFourier_le (μ : EmpSpace d) (ℓ : Fin d → ℤ) : ‖measFourier μ.toMeasure ℓ‖ ≤ 1 := by
  unfold measFourier
  have h := norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (C := (1 : ℝ))
    (f := fun x => mFourier (-ℓ) x) (Eventually.of_forall fun x => (norm_mFourier_pt _ x).le)
  simpa using h

lemma measFourier_zero (μ : EmpSpace d) : measFourier μ.toMeasure 0 = 1 := by
  unfold measFourier
  simp [mFourier_zero]

/-- **Riesz–Fischer**: an `ℓ²` sequence is the coefficient sequence of an `L²` function. -/
theorem exists_memLp_of_coeff (c : (Fin d → ℤ) → ℂ) (hc : Summable fun ℓ => ‖c ℓ‖ ^ 2) :
    ∃ f : UnitAddTorus (Fin d) → ℂ, StronglyMeasurable f ∧ MemLp f 2 ∧
      ∀ ℓ, mFourierCoeff f ℓ = c ℓ := by
  have hmem : Memℓp c 2 := memℓp_gen (by
    convert hc using 2 with ℓ
    simp)
  set F := (mFourierBasis (d := Fin d)).repr.symm ⟨c, hmem⟩
  refine ⟨F, Lp.stronglyMeasurable F, ?_, fun ℓ => ?_⟩
  · have h := Lp.memLp F
    rw [RieszPoincare.Providers.Ann.volume_eq_pi_haar]
    exact h
  · rw [← mFourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]

/-- `∫ φ dμ = ∫ φ f dm` for continuous `φ`, when `f ∈ L²` has the coefficients of `μ`. -/
theorem integral_eq_of_coeff (μ : EmpSpace d) {f : UnitAddTorus (Fin d) → ℂ}
    (hf : MemLp f 2) (hcoef : ∀ ℓ, mFourierCoeff f ℓ = measFourier μ.toMeasure ℓ)
    (φ : C(UnitAddTorus (Fin d), ℂ)) :
    ∫ x, φ x ∂μ.toMeasure = ∫ x, φ x * f x := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have hf1 : Integrable f := hf.integrable (by norm_num)
  have hint : ∀ ψ : C(UnitAddTorus (Fin d), ℂ), Integrable (fun x => ψ x * f x) := by
    intro ψ
    obtain ⟨B, hB⟩ := (isCompact_univ (X := UnitAddTorus (Fin d))).exists_bound_of_continuousOn
      ψ.continuous.continuousOn
    exact hf1.bdd_mul ψ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => hB x (mem_univ _))
  have hintμ : ∀ ψ : C(UnitAddTorus (Fin d), ℂ), Integrable (fun x => ψ x) μ.toMeasure := fun ψ =>
    ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- on trigonometric polynomials
  have hspan : ∀ ψ ∈ Submodule.span ℂ (range (mFourier (d := Fin d))),
      ∫ x, ψ x ∂μ.toMeasure = ∫ x, ψ x * f x := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      have h1 := hcoef (-n)
      rw [RieszPoincare.Providers.Ann.mFourierCoeff_eq, neg_neg] at h1
      rw [h1, measFourier, neg_neg]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [ContinuousMap.add_apply, add_mul]
      rw [integral_add (hintμ x) (hintμ y), integral_add (hint x) (hint y), hx, hy]
    | smul a x _ hx =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, integral_const_mul, hx]
  -- density
  set M : ℝ := ∫ x, ‖f x‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hφmem : φ ∈ closure (Submodule.span ℂ (range (mFourier (d := Fin d))) :
      Set C(UnitAddTorus (Fin d), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  have hle : ∀ δ : ℝ, 0 < δ →
      ‖∫ x, φ x ∂μ.toMeasure - ∫ x, φ x * f x‖ ≤ δ * (1 + M) := by
    intro δ hδ
    obtain ⟨b, hb, hφb⟩ := Metric.mem_closure_iff.1 hφmem δ hδ
    have hpt : ∀ x, ‖φ x - b x‖ ≤ δ := fun x => by
      rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist x).trans hφb.le
    have e1 : ∫ x, φ x ∂μ.toMeasure - ∫ x, φ x * f x =
        ∫ x, (φ x - b x) ∂μ.toMeasure - ∫ x, (φ x - b x) * f x := by
      have e2 : ∫ x, (φ x - b x) * f x = (∫ x, φ x * f x) - ∫ x, b x * f x := by
        simp_rw [sub_mul]; exact integral_sub (hint φ) (hint b)
      rw [integral_sub (hintμ φ) (hintμ b), e2, hspan b hb]
      ring
    rw [e1]
    have h1 : ‖∫ x, (φ x - b x) ∂μ.toMeasure‖ ≤ δ := by
      have := norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (C := δ)
        (Eventually.of_forall hpt)
      simpa using this
    have h2 : ‖∫ x, (φ x - b x) * f x‖ ≤ δ * M := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hf1.norm.const_mul δ) (Eventually.of_forall fun x => ?_)
      show ‖(φ x - b x) * f x‖ ≤ δ * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hpt x) (norm_nonneg _)
    calc _ ≤ ‖∫ x, (φ x - b x) ∂μ.toMeasure‖ + ‖∫ x, (φ x - b x) * f x‖ := norm_sub_le _ _
      _ ≤ δ + δ * M := add_le_add h1 h2
      _ = δ * (1 + M) := by ring
  by_contra hne
  have hpos : 0 < ‖∫ x, φ x ∂μ.toMeasure - ∫ x, φ x * f x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have := hle (‖∫ x, φ x ∂μ.toMeasure - ∫ x, φ x * f x‖ / (2 * (1 + M))) (by positivity)
  have h2 : ‖∫ x, φ x ∂μ.toMeasure - ∫ x, φ x * f x‖ / (2 * (1 + M)) * (1 + M) =
      ‖∫ x, φ x ∂μ.toMeasure - ∫ x, φ x * f x‖ / 2 := by
    field_simp
  rw [h2] at this
  linarith

/-- **Density**: if `f ∈ L²` has the Fourier coefficients of the probability `μ`, then `μ` has a
nonnegative `L²` density (the positive part of `Re f`). -/
theorem isDensity_of_coeff (μ : EmpSpace d) {f : UnitAddTorus (Fin d) → ℂ}
    (hfm : StronglyMeasurable f) (hf : MemLp f 2)
    (hcoef : ∀ ℓ, mFourierCoeff f ℓ = measFourier μ.toMeasure ℓ) :
    ∃ ρ : UnitAddTorus (Fin d) → ℝ, IsDensity μ ρ ∧ MemLp ρ 2 := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  set m : Measure (UnitAddTorus (Fin d)) := volume
  have hf1 : Integrable f := hf.integrable (by norm_num)
  set ρ0 : UnitAddTorus (Fin d) → ℝ := fun x => (f x).re with hρ0
  have hρ0m : Measurable ρ0 := Complex.measurable_re.comp hfm.measurable
  have hρ0i : Integrable ρ0 := hf1.re
  set ρp : UnitAddTorus (Fin d) → ℝ := fun x => max (ρ0 x) 0 with hρp
  set ρn : UnitAddTorus (Fin d) → ℝ := fun x => max (-ρ0 x) 0 with hρn
  have hρpm : Measurable ρp := hρ0m.max measurable_const
  have hρnm : Measurable ρn := hρ0m.neg.max measurable_const
  have hρpi : Integrable ρp := hρ0i.pos_part
  have hρni : Integrable ρn := hρ0i.neg_part
  have hsplit : ∀ x, ρ0 x + ρn x = ρp x := fun x => by
    simp only [ρp, ρn]
    rcases le_total 0 (ρ0 x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  -- real continuous tests
  have hreal : ∀ h : UnitAddTorus (Fin d) →ᵇ ℝ, ∫ x, h x ∂μ.toMeasure = ∫ x, h x * ρ0 x := by
    intro h
    have hB := integral_eq_of_coeff μ hf hcoef
      ⟨fun x => (h x : ℂ), Complex.continuous_ofReal.comp h.continuous⟩
    simp only [ContinuousMap.coe_mk] at hB
    have hi : Integrable (fun x => (h x : ℂ) * f x) :=
      hf1.bdd_mul (Complex.continuous_ofReal.comp h.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Complex.norm_real]; exact h.norm_coe_le_norm x)
    have := congrArg Complex.re hB
    have hre := integral_re hi
    simp only [RCLike.re_to_complex] at hre
    rw [integral_complex_ofReal, Complex.ofReal_re, ← hre] at this
    rw [this]
    congr 1; funext x
    simp [ρ0, Complex.mul_re]
  have hfinp : IsFiniteMeasure (m.withDensity fun x => ENNReal.ofReal (ρp x)) :=
    isFiniteMeasure_withDensity_ofReal hρpi.2
  have hfinn : IsFiniteMeasure (m.withDensity fun x => ENNReal.ofReal (ρn x)) :=
    isFiniteMeasure_withDensity_ofReal hρni.2
  have hwd : ∀ (r : UnitAddTorus (Fin d) → ℝ), Measurable r → (∀ x, 0 ≤ r x) →
      ∀ h : UnitAddTorus (Fin d) → ℝ,
      ∫ x, h x ∂(m.withDensity fun x => ENNReal.ofReal (r x)) = ∫ x, r x * h x := by
    intro r hr hr0 h
    have := integral_withDensity_eq_integral_smul (μ := m) (f := fun x => (r x).toNNReal)
      hr.real_toNNReal h
    change ∫ x, h x ∂(m.withDensity fun x => ((r x).toNNReal : ℝ≥0∞)) = _
    rw [this]
    congr 1; funext x
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hr0 x), smul_eq_mul]
  have heq : μ.toMeasure + m.withDensity (fun x => ENNReal.ofReal (ρn x)) =
      m.withDensity (fun x => ENNReal.ofReal (ρp x)) := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun h => ?_
    rw [integral_add_measure (h.integrable _) (h.integrable _),
      hwd ρn hρnm (fun x => le_max_right _ _), hwd ρp hρpm (fun x => le_max_right _ _), hreal h]
    have hi1 : Integrable (fun x => h x * ρ0 x) :=
      hρ0i.bdd_mul h.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => h.norm_coe_le_norm x)
    have hi2 : Integrable (fun x => ρn x * h x) :=
      hρni.mul_bdd h.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => h.norm_coe_le_norm x)
    rw [← integral_add hi1 hi2]
    congr 1; funext x
    rw [← hsplit x]; ring
  -- the negative part vanishes
  set S : Set (UnitAddTorus (Fin d)) := {x | ρ0 x < 0}
  have hS : MeasurableSet S := measurableSet_lt hρ0m measurable_const
  have hpS : (m.withDensity fun x => ENNReal.ofReal (ρp x)) S = 0 := by
    rw [withDensity_apply _ hS]
    refine (setLIntegral_congr_fun hS fun x hx => ?_).trans (lintegral_zero)
    have hx' : ρ0 x < 0 := hx
    simp only [ρp, max_eq_right (le_of_lt hx'), ENNReal.ofReal_zero]
  have hnS : (m.withDensity fun x => ENNReal.ofReal (ρn x)) S = 0 := by
    have h1 := congrArg (fun ν : Measure (UnitAddTorus (Fin d)) => ν S) heq
    simp only [Measure.add_apply, hpS] at h1
    exact le_antisymm (h1 ▸ le_add_self) bot_le
  have hn0 : m.withDensity (fun x => ENNReal.ofReal (ρn x)) = 0 := by
    rw [← Measure.measure_univ_eq_zero, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    rw [withDensity_apply _ hS] at hnS
    rw [← hnS, ← lintegral_indicator hS]
    congr 1; funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp only [hx, not_false_eq_true, indicator_of_notMem]
      have : ¬ ρ0 x < 0 := hx
      simp only [ρn, max_eq_right (by linarith : -ρ0 x ≤ 0), ENNReal.ofReal_zero]
  rw [hn0, add_zero] at heq
  refine ⟨ρp, ⟨hρpm, fun x => le_max_right _ _, heq⟩, ?_⟩
  refine hf.re.mono hρpm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have e : RCLike.re (f x) = ρ0 x := rfl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, e]
  rcases le_total 0 (ρ0 x) with h | h
  · rw [show ρp x = ρ0 x from max_eq_left h]
  · rw [show ρp x = 0 from max_eq_right h, abs_zero]; exact abs_nonneg _

/-- Coefficients of a density. -/
theorem mFourierCoeff_of_isDensity {μ : EmpSpace d} {ρ : UnitAddTorus (Fin d) → ℝ}
    (hρ : IsDensity μ ρ) (ℓ : Fin d → ℤ) :
    mFourierCoeff (fun x => (ρ x : ℂ)) ℓ = measFourier μ.toMeasure ℓ := by
  obtain ⟨hm, h0, hμ⟩ := hρ
  rw [RieszPoincare.Providers.Ann.mFourierCoeff_eq, measFourier, hμ]
  have := integral_withDensity_eq_integral_smul (μ := (volume : Measure (UnitAddTorus (Fin d))))
    (f := fun x => (ρ x).toNNReal) hm.real_toNNReal (fun x => mFourier (-ℓ) x)
  change _ = ∫ x, mFourier (-ℓ) x ∂(volume.withDensity fun x => ((ρ x).toNNReal : ℝ≥0∞))
  rw [this]
  congr 1; funext x
  rw [NNReal.smul_def, Real.coe_toNNReal _ (h0 x), Complex.real_smul, mul_comm]

end RieszPoincare.Providers.SmoothCase.MBZeroDens
