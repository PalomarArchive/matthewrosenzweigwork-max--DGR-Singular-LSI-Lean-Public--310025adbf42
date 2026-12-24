module

/-
Pointwise formula for `A†` and hence for the generator (App. A, L4403–L4406):
`(A† v)(X) = ∫ b(X,z) v(X,z) dσ(z)`, so
`L_i f(X) = ∫ b(X,z) [f(X^{i→z}) - f(X)] dσ(z)` for `P*`-a.e. `X`.
-/
public import RieszPoincare.Providers.PeriodicBulk.OperatorFormulas
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

set_option autoImplicit false

namespace RieszPoincare.Providers.PeriodicBulk

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Jensen-type bound: `(∫ b g)² ≤ ∫ b g²` for `0 ≤ b ≤ 1` and a probability measure. -/
lemma sq_integral_mul_le {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    (c : β → ℝ) (g : β → ℝ) (hc : Measurable c) (hg : Measurable g) (hc0 : ∀ z, 0 ≤ c z)
    (hc1 : ∀ z, c z ≤ 1) (hint : Integrable (fun z => c z * g z ^ 2) ν) :
    (∫ z, c z * g z ∂ν) ^ 2 ≤ ∫ z, c z * g z ^ 2 ∂ν := by
  have hle : ∀ z, (c z * g z) ^ 2 ≤ c z * g z ^ 2 := by
    intro z
    have : c z ^ 2 ≤ c z := by nlinarith [hc0 z, hc1 z]
    calc (c z * g z) ^ 2 = c z ^ 2 * g z ^ 2 := by ring
      _ ≤ c z * g z ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hmeas : AEStronglyMeasurable (fun z => c z * g z) ν :=
    (hc.mul hg).aestronglyMeasurable
  have hsq : Integrable (fun z => (c z * g z) ^ 2) ν :=
    hint.mono (hmeas.pow 2) (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (mul_nonneg (hc0 z) (sq_nonneg _))]
      exact hle z)
  have hmem : MemLp (fun z => c z * g z) 2 ν := (memLp_two_iff_integrable_sq hmeas).2 hsq
  have hv := variance_nonneg (fun z => c z * g z) ν
  rw [variance_eq_sub hmem] at hv
  have h2 : ∫ z, (c z * g z) ^ 2 ∂ν ≤ ∫ z, c z * g z ^ 2 ∂ν :=
    integral_mono hsq hint hle
  simp only [Pi.pow_apply] at hv
  linarith

section Model

variable (σ : Measure Ω) [IsProbabilityMeasure σ] (ρ : (Fin N → Ω) → ℝ)
  (b : (Fin N → Ω) × Ω → ℝ)
  (hρm : Measurable ρ) (hbm : Measurable b) (hρ0 : ∀ X, 0 ≤ ρ X) (hb1 : ∀ p, b p ≤ 1)
  (hbal : ∀ i : Fin N, ∀ p, ρ (exch i p).1 * b (exch i p) = ρ p.1 * b p)

omit [IsProbabilityMeasure σ] in
include hρm hρ0 in
lemma inner_Pstar (u v : Lp ℝ 2 (Pstar σ ρ)) (U' V' : (Fin N → Ω) → ℝ)
    (hu : (u : _ → ℝ) =ᵐ[Pstar σ ρ] U') (hv : (v : _ → ℝ) =ᵐ[Pstar σ ρ] V') :
    ⟪u, v⟫_ℝ = ∫ X, ρ X * (U' X * V' X) ∂(Measure.pi fun _ : Fin N => σ) := by
  rw [MeasureTheory.L2.inner_def]
  have : ∫ X, ⟪(u : _ → ℝ) X, (v : _ → ℝ) X⟫_ℝ ∂(Pstar σ ρ) =
      ∫ X, U' X * V' X ∂(Pstar σ ρ) := by
    refine integral_congr_ae ?_
    filter_upwards [hu, hv] with p h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    simp [mul_comm]
  rw [this, Pstar, integral_withDensity_ofReal _ hρm hρ0]

/-- The candidate `φ(X) = ∫ b(X,z) V(X,z) dσ(z)`. -/
noncomputable def adjPhi (V : (Fin N → Ω) × Ω → ℝ) (X : Fin N → Ω) : ℝ :=
  ∫ z, b (X, z) * V (X, z) ∂σ

include hbm in
lemma stronglyMeasurable_adjPhi (V : (Fin N → Ω) × Ω → ℝ) (hVm : Measurable V) :
    StronglyMeasurable (adjPhi σ b V) :=
  (hbm.mul hVm).stronglyMeasurable.integral_prod_right'

include hρm hbm hρ0 hb1 in
/-- `φ ∈ L²(P*)` with `∫ ρ φ² ≤ ∫ ρ b V²`. -/
lemma memLp_adjPhi (hb0 : ∀ p, 0 ≤ b p) (V : (Fin N → Ω) × Ω → ℝ) (hVm : Measurable V)
    (hVint : Integrable (fun p => ρ p.1 * b p * V p ^ 2)
      ((Measure.pi fun _ : Fin N => σ).prod σ)) :
    MemLp (adjPhi σ b V) 2 (Pstar σ ρ) := by
  set π := Measure.pi fun _ : Fin N => σ
  have hmeas := (stronglyMeasurable_adjPhi σ b hbm V hVm)
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable, Pstar,
    integrable_withDensity_ofReal _ hρm hρ0]
  refine ⟨(hρm.mul (hmeas.measurable.pow_const 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun X =>
    mul_nonneg (hρ0 X) (sq_nonneg _))]
  have hpt : ∀ X, ENNReal.ofReal (ρ X * adjPhi σ b V X ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal (ρ X * b (X, z) * V (X, z) ^ 2) ∂σ := by
    intro X
    by_cases hint : Integrable (fun z => b (X, z) * V (X, z) ^ 2) σ
    · have hJ := sq_integral_mul_le σ (fun z => b (X, z)) (fun z => V (X, z))
        (hbm.comp measurable_prodMk_left) (hVm.comp measurable_prodMk_left)
        (fun z => hb0 _) (fun z => hb1 _) hint
      simp_rw [mul_assoc (ρ X)]
      rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul (ρ X)) ?_]
      · refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hJ (hρ0 X)
      · exact Filter.Eventually.of_forall fun z =>
          mul_nonneg (hρ0 X) (mul_nonneg (hb0 _) (sq_nonneg _))
    · by_cases hρX : ρ X = 0
      · simp [hρX]
      · have hpos : 0 < ρ X := lt_of_le_of_ne (hρ0 X) (Ne.symm hρX)
        have htop : ∫⁻ z, ENNReal.ofReal (b (X, z) * V (X, z) ^ 2) ∂σ = ∞ := by
          by_contra hne
          apply hint
          refine ⟨((hbm.comp measurable_prodMk_left).mul
            ((hVm.comp measurable_prodMk_left).pow_const 2)).aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z =>
            mul_nonneg (hb0 _) (sq_nonneg _))]
          exact lt_top_iff_ne_top.2 hne
        have : ∫⁻ z, ENNReal.ofReal (ρ X * b (X, z) * V (X, z) ^ 2) ∂σ = ∞ := by
          simp_rw [mul_assoc, ENNReal.ofReal_mul (hρ0 X)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, htop]
          exact ENNReal.mul_top (by simpa using hpos)
        rw [this]; exact le_top
  calc ∫⁻ X, ENNReal.ofReal (ρ X * adjPhi σ b V X ^ 2) ∂π
      ≤ ∫⁻ X, ∫⁻ z, ENNReal.ofReal (ρ X * b (X, z) * V (X, z) ^ 2) ∂σ ∂π := lintegral_mono hpt
    _ = ∫⁻ p, ENNReal.ofReal (ρ p.1 * b p * V p ^ 2) ∂(π.prod σ) := by
        exact (lintegral_prod (fun p => ENNReal.ofReal (ρ p.1 * b p * V p ^ 2))
          (by exact (ENNReal.measurable_ofReal.comp
            (((hρm.comp measurable_fst).mul hbm).mul (hVm.pow_const 2))).aemeasurable)).symm
    _ < ∞ := hVint.lintegral_lt_top

/-- **Adjoint formula**: `(A† v)(X) = ∫ b(X,z) V(X,z) dσ(z)` `P*`-a.e. -/
theorem adjoint_liftA_formula (hb0 : ∀ p, 0 ≤ b p) (v : Lp ℝ 2 (Wmeas σ ρ b))
    (V : (Fin N → Ω) × Ω → ℝ) (hVm : Measurable V) (hV : (v : _ → ℝ) =ᵐ[Wmeas σ ρ b] V) :
    (ContinuousLinearMap.adjoint (liftA σ ρ b hρm hbm hρ0 hb1) v : _ → ℝ) =ᵐ[Pstar σ ρ]
      adjPhi σ b V := by
  set π := Measure.pi fun _ : Fin N => σ
  have hdm : Measurable fun p : (Fin N → Ω) × Ω => ρ p.1 * b p := (hρm.comp measurable_fst).mul hbm
  have hd0 : ∀ p : (Fin N → Ω) × Ω, 0 ≤ ρ p.1 * b p := fun p => mul_nonneg (hρ0 _) (hb0 _)
  -- `V ∈ L²(W)`
  have hVint : Integrable (fun p => ρ p.1 * b p * V p ^ 2) (π.prod σ) := by
    have h1 : Integrable (fun p => V p ^ 2) (Wmeas σ ρ b) :=
      ((Lp.memLp v).ae_eq hV).integrable_sq
    rw [Wmeas, integrable_withDensity_ofReal _ hdm hd0] at h1
    exact h1
  have hmem := memLp_adjPhi σ ρ b hρm hbm hρ0 hb1 hb0 V hVm hVint
  refine (Filter.EventuallyEq.trans ?_ (hmem.coeFn_toLp))
  suffices hEq : ContinuousLinearMap.adjoint (liftA σ ρ b hρm hbm hρ0 hb1) v = hmem.toLp _ by
    rw [hEq]
  refine ext_inner_right ℝ fun h => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  set H := (Lp.aestronglyMeasurable h).mk
  have hHm : Measurable H := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable
  have hH : (h : _ → ℝ) =ᵐ[Pstar σ ρ] H := (Lp.aestronglyMeasurable h).ae_eq_mk
  rw [inner_Wmeas σ ρ b hρm hbm hρ0 hb0 _ _ V (fun p => H p.1) hV
      (coeFn_liftA_rep σ ρ b hρm hbm hρ0 hb1 h H hH),
    inner_Pstar σ ρ hρm hρ0 _ _ (adjPhi σ b V) H hmem.coeFn_toLp hH]
  -- Fubini
  have hint : Integrable (fun p => ρ p.1 * b p * (V p * H p.1)) (π.prod σ) := by
    have h1 : Integrable (fun p => V p * H p.1) (Wmeas σ ρ b) := by
      have := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) v (liftA σ ρ b hρm hbm hρ0 hb1 h)
      refine this.congr ?_
      filter_upwards [hV, coeFn_liftA_rep σ ρ b hρm hbm hρ0 hb1 h H hH] with p h1 h2
      rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
      simp [mul_comm]
    rw [Wmeas, integrable_withDensity_ofReal _ hdm hd0] at h1
    exact h1
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp only [adjPhi]
  rw [mul_comm (∫ z, b (X, z) * V (X, z) ∂σ) (H X), ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  ring

/-- **Pointwise generator**: `L_i f(X) = ∫ b(X,z)[F(X^{i→z}) - F(X)] dσ(z)`, `P*`-a.e. -/
theorem Lop_apply_formula (hb0 : ∀ p, 0 ≤ b p) (i : Fin N) (f : Lp ℝ 2 (Pstar σ ρ))
    (F : (Fin N → Ω) → ℝ) (hFm : Measurable F) (hF : (f : _ → ℝ) =ᵐ[Pstar σ ρ] F) :
    (Lop σ ρ b hρm hbm hρ0 hb1 hbal i f : _ → ℝ) =ᵐ[Pstar σ ρ]
      fun X => ∫ z, b (X, z) * (F (Function.update X i z) - F X) ∂σ := by
  have hV : (exchU σ ρ b hbal i (liftA σ ρ b hρm hbm hρ0 hb1 f) -
      liftA σ ρ b hρm hbm hρ0 hb1 f : _ → ℝ) =ᵐ[Wmeas σ ρ b]
        fun p => F (exch i p).1 - F p.1 := by
    filter_upwards [Lp.coeFn_sub (exchU σ ρ b hbal i (liftA σ ρ b hρm hbm hρ0 hb1 f))
        (liftA σ ρ b hρm hbm hρ0 hb1 f),
      coeFn_exchU_liftA_rep σ ρ b hρm hbm hρ0 hb1 hbal i f F hF,
      coeFn_liftA_rep σ ρ b hρm hbm hρ0 hb1 f F hF] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hVm : Measurable fun p : (Fin N → Ω) × Ω => F (exch i p).1 - F p.1 :=
    (hFm.comp ((measurable_exch i).fst)).sub (hFm.comp measurable_fst)
  have := adjoint_liftA_formula σ ρ b hρm hbm hρ0 hb1 hb0 _ _ hVm hV
  simp only [Lop, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply]
  filter_upwards [this] with X hX
  rw [hX]
  rfl

end Model

end RieszPoincare.Providers.PeriodicBulk
