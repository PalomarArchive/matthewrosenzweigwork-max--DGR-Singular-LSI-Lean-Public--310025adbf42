import RieszPoincare.Providers.EuclidStationary.ConstOfWeakGrad
import RieszPoincare.Providers.EuclidStationary.WellGradient
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# The first-order equation without interaction: `ρ = c e^{-V}`

Source: `pr:macroeu#desymmetrized-equation` at `β = 0` ("also at `β = 0` with the interaction
omitted", L2829–L2830) and `pr:macroeu#log-density-fixed-point` at `β = 0` (L2831–L2857).

Proof-route deviation (recorded): instead of the chain rule for `log(ρ+ε)`, the anchored ball
Poincaré inequality and weak `H¹` compactness, at `β = 0` we test the weak equation
`∫ ρ (∂_w ψ − ψ ∂_w V) = 0` with `ψ = e^{V_k} φ`, where `V_k` are the given smooth wells, and
pass to the limit by dominated convergence (`DV_k → DV` at every differentiability point of `V`,
`WellGradient.lean`; `V` is differentiable a.e. by Rademacher).  This gives
`∫ (∂_w φ) e^{V} ρ = 0`, so `e^{V} ρ` has zero weak gradient and is a.e. constant
(`ConstOfWeakGrad.lean`).
-/

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace ContDiff

namespace RieszPoincare.EuclidStationary

open RieszPoincare.EuclidMacro RieszPoincare.WholeTail RieszPoincare.EuclidMacroCore

variable {d : ℕ} {lam Lam C₀ : ℝ} {Vs : ℕ → OneParticle d → ℝ} {V : OneParticle d → ℝ}

/-- `div (ψ w) = ∂_w ψ`. -/
lemma divergence_smul_const {ψ : OneParticle d → ℝ} (hψ : Differentiable ℝ ψ)
    (w x : OneParticle d) :
    divergence (fun y => ψ y • w) x = fderiv ℝ ψ x w := by
  unfold divergence
  rw [fderiv_smul_const (hψ x) w]
  simp only [ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w]
  simp [map_sum, mul_comm]

/-- The scalar form of the identified first-order equation at `β = 0`, against Lebesgue measure
with the density `ρ = dμ/dx`. -/
theorem weakEq_of_firstOrder_zero {s b : ℝ} (μ : Measure (OneParticle d)) [IsFiniteMeasure μ]
    (hac : μ ≪ volume)
    (hFO : ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      FirstOrderEq s b 0 V v μ)
    (ψ : OneParticle d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ)
    (w : OneParticle d) :
    ∫ x, (μ.rnDeriv volume x).toReal * (fderiv ℝ ψ x w - ψ x * fderiv ℝ V x w) = 0 := by
  have hv : ContDiff ℝ ∞ (fun y => ψ y • w) := hψ.smul contDiff_const
  have hvs : HasCompactSupport (fun y => ψ y • w) := by
    change HasCompactSupport (ψ • fun _ : OneParticle d => w)
    exact hψs.smul_right
  have h := hFO _ hv hvs
  unfold FirstOrderEq at h
  rw [zero_div, zero_mul] at h
  rw [integral_toReal_rnDeriv_mul hac, ← h]
  congr 1
  ext x
  rw [divergence_smul_const (hψ.differentiable (by simp)), real_inner_smul_left,
    fderiv_apply_eq_inner_gradient V x w, real_inner_comm]

/-- Elementary bound used for dominated convergence. -/
lemma abs_mul_add_mul_sub_le {e E p P q Q a b A : ℝ} (he0 : 0 ≤ e) (heE : e ≤ E)
    (hp : |p| ≤ P) (hq : |q| ≤ Q) (ha : |a| ≤ A) (hb : |b| ≤ A) :
    |e * (p + q * (a - b))| ≤ E * (P + Q * (2 * A)) := by
  have hab : |a - b| ≤ 2 * A := by
    have h1 := abs_le.1 ha
    have h2 := abs_le.1 hb
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hQ : 0 ≤ Q := (abs_nonneg q).trans hq
  have h1 : |p + q * (a - b)| ≤ P + Q * (2 * A) := by
    calc |p + q * (a - b)| ≤ |p| + |q * (a - b)| := abs_add_le _ _
      _ = |p| + |q| * |a - b| := by rw [abs_mul]
      _ ≤ P + Q * (2 * A) := add_le_add hp (mul_le_mul hq hab (abs_nonneg _) hQ)
  rw [abs_mul, abs_of_nonneg he0]
  exact mul_le_mul heE h1 (abs_nonneg _) (he0.trans heE)

/-- **Weak equation for `e^{V} ρ`**: `∫ (∂_w φ) e^{V} ρ = 0`. -/
theorem weakEq_exp (hW : WellSeq lam Lam C₀ Vs V) {ρ : OneParticle d → ℝ}
    (hρm : Measurable ρ) (hρi : Integrable ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hEq : ∀ ψ : OneParticle d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ w : OneParticle d, ∫ x, ρ x * (fderiv ℝ ψ x w - ψ x * fderiv ℝ V x w) = 0)
    (φ : OneParticle d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (w : OneParticle d) :
    ∫ x, fderiv ℝ φ x w * (Real.exp (V x) * ρ x) = 0 := by
  have hW' := hW
  obtain ⟨hlam, hLam, hC₀, hVs, hH, hrad, h0, -⟩ := hW'
  set G := Real.sqrt (2 * Lam * wellA1 lam Lam C₀) with hGdef
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  set L := wellGradConst lam Lam C₀
  have hL : 0 ≤ L := wellGradConst_nonneg _ _ _
  set F : ℕ → OneParticle d → ℝ := fun k x =>
    ρ x * (Real.exp (Vs k x) * (fderiv ℝ φ x w + φ x * (fderiv ℝ (Vs k) x w - fderiv ℝ V x w)))
    with hFdef
  -- each `∫ F k` vanishes
  have hFk : ∀ k, ∫ x, F k x = 0 := by
    intro k
    have hVk : ContDiff ℝ ∞ (Vs k) := hVs k
    have hψc : ContDiff ℝ ∞ (fun x => Real.exp (Vs k x) * φ x) := hVk.exp.mul hφ
    have hψs : HasCompactSupport (fun x => Real.exp (Vs k x) * φ x) := by
      change HasCompactSupport ((fun x => Real.exp (Vs k x)) * φ)
      exact hφs.mul_left
    have hd : ∀ x, fderiv ℝ (fun x => Real.exp (Vs k x) * φ x) x w =
        Real.exp (Vs k x) * fderiv ℝ φ x w + φ x * (Real.exp (Vs k x) * fderiv ℝ (Vs k) x w) := by
      intro x
      have h1 : HasFDerivAt (fun x => Real.exp (Vs k x))
          (Real.exp (Vs k x) • fderiv ℝ (Vs k) x) x :=
        ((hVk.differentiable (by simp)).differentiableAt.hasFDerivAt).exp
      have h2 : HasFDerivAt φ (fderiv ℝ φ x) x :=
        (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h3 : HasFDerivAt (fun x => Real.exp (Vs k x) * φ x)
          (Real.exp (Vs k x) • fderiv ℝ φ x + φ x • (Real.exp (Vs k x) • fderiv ℝ (Vs k) x)) x :=
        h1.mul h2
      rw [h3.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    calc ∫ x, F k x
        = ∫ x, ρ x * (fderiv ℝ (fun x => Real.exp (Vs k x) * φ x) x w -
            (Real.exp (Vs k x) * φ x) * fderiv ℝ V x w) := by
          congr 1
          ext x
          rw [hd x]
          simp only [F]
          ring
      _ = 0 := hEq _ hψc hψs w
  -- bounds
  obtain ⟨R₀, hR₀⟩ := hφs.isCompact.isBounded.subset_closedBall 0
  set R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hsub : tsupport φ ⊆ closedBall (0 : OneParticle d) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨Cd, hCd⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hφs.fderiv (𝕜 := ℝ))
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφs
  set E := Real.exp (G * R + Lam / 2 * R ^ 2)
  set B := E * (Cd * ‖w‖ + Cφ * (2 * (L * (1 + R) * ‖w‖)))
  have hB : 0 ≤ B := by
    have hCd0 : 0 ≤ Cd := (norm_nonneg _).trans (hCd 0)
    have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
    positivity
  have hbound : ∀ k x, ‖F k x‖ ≤ B * ρ x := by
    intro k x
    by_cases hx : x ∈ tsupport φ
    · have hxR : ‖x‖ ≤ R := by simpa using hsub hx
      have hbr : bracket x ≤ 1 + R := (bracket_le_one_add x).trans (by linarith)
      have hexp : Real.exp (Vs k x) ≤ E := by
        rw [Real.exp_le_exp]
        have := le_quadratic (hVs k) hlam hLam hC₀ (hH k) (hrad k) (h0 k) x
        have h2 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hxR 2
        nlinarith [mul_le_mul_of_nonneg_left hxR hG]
      have hp : |fderiv ℝ φ x w| ≤ Cd * ‖w‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ φ x).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hCd x) (norm_nonneg w))
      have hq : |φ x| ≤ Cφ := by rw [← Real.norm_eq_abs]; exact hCφ x
      have hgrad : ∀ T : OneParticle d →L[ℝ] ℝ, ‖T‖ ≤ L * bracket x →
          |T w| ≤ L * (1 + R) * ‖w‖ := by
        intro T hT
        rw [← Real.norm_eq_abs]
        refine (T.le_opNorm w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
        exact hT.trans (mul_le_mul_of_nonneg_left hbr hL)
      have ha := hgrad _ (wellSeq_fderiv_le hW k x)
      have hb := hgrad _ (limitWell_fderiv_le hW x)
      have := abs_mul_add_mul_sub_le (Real.exp_pos (Vs k x)).le hexp hp hq ha hb
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 x)]
      rw [← abs_mul] at *
      calc ρ x * |Real.exp (Vs k x) * (fderiv ℝ φ x w + φ x * (fderiv ℝ (Vs k) x w -
              fderiv ℝ V x w))| ≤ ρ x * B := mul_le_mul_of_nonneg_left this (hρ0 x)
        _ = B * ρ x := mul_comm _ _
    · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hdφ : fderiv ℝ φ x = 0 := by
        by_contra hne
        exact hx (support_fderiv_subset (𝕜 := ℝ) hne)
      simp only [F, hφx, hdφ, ContinuousLinearMap.zero_apply, zero_mul, zero_add, mul_zero,
        norm_zero]
      exact mul_nonneg hB (hρ0 x)
  -- measurability
  have hmeas : ∀ k, Measurable (F k) := by
    intro k
    have h1 : Measurable fun x => fderiv ℝ φ x w := measurable_fderiv_apply_const ℝ φ w
    have h2 : Measurable fun x => fderiv ℝ (Vs k) x w := measurable_fderiv_apply_const ℝ _ w
    have h3 : Measurable fun x => fderiv ℝ V x w := measurable_fderiv_apply_const ℝ V w
    have h4 : Measurable fun x => Real.exp (Vs k x) :=
      ((hVs k).continuous.measurable).exp
    exact hρm.mul (h4.mul (h1.add (hφ.continuous.measurable.mul (h2.sub h3))))
  -- pointwise limit
  have hlim : ∀ᵐ x ∂(volume : Measure (OneParticle d)), Tendsto (fun k => F k x) atTop
      (𝓝 (ρ x * (Real.exp (V x) * (fderiv ℝ φ x w + φ x * (fderiv ℝ V x w - fderiv ℝ V x w))))) := by
    filter_upwards [limitWell_ae_differentiableAt hW] with x hx
    have hd : Tendsto (fun k => fderiv ℝ (Vs k) x w) atTop (𝓝 (fderiv ℝ V x w)) :=
      ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
        (limitWell_fderiv_tendsto hW hx)
    have he : Tendsto (fun k => Real.exp (Vs k x)) atTop (𝓝 (Real.exp (V x))) :=
      (Real.continuous_exp.tendsto _).comp (wellSeq_tendsto hW x)
    exact tendsto_const_nhds.mul (he.mul (tendsto_const_nhds.add
      (tendsto_const_nhds.mul (hd.sub tendsto_const_nhds))))
  have hT := tendsto_integral_of_dominated_convergence (fun x => B * ρ x)
    (fun k => (hmeas k).aestronglyMeasurable) (hρi.const_mul B)
    (fun k => Eventually.of_forall (hbound k)) hlim
  simp only [hFk] at hT
  have h0' := tendsto_nhds_unique hT tendsto_const_nhds
  rw [← h0']
  congr 1
  ext x
  ring

/-- **`β = 0`: `ρ = c e^{-V}` a.e.** for the density of an absolutely continuous finite measure
satisfying the identified first-order equation with `β = 0`. -/
theorem density_eq_const_mul_exp_zero {s b : ℝ} (hW : WellSeq lam Lam C₀ Vs V)
    (μ : Measure (OneParticle d)) [IsFiniteMeasure μ] (hac : μ ≪ volume)
    (hFO : ∀ v : OneParticle d → OneParticle d, ContDiff ℝ ∞ v → HasCompactSupport v →
      FirstOrderEq s b 0 V v μ) :
    ∃ c : ℝ, (fun x => (μ.rnDeriv volume x).toReal) =ᵐ[volume]
      fun x => c * Real.exp (-V x) := by
  set ρ : OneParticle d → ℝ := fun x => (μ.rnDeriv volume x).toReal
  have hρm : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hρi : Integrable ρ := Measure.integrable_toReal_rnDeriv
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => ENNReal.toReal_nonneg
  have hVc : Continuous V := limitWell_continuous hW
  have hloc : LocallyIntegrable (fun x => Real.exp (V x) * ρ x) volume := by
    rw [← locallyIntegrableOn_univ]
    exact (hρi.locallyIntegrable.locallyIntegrableOn univ).continuousOn_mul
      (hVc.rexp.continuousOn) isClosed_univ.isLocallyClosed
  obtain ⟨c, hc⟩ := ae_eq_const_of_weakFDeriv_eq_zero hloc fun φ hφ hφs w =>
    weakEq_exp hW hρm hρi hρ0 (weakEq_of_firstOrder_zero μ hac hFO) φ hφ hφs w
  refine ⟨c, ?_⟩
  filter_upwards [hc] with x hx
  have hx' : Real.exp (V x) * ρ x = c := hx
  rw [Real.exp_neg, ← hx']
  field_simp

end RieszPoincare.EuclidStationary
