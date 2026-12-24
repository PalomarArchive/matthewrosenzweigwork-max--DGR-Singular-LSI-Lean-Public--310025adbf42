module

public import Tablet.ProbabilityMapCompat

public import RieszPoincare.Providers.TorusKernel.TorusTools
public import Tablet.BackgroundPairMean

@[expose] public section

/-!
# `pr:tag#torus`: the marginal of a tagged particle on the torus

Exact frozen statement `RieszPoincareDraft.pr_tag_torus_DRAFT` (not imported), proved as
`RieszPoincare.Providers.TorusKernel.pr_tag_torus`.

Proof route (source pr:tag L1612–L1674): one-particle insertion with fixed pair coefficient
`θ = β/N` (`Marginal.lean`), two Jensen inequalities, marginal bounds, and the `C_P` comparison
via one-particle smooth periodic tests (`TorusTools.lean`). The kernel well-definedness facts
(measurability, `L¹`, evenness) come from `KernelRegularity.lean` (predecessor
`RieszL1Foundation`), not from `ext:crs` (proof-route deviation).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal
open RieszPoincareDraft

namespace RieszPoincare.Providers.TorusKernel

/-- Marginal bounds for the torus canonical law (exact first conjunct of `pr:tag#torus`), with
the law shown to be a probability measure. -/
theorem torus_marginal_bounds (d : ℕ) (hd : 2 ≤ d) (s a B c K : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) (N : ℕ) (hN : 2 ≤ N) (β : ℝ)
    (hβ : 0 ≤ β) (hβB : β ≤ B) (q : UnitAddTorus (Fin d) → ℝ) (hqm : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1)
    (hc : ∀ x, 0 ≤ RieszKernel d s a 0 x + c)
    (hK : ∀ᵐ x, ∫ y, (RieszKernel d s a 0 (x - y) + c) * q y ≤ K) :
    0 ≤ K ∧
    IsProbabilityMeasure (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) ∧
    ∀ i : Fin N,
      ENNReal.ofReal (Real.exp (-B * K * Real.exp (B * K))) •
          (volume : Measure (UnitAddTorus (Fin d))).withDensity (fun x => ENNReal.ofReal (q x)) ≤
        (CanonicalLaw (N := N) (RieszKernel d s a 0) q β).map (fun X => X i) ∧
      (CanonicalLaw (N := N) (RieszKernel d s a 0) q β).map (fun X => X i) ≤
        ENNReal.ofReal (Real.exp (B * K)) •
          (volume : Measure (UnitAddTorus (Fin d))).withDensity (fun x => ENNReal.ofReal (q x)) := by
  haveI := torus_volume_isProbability d
  obtain ⟨hgm, hgi, hge, -⟩ := rieszKernel_facts d hd s a hs hsd ha
  set g := RieszKernel d s a 0 with hgdef
  set G : UnitAddTorus (Fin d) → ℝ := fun x => g x + c with hGdef
  have hGm : Measurable G := hgm.add_const c
  have hGi : Integrable G (volume : Measure (UnitAddTorus (Fin d))) :=
    hgi.add (integrable_const c)
  set F : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℝ := fun x y => g (x - y) + c with hFdef
  have hFm : Measurable (Function.uncurry F) :=
    (hgm.comp (measurable_fst.sub measurable_snd)).add_const c
  have hF0 : ∀ x y, 0 ≤ F x y := fun x y => hc _
  have hFs : ∀ x y, F x y = F y x := by
    intro x y
    simp only [hFdef]
    rw [← neg_sub y x, hge]
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra h
    rw [integral_undef h] at hq1
    exact zero_ne_one hq1
  have hq1' : ∫⁻ x, ENNReal.ofReal (q x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hqi (Filter.Eventually.of_forall hq0), hq1,
      ENNReal.ofReal_one]
  have hK0 : 0 ≤ K := by
    obtain ⟨x, hx⟩ := hK.exists
    exact (integral_nonneg fun y => mul_nonneg (hc _) (hq0 y)).trans hx
  have hKl : ∀ᵐ y, ∫⁻ x, ENNReal.ofReal (F y x) * ENNReal.ofReal (q x) ≤ ENNReal.ofReal K :=
    torus_K_lintegral G hGm hGi (fun x => hc x) q hqm hq0 hq1' K hK
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  set θ : ℝ := β / ((n + 2 : ℕ) : ℝ) with hθdef
  have hNpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hθ : 0 ≤ θ := div_nonneg hβ hNpos.le
  have hθ1 : θ * (n + 1) ≤ B := by
    have : θ * (n + 1) ≤ β := by
      rw [hθdef, div_mul_eq_mul_div, div_le_iff₀ hNpos]
      push_cast
      nlinarith
    linarith
  have hθ2 : θ * n ≤ B := by
    have : θ * n ≤ θ * (n + 1) := by nlinarith
    linarith
  have hlaw : CanonicalLaw (N := n + 2) g q β =
      NormalizedTilt (Measure.pi fun _ : Fin (n + 2) => (volume : Measure (UnitAddTorus (Fin d))))
        (iW F q θ) := canonicalLaw_eq_tilt g q β c
  have hsmul : ∀ {c₁ c₂ : ℝ≥0∞} (ν : Measure (UnitAddTorus (Fin d))), c₁ ≤ c₂ → c₁ • ν ≤ c₂ • ν := by
    intro c₁ c₂ ν h
    rw [Measure.le_iff]
    intro S _
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right h zero_le
  refine ⟨hK0, ?_, fun i => ?_⟩
  · rw [hlaw]
    exact (tilt_marginal_bounds volume F hFm hF0 hFs q hqm hq0 hq1' θ hθ K hK0 hKl n 0).1
  obtain ⟨-, hlo, hup⟩ := tilt_marginal_bounds volume F hFm hF0 hFs q hqm hq0 hq1' θ hθ K hK0 hKl n i
  rw [hlaw]
  constructor
  · refine le_trans (hsmul _ ?_) hlo
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h1 : Real.exp (θ * n * K) ≤ Real.exp (B * K) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθ2 hK0)
    have h2 : θ * (n + 1) * Real.exp (θ * n * K) * K ≤ B * Real.exp (B * K) * K := by
      have hθn : 0 ≤ θ * (n + 1) := by positivity
      have hB : 0 ≤ B := hβ.trans hβB
      gcongr
    linarith
  · refine le_trans hup (hsmul _ ?_)
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hθ1 hK0

/-- `pr:tag#torus`: exact type of the frozen `RieszPoincareDraft.pr_tag_torus_DRAFT`. -/
theorem pr_tag_torus (d : ℕ) (hd : 2 ≤ d) (s a B c K : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ q : UnitAddTorus (Fin d) → ℝ, Measurable q → (∀ x, 0 ≤ q x) → ∫ x, q x = 1 →
      (∀ x, 0 ≤ RieszKernel d s a 0 x + c) →
      (∀ᵐ x, ∫ y, (RieszKernel d s a 0 (x - y) + c) * q y ≤ K) →
      let P := CanonicalLaw (N := N) (RieszKernel d s a 0) q β
      let ν := (volume : Measure (UnitAddTorus (Fin d))).withDensity (fun x => ENNReal.ofReal (q x))
      (∀ i : Fin N,
        ENNReal.ofReal (Real.exp (-B * K * Real.exp (B * K))) • ν ≤ P.map (fun X => X i) ∧
        P.map (fun X => X i) ≤ ENNReal.ofReal (Real.exp (B * K)) • ν) ∧
      (∀ C : ℝ, 0 ≤ C →
        (∀ f ∈ SmoothCore d N, variance f P ≤ C * ∫ X, ‖CoordinateGradient f X‖ ^ 2 ∂P) →
        ∀ h : UnitAddTorus (Fin d) → ℝ, ContDiff ℝ ∞ (h ∘ torusProj d) →
          variance h ν ≤ Real.exp (B * K * (1 + Real.exp (B * K))) * C *
            ∫ x, ‖gradient (h ∘ torusProj d) (torusRep d x)‖ ^ 2 ∂ν) := by
  intro N hN β hβ hβB q hqm hq0 hq1 hc hK P ν
  obtain ⟨-, hP, hmarg⟩ :=
    torus_marginal_bounds d hd s a B c K hs hsd ha N hN β hβ hβB q hqm hq0 hq1 hc hK
  refine ⟨hmarg, ?_⟩
  intro C hC hPI h hh
  haveI := torus_volume_isProbability d
  haveI : IsProbabilityMeasure P := hP
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra hni
    rw [integral_undef hni] at hq1
    exact zero_ne_one hq1
  haveI : IsProbabilityMeasure ν := ⟨by
    simp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hqi (Filter.Eventually.of_forall hq0), hq1,
      ENNReal.ofReal_one]⟩
  let i : Fin N := ⟨0, by omega⟩
  set ρ := P.map (fun X => X i) with hρ
  haveI : IsProbabilityMeasure ρ :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply i).aemeasurable
  set H := h ∘ torusProj d with hH
  have hHc : Continuous H := hh.continuous
  have hgradc : Continuous (gradient H) := by
    show Continuous (fun z => (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ H z))
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hh.continuous_fderiv (by simp))
  obtain ⟨C1, hC1⟩ := (unitBox_compact d).exists_bound_of_continuousOn hHc.continuousOn
  obtain ⟨C2, hC2⟩ := (unitBox_compact d).exists_bound_of_continuousOn hgradc.continuousOn
  have hhrep : ∀ x, h x = H (torusRep d x) := fun x => by
    simp only [hH, Function.comp_apply, torusProj_torusRep]
  have hhm : Measurable h := by
    have : h = H ∘ torusRep d := funext hhrep
    rw [this]
    exact hHc.measurable.comp (torusRep_measurable d)
  have hhb : ∀ x, |h x| ≤ C1 := fun x => by
    rw [hhrep, ← Real.norm_eq_abs]
    exact hC1 _ (torusRep_mem_unitBox d x)
  set φ : UnitAddTorus (Fin d) → ℝ := fun x => ‖gradient H (torusRep d x)‖ ^ 2 with hφ
  have hφm : Measurable φ :=
    ((hgradc.measurable.comp (torusRep_measurable d)).norm).pow_const 2
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => sq_nonneg _
  have hφb : ∀ x, φ x ≤ C2 ^ 2 := fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (hC2 _ (torusRep_mem_unitBox d x)) 2
  -- the one-particle test and the Poincaré hypothesis
  have hf := oneParticle_mem_smoothCore d N i h hh
  have hPIf := hPI _ hf
  have hle : ENNReal.ofReal (Real.exp (-(B * K * Real.exp (B * K)))) • ν ≤ ρ := by
    have := (hmarg i).1
    rwa [show -(B * K * Real.exp (B * K)) = -B * K * Real.exp (B * K) by ring]
  have hv1 := variance_le_of_smul_le ν ρ hhm C1 hhb hle
  have hv2 : variance h ρ = variance (fun X : Configuration d N => h (X i)) P :=
    variance_map hhm.aemeasurable (measurable_pi_apply i).aemeasurable
  have hv4 : ∫ X, ‖CoordinateGradient (fun X : Configuration d N => h (X i)) X‖ ^ 2 ∂P =
      ∫ x, φ x ∂ρ := by
    rw [integral_map (measurable_pi_apply i).aemeasurable hφm.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    exact coordinateGradient_oneParticle d N i h hh X
  have hv5 := integral_le_of_le_smul ν ρ hφm hφ0 (C2 ^ 2) hφb (hmarg i).2
  have hexp : Real.exp (B * K * (1 + Real.exp (B * K))) =
      Real.exp (B * K * Real.exp (B * K)) * Real.exp (B * K) := by
    rw [← Real.exp_add]; ring_nf
  have hea := Real.exp_nonneg (B * K * Real.exp (B * K))
  calc variance h ν ≤ Real.exp (B * K * Real.exp (B * K)) * variance h ρ := hv1
    _ = Real.exp (B * K * Real.exp (B * K)) *
          variance (fun X : Configuration d N => h (X i)) P := by rw [hv2]
    _ ≤ Real.exp (B * K * Real.exp (B * K)) *
          (C * ∫ X, ‖CoordinateGradient (fun X : Configuration d N => h (X i)) X‖ ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left hPIf hea
    _ = Real.exp (B * K * Real.exp (B * K)) * (C * ∫ x, φ x ∂ρ) := by rw [hv4]
    _ ≤ Real.exp (B * K * Real.exp (B * K)) *
          (C * (Real.exp (B * K) * ∫ x, φ x ∂ν)) := by gcongr
    _ = Real.exp (B * K * (1 + Real.exp (B * K))) * C *
          ∫ x, ‖gradient (h ∘ torusProj d) (torusRep d x)‖ ^ 2 ∂ν := by
        rw [hexp]; ring

end RieszPoincare.Providers.TorusKernel
