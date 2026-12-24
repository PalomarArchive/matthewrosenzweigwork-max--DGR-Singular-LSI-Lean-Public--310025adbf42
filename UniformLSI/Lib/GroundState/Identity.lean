module

public import Mathlib
public import UniformLSI.Frozen.LabeledGradient
public import UniformLSI.Lib.GroundState.Defs
public import UniformLSI.Lib.GroundState.PeriodicIBP

/-!
# Ground-state identity and source identity (torus version)

`ρ_U(|∇f|²) = m(|∇ψ|² + ¼|∇U|²ψ² - ½ ΔU ψ²)`, from the pointwise identity
`Z^{-1} e^{-U} |∇f|² = |∇ψ|² + ¼|∇U|²ψ² + ½ ∇(ψ²)·∇U` and the periodic integration by parts
`m(∇(ψ²)·∇U) = -m(ψ² ΔU)`; adding `L/2 · m(ψ²) = L/2 · ρ_U(f²)` gives (2.8).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace UniformLSI.Lib.GroundState

open UniformLSI

section Calc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_groundPsi_apply {g u : E → ℝ} {y : E} (s : ℝ) (hg : DifferentiableAt ℝ g y)
    (hu : DifferentiableAt ℝ u y) (v : E) :
    fderiv ℝ (fun z => s * g z * Real.exp (-u z / 2)) y v =
      s * Real.exp (-u y / 2) * (fderiv ℝ g y v - g y * fderiv ℝ u y v / 2) := by
  have h := (hg.hasFDerivAt.const_mul s).mul (hu.hasFDerivAt.neg.mul_const (1 / 2 : ℝ)).exp
  have hfun : (fun z => s * g z * Real.exp (-u z / 2)) =
      fun z => s * g z * Real.exp (-u z * (1 / 2)) := by
    funext z; congr 2; ring
  have h2 : HasFDerivAt (fun z => s * g z * Real.exp (-u z * (1 / 2))) (_ : E →L[ℝ] ℝ) y := h
  rw [hfun, h2.fderiv]
  simp
  ring_nf

theorem fderiv_fderiv_apply_eq {u : E → ℝ} {y : E} (hu : DifferentiableAt ℝ (fderiv ℝ u) y)
    (v w : E) : fderiv ℝ (fun z => fderiv ℝ u z v) y w = fderiv ℝ (fderiv ℝ u) y w v := by
  rw [fderiv_clm_apply hu (differentiableAt_const v)]
  simp

theorem fderiv_sq_mul_apply {φ k : E → ℝ} {y : E} (hφ : DifferentiableAt ℝ φ y)
    (hk : DifferentiableAt ℝ k y) (v : E) :
    fderiv ℝ (fun z => φ z ^ 2 * k z) y v =
      2 * φ y * fderiv ℝ φ y v * k y + φ y ^ 2 * fderiv ℝ k y v := by
  have h := (hφ.hasFDerivAt.mul hφ.hasFDerivAt).mul hk.hasFDerivAt
  have hfun : (fun z => φ z ^ 2 * k z) = fun z => φ z * φ z * k z := by
    funext z; ring
  have h2 : HasFDerivAt (fun z => φ z * φ z * k z) (_ : E →L[ℝ] ℝ) y := h
  rw [hfun, h2.fderiv]
  simp
  ring

end Calc

variable {d N : ℕ}

theorem norm_sq_gradient_eq_sum (h : Cover d N → ℝ) (y : Cover d N) :
    ‖gradient h y‖ ^ 2 = ∑ c, (fderiv ℝ h y (EuclideanSpace.single c 1)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Real.norm_eq_abs, sq_abs, Poincare.gradient_apply]

theorem laplacian_eq_sum_fderiv (u : Cover d N → ℝ) (y : Cover d N) :
    Laplacian.laplacian u y = ∑ c, fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single c 1)
      (EuclideanSpace.single c 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin N × Fin d) ℝ)]
  simp [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]

theorem integrable_comp_coverRep (h : Cover d N → ℝ) (hc : Continuous h) :
    Integrable (fun X => h (coverRep X)) (configHaar d N) :=
  (Calculus.memLp_comp_coverRep h hc (configHaar d N) 1).integrable le_rfl

theorem continuous_fderiv_apply {h : Cover d N → ℝ} (hh : ContDiff ℝ 1 h) (v : Cover d N) :
    Continuous fun y => fderiv ℝ h y v :=
  (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Pointwise form of the ground-state identity, with the divergence term made explicit. -/
theorem torus_ground_state_pointwise {U f : Config d N → ℝ} (hU : IsSmoothTest U)
    (hf : IsSmoothTest f) (X : Config d N) :
    ‖covGrad (torusGroundPsi U f) X‖ ^ 2
        + 1 / 4 * ‖covGrad U X‖ ^ 2 * torusGroundPsi U f X ^ 2
        - 1 / 2 * covLap U X * torusGroundPsi U f X ^ 2 =
      Real.exp (-U X) / torusGroundZ U * ‖labeledGradient f hf X‖ ^ 2 -
        1 / 2 * ∑ c, fderiv ℝ (fun y => (torusGroundPsi U f ∘ coverProj) y ^ 2 *
          fderiv ℝ (U ∘ coverProj) y (EuclideanSpace.single c 1)) (coverRep X)
            (EuclideanSpace.single c 1) := by
  have hZ := torusGroundZ_pos hU
  set Z := torusGroundZ U
  set s := (Real.sqrt Z)⁻¹ with hs
  set g := f ∘ coverProj with hg
  set u := U ∘ coverProj with hu
  have hgs : ContDiff ℝ ∞ g := hf
  have hus : ContDiff ℝ ∞ u := hU
  set φ := torusGroundPsi U f ∘ coverProj with hφ
  have hφe : φ = fun y => s * g y * Real.exp (-u y / 2) := rfl
  have hφs : ContDiff ℝ ∞ φ := isSmoothTest_torusGroundPsi hU hf
  set y := coverRep X with hy
  have hUX : U X = u y := by simp [hu, hy, Calculus.coverProj_coverRep]
  have hΨX : torusGroundPsi U f X = φ y := by simp [hφ, hy, Calculus.coverProj_coverRep]
  have hu2 : ContDiff ℝ 1 (fderiv ℝ u) :=
    (contDiff_infty_iff_fderiv.1 hus).2.of_le
      (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  have hgd : Differentiable ℝ g := hgs.differentiable (by simp)
  have hud : Differentiable ℝ u := hus.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφs.differentiable (by simp)
  have hsE : s ^ 2 * Real.exp (-u y / 2) ^ 2 = Real.exp (-u y) / Z := by
    rw [hs, inv_pow, Real.sq_sqrt hZ.le, ← Real.exp_nat_mul]
    field_simp
    ring_nf
  have hcovψ : covGrad (torusGroundPsi U f) X = gradient φ y := rfl
  have hcovU : covGrad U X = gradient u y := rfl
  have hlapU : covLap U X = Laplacian.laplacian u y := rfl
  have hlg : labeledGradient f hf X = gradient g y := rfl
  rw [hcovψ, hcovU, hlapU, hlg, hUX, hΨX, norm_sq_gradient_eq_sum, norm_sq_gradient_eq_sum,
    norm_sq_gradient_eq_sum, laplacian_eq_sum_fderiv]
  have hK : ∀ c : Fin N × Fin d, fderiv ℝ (fun z => φ z ^ 2 *
      fderiv ℝ u z (EuclideanSpace.single c 1)) y (EuclideanSpace.single c 1) =
      2 * φ y * fderiv ℝ φ y (EuclideanSpace.single c 1) *
          fderiv ℝ u y (EuclideanSpace.single c 1) +
        φ y ^ 2 * fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single c 1)
          (EuclideanSpace.single c 1) := by
    intro c
    rw [fderiv_sq_mul_apply (hφd y) ((hu2.differentiable one_ne_zero y).clm_apply
      (differentiableAt_const _)), fderiv_fderiv_apply_eq (hu2.differentiable one_ne_zero y)]
  simp only [hK]
  have hDφ : ∀ c : Fin N × Fin d, fderiv ℝ φ y (EuclideanSpace.single c 1) =
      s * Real.exp (-u y / 2) * (fderiv ℝ g y (EuclideanSpace.single c 1) -
        g y * fderiv ℝ u y (EuclideanSpace.single c 1) / 2) := fun c => by
    rw [hφe]; exact fderiv_groundPsi_apply s (hgd y) (hud y) _
  have hφy : φ y = s * g y * Real.exp (-u y / 2) := rfl
  simp only [hDφ, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hφy, ← hsE]
  ring

theorem torus_ground_state {U f : Config d N → ℝ} (hU : IsSmoothTest U) (hf : IsSmoothTest f) :
    ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂torusGroundRef U =
      ∫ X, (‖covGrad (torusGroundPsi U f) X‖ ^ 2
          + 1 / 4 * ‖covGrad U X‖ ^ 2 * torusGroundPsi U f X ^ 2
          - 1 / 2 * covLap U X * torusGroundPsi U f X ^ 2) ∂configHaar d N := by
  set u := U ∘ coverProj with hu
  set g := f ∘ coverProj with hg
  set φ := torusGroundPsi U f ∘ coverProj with hφ
  have hgs : ContDiff ℝ ∞ g := hf
  have hus : ContDiff ℝ ∞ u := hU
  have hφs : ContDiff ℝ ∞ φ := isSmoothTest_torusGroundPsi hU hf
  have hu2 : ContDiff ℝ 1 (fderiv ℝ u) :=
    (contDiff_infty_iff_fderiv.1 hus).2.of_le
      (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  set K : Fin N × Fin d → Cover d N → ℝ := fun c y =>
    φ y ^ 2 * fderiv ℝ u y (EuclideanSpace.single c 1) with hKdef
  have hK1 : ∀ c, ContDiff ℝ 1 (K c) := fun c =>
    ((hφs.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).pow 2).mul
      (hu2.clm_apply contDiff_const)
  -- `K c` is the lift of a labeled function
  set H : Fin N × Fin d → Config d N → ℝ := fun c X =>
    torusGroundPsi U f X ^ 2 * (covGrad U X) c with hHdef
  have hKH : ∀ c, K c = H c ∘ coverProj := fun c => by
    funext y
    simp only [hKdef, hHdef, Function.comp_apply, covGrad]
    rw [Calculus.gradient_comp_coverProj_eq U (y := y) (y' := coverRep (coverProj y))
      (by rw [Calculus.coverProj_coverRep]), Poincare.gradient_apply]
    rfl
  have hIBP : ∀ c, ∫ X, fderiv ℝ (K c) (coverRep X) (EuclideanSpace.single c 1)
      ∂configHaar d N = 0 := fun c => by
    rw [hKH c]
    exact integral_fderiv_comp_coverProj_eq_zero (H c) (hKH c ▸ hK1 c) c
  -- integrability
  have hgc : Continuous (gradient g) :=
    (LinearIsometryEquiv.continuous _).comp (hgs.continuous_fderiv (by simp))
  have hI1 : Integrable (fun X => Real.exp (-U X) / torusGroundZ U *
      ‖labeledGradient f hf X‖ ^ 2) (configHaar d N) := by
    have := integrable_comp_coverRep (fun y => Real.exp (-u y) / torusGroundZ U *
      ‖gradient g y‖ ^ 2) ((hus.continuous.neg.rexp.div_const _).mul (hgc.norm.pow 2))
    refine this.congr (Filter.Eventually.of_forall fun X => ?_)
    simp only [hu, Function.comp_apply, Calculus.coverProj_coverRep]
    rfl
  have hI2 : ∀ c, Integrable (fun X => fderiv ℝ (K c) (coverRep X) (EuclideanSpace.single c 1))
      (configHaar d N) := fun c =>
    integrable_comp_coverRep _ (continuous_fderiv_apply (hK1 c) _)
  have hpt := torus_ground_state_pointwise hU hf
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub hI1
    ((integrable_finsetSum _ fun c _ => hI2 c).const_mul _), integral_const_mul,
    integral_finsetSum _ fun c _ => hI2 c]
  simp only [hKdef] at hIBP
  simp only [hφ, hu] at hIBP
  rw [Finset.sum_eq_zero fun c _ => hIBP c, mul_zero, sub_zero, integral_torusGroundRef hU]

theorem torus_ground_source {U f : Config d N → ℝ} (hU : IsSmoothTest U) (hf : IsSmoothTest f)
    {L : ℝ} (_hL : ∀ X, covLap U X ≤ L) :
    ∫ X, (‖covGrad (torusGroundPsi U f) X‖ ^ 2
        + 1 / 4 * ‖covGrad U X‖ ^ 2 * torusGroundPsi U f X ^ 2
        + 1 / 2 * (L - covLap U X) * torusGroundPsi U f X ^ 2) ∂configHaar d N =
      ∫ X, ‖labeledGradient f hf X‖ ^ 2 ∂torusGroundRef U
        + L / 2 * ∫ X, f X ^ 2 ∂torusGroundRef U := by
  have hφs : ContDiff ℝ ∞ (torusGroundPsi U f ∘ coverProj) := isSmoothTest_torusGroundPsi hU hf
  have hus : ContDiff ℝ ∞ (U ∘ coverProj) := hU
  have hφc : Continuous fun y => gradient (torusGroundPsi U f ∘ coverProj) y :=
    (LinearIsometryEquiv.continuous _).comp (hφs.continuous_fderiv (by simp))
  have huc : Continuous fun y => gradient (U ∘ coverProj) y :=
    (LinearIsometryEquiv.continuous _).comp (hus.continuous_fderiv (by simp))
  have hlc : Continuous fun y => Laplacian.laplacian (U ∘ coverProj) y := by
    have : (fun y => Laplacian.laplacian (U ∘ coverProj) y) = fun y =>
        ∑ c, fderiv ℝ (fderiv ℝ (U ∘ coverProj)) y (EuclideanSpace.single c 1)
          (EuclideanSpace.single c 1) := funext fun y => laplacian_eq_sum_fderiv _ y
    rw [this]
    have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (U ∘ coverProj))) :=
      (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hus).2).2
    exact continuous_finsetSum _ fun c _ =>
      (h2.continuous.clm_apply continuous_const).clm_apply continuous_const
  have hψ : ∀ X, torusGroundPsi U f X = (torusGroundPsi U f ∘ coverProj) (coverRep X) := fun X => by
    simp [Calculus.coverProj_coverRep]
  have hψc : Continuous (torusGroundPsi U f ∘ coverProj) := hφs.continuous
  have hIa : Integrable (fun X => ‖covGrad (torusGroundPsi U f) X‖ ^ 2
        + 1 / 4 * ‖covGrad U X‖ ^ 2 * torusGroundPsi U f X ^ 2
        - 1 / 2 * covLap U X * torusGroundPsi U f X ^ 2) (configHaar d N) := by
    have := integrable_comp_coverRep (fun y =>
      ‖gradient (torusGroundPsi U f ∘ coverProj) y‖ ^ 2
        + 1 / 4 * ‖gradient (U ∘ coverProj) y‖ ^ 2 * (torusGroundPsi U f ∘ coverProj) y ^ 2
        - 1 / 2 * Laplacian.laplacian (U ∘ coverProj) y * (torusGroundPsi U f ∘ coverProj) y ^ 2)
      (by fun_prop)
    refine this.congr (Filter.Eventually.of_forall fun X => ?_)
    simp only [covGrad, covLap, hψ X]
  have hIb : Integrable (fun X => torusGroundPsi U f X ^ 2) (configHaar d N) := by
    have := integrable_comp_coverRep (fun y => (torusGroundPsi U f ∘ coverProj) y ^ 2)
      (by fun_prop)
    exact this.congr (Filter.Eventually.of_forall fun X => by simp only [hψ X])
  have hsplit : ∀ X, ‖covGrad (torusGroundPsi U f) X‖ ^ 2
        + 1 / 4 * ‖covGrad U X‖ ^ 2 * torusGroundPsi U f X ^ 2
        + 1 / 2 * (L - covLap U X) * torusGroundPsi U f X ^ 2 =
      (‖covGrad (torusGroundPsi U f) X‖ ^ 2
        + 1 / 4 * ‖covGrad U X‖ ^ 2 * torusGroundPsi U f X ^ 2
        - 1 / 2 * covLap U X * torusGroundPsi U f X ^ 2) + L / 2 * torusGroundPsi U f X ^ 2 :=
    fun X => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit), integral_add hIa (hIb.const_mul _),
    integral_const_mul, ← torus_ground_state hU hf]
  congr 2
  rw [integral_torusGroundRef hU]
  exact integral_congr_ae (Filter.Eventually.of_forall fun X => torusGroundPsi_sq hU f X)

end UniformLSI.Lib.GroundState

end
