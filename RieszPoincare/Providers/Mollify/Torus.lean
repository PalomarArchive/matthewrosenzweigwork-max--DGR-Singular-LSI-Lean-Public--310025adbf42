module

public import RieszPoincare.Providers.Mollify.Kernel
public import RieszPoincare.Providers.TorusKernel.TorusTools
public import RieszPoincare.Providers.TorusIBP.Periodic
public import RieszPoincare.Providers.Misc.CanonicalLawProb

@[expose] public section

set_option autoImplicit false

/-!
# Periodic mollification on the torus, and convergence of the normalized Gibbs laws

Node `thm:scoreextension#mollification` (source L1567–L1576), torus part.

* `mollT ψ b`: the periodic convolution of `b : 𝕋^d → ℝ`, i.e. `ψ ⋆ (b ∘ torusProj)` (which is
  `ℤ^d`-periodic) read through the representative `torusRep`; its lift is exactly
  `ψ ⋆ (b ∘ torusProj)` (`mollT_comp`), and it is uniformly `K r`-close to `b` (`abs_mollT_sub_le`).
* `tendsto_integral_tilt`: if the densities of normalized tilts are perturbed by factors
  `R_n → 1` uniformly, the integrals of every bounded measurable function converge.
* smooth tests and their squared coordinate gradients are bounded and measurable.
-/

open MeasureTheory Filter Topology
open scoped ContDiff NNReal
open RieszPoincareDraft

namespace RieszPoincare.Providers.Mollify

variable {d : ℕ}

/-! ### Periodic mollification -/

theorem torusProj_sub (a b : EuclideanSpace ℝ (Fin d)) :
    torusProj d (a - b) = torusProj d a - torusProj d b := by
  funext j
  simp [torusProj]

/-- The periodic mollification of a function on the torus. -/
noncomputable def mollT (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (b : UnitAddTorus (Fin d) → ℝ) :
    UnitAddTorus (Fin d) → ℝ :=
  fun x => moll ψ (b ∘ torusProj d) (torusRep d x)

theorem moll_lift_periodic (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (b : UnitAddTorus (Fin d) → ℝ)
    {y y' : EuclideanSpace ℝ (Fin d)} (h : torusProj d y = torusProj d y') :
    moll ψ (b ∘ torusProj d) y = moll ψ (b ∘ torusProj d) y' := by
  simp only [moll_apply, Function.comp_apply, torusProj_sub, h]

/-- The lift of the periodic mollification is the Euclidean mollification of the lift. -/
theorem mollT_comp (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (b : UnitAddTorus (Fin d) → ℝ) :
    mollT ψ b ∘ torusProj d = moll ψ (b ∘ torusProj d) := by
  funext y
  exact moll_lift_periodic ψ b (TorusKernel.torusProj_torusRep d (torusProj d y))

theorem comp_torusRep (b : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    (b ∘ torusProj d) (torusRep d x) = b x := by
  simp only [Function.comp_apply, TorusKernel.torusProj_torusRep]

theorem mollT_zero (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    mollT ψ (0 : UnitAddTorus (Fin d) → ℝ) = 0 := by
  funext x
  have : ((0 : UnitAddTorus (Fin d) → ℝ) ∘ torusProj d) = 0 := rfl
  simp only [mollT, this, moll_zero, Pi.zero_apply]

theorem measurable_of_continuous_lift {b : UnitAddTorus (Fin d) → ℝ}
    (hb : Continuous (b ∘ torusProj d)) : Measurable b := by
  have : b = (b ∘ torusProj d) ∘ torusRep d := funext fun x => (comp_torusRep b x).symm
  rw [this]
  exact hb.measurable.comp (TorusKernel.torusRep_measurable d)

theorem exists_bound_of_continuous_lift {b : UnitAddTorus (Fin d) → ℝ}
    (hb : Continuous (b ∘ torusProj d)) : ∃ C, ∀ x, |b x| ≤ C := by
  obtain ⟨C, hC⟩ := (TorusKernel.unitBox_compact d).exists_bound_of_continuousOn hb.continuousOn
  refine ⟨C, fun x => ?_⟩
  rw [← comp_torusRep b x, ← Real.norm_eq_abs]
  exact hC _ (TorusKernel.torusRep_mem_unitBox d x)

theorem abs_mollT_sub_le {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ} (h : IsMollifier ψ r)
    {K : ℝ≥0} {b : UnitAddTorus (Fin d) → ℝ} (hb : LipschitzWith K (b ∘ torusProj d))
    (x : UnitAddTorus (Fin d)) : |mollT ψ b x - b x| ≤ K * r := by
  have := abs_moll_sub_le h hb (torusRep d x)
  rwa [comp_torusRep] at this

/-! ### Normalized tilts -/

theorem integral_normalizedTilt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {w : Ω → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (F : Ω → ℝ) :
    ∫ x, F x ∂(NormalizedTilt μ w) = (∫ x, w x * F x ∂μ) / ∫ x, w x ∂μ := by
  unfold NormalizedTilt
  have hZ : 0 ≤ ∫ x, w x ∂μ := integral_nonneg hw0
  have := integral_withDensity_eq_integral_smul (μ := μ)
    (f := fun x => (w x / ∫ y, w y ∂μ).toNNReal) (hw.div_const _).real_toNNReal F
  have hfun : (fun x => ENNReal.ofReal (w x / ∫ y, w y ∂μ)) =
      fun x => (((w x / ∫ y, w y ∂μ).toNNReal : ℝ≥0) : ENNReal) := rfl
  rw [hfun, this, ← integral_div]
  congr 1
  funext x
  rw [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg (hw0 x) hZ), smul_eq_mul,
    div_mul_eq_mul_div]

theorem tendsto_integral_mul_perturb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {w : Ω → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hwi : Integrable w μ)
    {R : ℕ → Ω → ℝ} (hR : ∀ n, Measurable (R n)) (hR0 : ∀ n x, 0 ≤ R n x)
    {η : ℕ → ℝ} (hRη : ∀ n x, |R n x - 1| ≤ η n) (hη : Tendsto η atTop (𝓝 0))
    {G : Ω → ℝ} (hG : Measurable G) {M : ℝ} (hM : ∀ x, |G x| ≤ M) :
    Tendsto (fun n => ∫ x, w x * R n x * G x ∂μ) atTop (𝓝 (∫ x, w x * G x ∂μ)) := by
  have hRle : ∀ n x, R n x ≤ 1 + η n := fun n x => by
    have := (abs_le.mp (hRη n x)).2; linarith
  have hi1 : ∀ n, Integrable (fun x => w x * R n x * G x) μ := fun n => by
    refine Integrable.mono' (hwi.mul_const ((1 + η n) * M))
      ((hw.mul (hR n)).mul hG).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw0 x), abs_of_nonneg (hR0 n x),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hRle n x) (hM x) (abs_nonneg _)
      ((hR0 n x).trans (hRle n x))) (hw0 x)
  have hi2 : Integrable (fun x => w x * G x) μ := by
    refine Integrable.mono' (hwi.mul_const M) (hw.mul hG).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 x)]
    exact mul_le_mul_of_nonneg_left (hM x) (hw0 x)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => M * η n * ∫ x, w x ∂μ) atTop (𝓝 0) := by
    have := ((hη.const_mul M).mul_const (∫ x, w x ∂μ))
    simpa using this
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  rw [← integral_sub (hi1 n) hi2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hwi.const_mul _) (ae_of_all _ fun x => ?_)
  have hx : w x * R n x * G x - w x * G x = w x * G x * (R n x - 1) := by ring
  rw [hx, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw0 x)]
  calc w x * |G x| * |R n x - 1| ≤ w x * M * η n :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hM x) (hw0 x)) (hRη n x) (abs_nonneg _)
          (mul_nonneg (hw0 x) ((abs_nonneg _).trans (hM x)))
    _ = M * η n * w x := by ring

/-- **Convergence of normalized laws.** Perturbing the density by uniformly-convergent factors
`R_n → 1` makes the integrals of every bounded measurable function converge. -/
theorem tendsto_integral_tilt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {w : Ω → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hwi : Integrable w μ)
    (hZ : 0 < ∫ x, w x ∂μ)
    {R : ℕ → Ω → ℝ} (hR : ∀ n, Measurable (R n)) (hR0 : ∀ n x, 0 ≤ R n x)
    {η : ℕ → ℝ} (hRη : ∀ n x, |R n x - 1| ≤ η n) (hη : Tendsto η atTop (𝓝 0))
    {F : Ω → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ x, |F x| ≤ M) :
    Tendsto (fun n => ∫ x, F x ∂(NormalizedTilt μ (fun x => w x * R n x))) atTop
      (𝓝 (∫ x, F x ∂(NormalizedTilt μ w))) := by
  have e : ∀ n, ∫ x, F x ∂(NormalizedTilt μ (fun x => w x * R n x)) =
      (∫ x, w x * R n x * F x ∂μ) / ∫ x, w x * R n x * (fun _ => (1 : ℝ)) x ∂μ := fun n => by
    rw [integral_normalizedTilt μ (w := fun x => w x * R n x) (hw.mul (hR n)) (fun x => mul_nonneg (hw0 x) (hR0 n x))]
    simp only [mul_one]
  simp_rw [e]
  rw [integral_normalizedTilt μ hw hw0]
  have h1 := tendsto_integral_mul_perturb μ hw hw0 hwi hR hR0 hRη hη hF hM
  have h2 := tendsto_integral_mul_perturb μ hw hw0 hwi hR hR0 hRη hη (G := fun _ => (1 : ℝ))
    measurable_const (M := 1) (fun _ => by simp)
  simp only [mul_one] at h2 ⊢
  exact h1.div h2 hZ.ne'

/-! ### Smooth tests are bounded and measurable -/

theorem configRep_comp_bounded {N : ℕ}
    {G : EuclideanSpace ℝ (Fin N × Fin d) → ℝ} (hG : Continuous G) :
    Measurable (fun X : Configuration d N => G (TorusIBP.configRep d N X)) ∧
      ∃ C, ∀ X : Configuration d N, |G (TorusIBP.configRep d N X)| ≤ C := by
  refine ⟨hG.measurable.comp TorusIBP.measurable_configRep, ?_⟩
  have hK : IsCompact (WithLp.toLp 2 '' Set.Icc (0 : Fin N × Fin d → ℝ) 1 :
      Set (EuclideanSpace ℝ (Fin N × Fin d))) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  exact ⟨C, fun X => by rw [← Real.norm_eq_abs]; exact hC _ (TorusIBP.configRep_mem_cube X)⟩

theorem smoothCore_bounded {N : ℕ} {f : Configuration d N → ℝ} (hf : f ∈ SmoothCore d N) :
    Measurable f ∧ ∃ C, ∀ X, |f X| ≤ C := by
  have hc : Continuous fun y => f (ConfigurationLift d N y) :=
    (show ContDiff ℝ ∞ (fun y => f (ConfigurationLift d N y)) from hf).continuous
  have e : f = fun X => f (ConfigurationLift d N (TorusIBP.configRep d N X)) :=
    funext fun X => by rw [TorusIBP.lift_configRep]
  rw [e]
  exact configRep_comp_bounded hc

theorem coordinateGradient_sq_bounded {N : ℕ} {f : Configuration d N → ℝ}
    (hf : f ∈ SmoothCore d N) :
    Measurable (fun X => ‖CoordinateGradient f X‖ ^ 2) ∧
      ∃ C, ∀ X, |‖CoordinateGradient f X‖ ^ 2| ≤ C := by
  set F := fun y => f (ConfigurationLift d N y)
  have hF : ContDiff ℝ ∞ F := hf
  have hc : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  set G : EuclideanSpace ℝ (Fin N × Fin d) → ℝ := fun y =>
    ‖(WithLp.toLp 2 (fun ij => fderiv ℝ F y (EuclideanSpace.single ij 1)) :
      EuclideanSpace ℝ (Fin N × Fin d))‖ ^ 2
  have hG : Continuous G := by
    refine (continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun ij => ?_))).pow 2
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single ij (1 : ℝ))).continuous.comp hc
  exact configRep_comp_bounded hG

end RieszPoincare.Providers.Mollify
