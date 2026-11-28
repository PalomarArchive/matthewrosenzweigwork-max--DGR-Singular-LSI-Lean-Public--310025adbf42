import Tablet.ParticlePosition
import RieszPoincare.Providers.TagEuclid.Cutoff

/-!
# One-particle tests `f(X) = h(x_i)` (`pr:tag#one-particle-test`)

The coordinate projection `X ↦ x_i` is a co-isometry, so `‖∇(h ∘ x_i)(X)‖ = ‖∇h(x_i)‖`;
and two-sided measure comparisons transfer to integrals of nonnegative functions.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.TagEuclid

/-- `X ↦ x_i` as a continuous linear map. -/
noncomputable def posCLM {d N : ℕ} (i : Fin N) : ParticleConfig d N →L[ℝ] OneParticle d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ParticlePosition X i
      map_add' := fun X Y => by ext k; simp [ParticlePosition]
      map_smul' := fun c X => by ext k; simp [ParticlePosition] }

theorem posCLM_apply {d N : ℕ} (i : Fin N) (X : ParticleConfig d N) :
    posCLM i X = ParticlePosition X i := rfl

/-- Insertion of a one-particle vector at label `i` (other labels zero). -/
noncomputable def insCLM {d N : ℕ} (i : Fin N) : OneParticle d →L[ℝ] ParticleConfig d N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun ik : Fin N × Fin d => if ik.1 = i then v ik.2 else 0)
      map_add' := fun v w => by ext ik; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c v => by ext ik; simp only [PiLp.smul_apply]; split_ifs <;> simp }

theorem posCLM_insCLM {d N : ℕ} (i : Fin N) (v : OneParticle d) :
    posCLM i (insCLM i v) = v := by
  ext k; simp [posCLM_apply, insCLM, ParticlePosition]

theorem norm_insCLM {d N : ℕ} (i : Fin N) (v : OneParticle d) :
    ‖insCLM (N := N) i v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type]
  simp [insCLM, apply_ite]

theorem norm_posCLM_le {d N : ℕ} (i : Fin N) (X : ParticleConfig d N) :
    ‖posCLM i X‖ ≤ ‖X‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fintype.sum_prod_type]
  simp only [posCLM_apply, ParticlePosition, PiLp.toLp_apply]
  exact Finset.single_le_sum (f := fun a => ∑ k, ‖X (a, k)‖ ^ 2)
    (fun a _ => Finset.sum_nonneg fun k _ => by positivity) (Finset.mem_univ i)

theorem norm_fderiv_comp_pos {d N : ℕ} (i : Fin N) (h : OneParticle d → ℝ)
    (hh : Differentiable ℝ h) (X : ParticleConfig d N) :
    ‖fderiv ℝ (fun X : ParticleConfig d N => h (ParticlePosition X i)) X‖ =
      ‖fderiv ℝ h (ParticlePosition X i)‖ := by
  have hfd : fderiv ℝ (fun X : ParticleConfig d N => h (ParticlePosition X i)) X =
      (fderiv ℝ h (posCLM i X)).comp (posCLM i) :=
    ((hh _).hasFDerivAt.comp X (posCLM i).hasFDerivAt).fderiv
  rw [hfd, ← posCLM_apply]
  set φ := fderiv ℝ h (posCLM i X)
  apply le_antisymm
  · calc ‖φ.comp (posCLM i)‖ ≤ ‖φ‖ * ‖posCLM (d := d) (N := N) i‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖φ‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Y => by
            rw [one_mul]; exact norm_posCLM_le i Y
      _ = ‖φ‖ := mul_one _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    calc ‖φ v‖ = ‖(φ.comp (posCLM i)) (insCLM (N := N) i v)‖ := by
          rw [ContinuousLinearMap.comp_apply, posCLM_insCLM]
      _ ≤ ‖φ.comp (posCLM i)‖ * ‖insCLM (N := N) i v‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖φ.comp (posCLM i)‖ * ‖v‖ := by rw [norm_insCLM]

/-- Integral comparison from a two-sided measure comparison `a • μ ≤ b • ν`. -/
theorem integral_mul_le_of_smul_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : ENNReal.ofReal a • μ ≤ ENNReal.ofReal b • ν) {u : α → ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (huμ : Integrable u μ) (huν : Integrable u ν) :
    a * ∫ x, u x ∂μ ≤ b * ∫ x, u x ∂ν := by
  have h0 := Filter.Eventually.of_forall (f := ae μ) hu0
  have h0' := Filter.Eventually.of_forall (f := ae ν) hu0
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb (integral_nonneg hu0)),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb, ofReal_integral_eq_lintegral_ofReal huμ h0,
    ofReal_integral_eq_lintegral_ofReal huν h0', ← smul_eq_mul, ← smul_eq_mul,
    ← lintegral_smul_measure, ← lintegral_smul_measure]
  exact lintegral_mono' hle le_rfl

end RieszPoincare.Providers.TagEuclid
