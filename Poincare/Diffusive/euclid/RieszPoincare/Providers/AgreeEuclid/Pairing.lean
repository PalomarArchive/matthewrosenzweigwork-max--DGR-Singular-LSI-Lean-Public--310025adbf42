import RieszPoincare.Defs.euclidEmpirical
import RieszPoincare.Defs.euclidOffDiagPairing
set_option autoImplicit false

/-!
# Computation of the off-diagonal pairings in (3.5)

For a nonnegative measurable density `μ` whose Riesz potential is finite everywhere, the four
pieces `∬_{x≠y} g(x-y) dρ dσ` (`ρ, σ ∈ {μ_N, μ dx}`) are computed explicitly (source: main
L1704–L1745, splitting identity (3.6)).  All Bochner integrals of nonnegative functions are
expressed through `lintegral`, so no integrability side conditions arise except finiteness of
the potential.
-/

open MeasureTheory
open RieszPoincareDraft

namespace RieszPoincare.Providers.AgreeEuclid

variable {d : ℕ}

theorem measurable_rieszKernel (s bds : ℝ) :
    Measurable fun p : OneParticle d × OneParticle d => bds * ‖p.1 - p.2‖ ^ (-s) :=
  ((measurable_fst.sub measurable_snd).norm.pow_const _).const_mul _

theorem measurable_ofReal_rieszKernel (s bds : ℝ) :
    Measurable fun p : OneParticle d × OneParticle d => ENNReal.ofReal (bds * ‖p.1 - p.2‖ ^ (-s)) :=
  ENNReal.measurable_ofReal.comp (measurable_rieszKernel s bds)

theorem measurable_ofReal_rieszKernel_left (s bds : ℝ) (x : OneParticle d) :
    Measurable fun y : OneParticle d => ENNReal.ofReal (bds * ‖x - y‖ ^ (-s)) :=
  ENNReal.measurable_ofReal.comp (((measurable_const.sub measurable_id).norm.pow_const _).const_mul _)

theorem measurable_ofReal_density {μ : OneParticle d → ℝ} (hμ : Measurable μ) :
    Measurable fun x => ENNReal.ofReal (μ x) :=
  ENNReal.measurable_ofReal.comp hμ

theorem rieszKernel_nonneg {s bds : ℝ} (hb : 0 ≤ bds) (z : OneParticle d) :
    0 ≤ bds * ‖z‖ ^ (-s) :=
  mul_nonneg hb (Real.rpow_nonneg (norm_nonneg _) _)

/-- The off-diagonal restriction is invisible since `0 ^ (-s) = 0` for `s ≠ 0`. -/
theorem euclidOffDiagPairing_eq_toReal_lintegral {s bds : ℝ} (hs : s ≠ 0) (hb : 0 ≤ bds)
    (ρ σ : Measure (OneParticle d)) :
    euclidOffDiagPairing s bds ρ σ =
      (∫⁻ p, ENNReal.ofReal (bds * ‖p.1 - p.2‖ ^ (-s)) ∂(ρ.prod σ)).toReal := by
  unfold euclidOffDiagPairing
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun p => rieszKernel_nonneg hb _)
      (measurable_rieszKernel s bds).aestronglyMeasurable
  · intro p hp
    simp only [Set.mem_ofPred_eq, not_not] at hp
    rw [hp, sub_self, norm_zero, Real.zero_rpow (neg_ne_zero.mpr hs), mul_zero]

theorem lintegral_euclidEmpirical {N : ℕ} (X : ParticleConfig d N) (f : OneParticle d → ENNReal) :
    ∫⁻ x, f x ∂(euclidEmpirical X) = (N : ENNReal)⁻¹ * ∑ i, f (ParticlePosition X i) := by
  simp [euclidEmpirical, lintegral_smul_measure, lintegral_dirac]

instance sFinite_euclidEmpirical {N : ℕ} (X : ParticleConfig d N) :
    SFinite (euclidEmpirical X) := by
  unfold euclidEmpirical; infer_instance

section Density

variable {s bds : ℝ} {μ : OneParticle d → ℝ}

/-- Measurability of the (Lebesgue-valued) potential integrand. -/
theorem measurable_potentialIntegrand (hμ : Measurable μ) :
    Measurable fun p : OneParticle d × OneParticle d =>
      ENNReal.ofReal (bds * ‖p.1 - p.2‖ ^ (-s) * μ p.2) :=
  ENNReal.measurable_ofReal.comp ((measurable_rieszKernel s bds).mul (hμ.comp measurable_snd))

theorem potential_eq_toReal (hb : 0 ≤ bds) (hμ : Measurable μ) (hμ0 : ∀ x, 0 ≤ μ x)
    (x : OneParticle d) :
    ∫ y, bds * ‖x - y‖ ^ (-s) * μ y =
      (∫⁻ y, ENNReal.ofReal (bds * ‖x - y‖ ^ (-s) * μ y)).toReal :=
  integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y => mul_nonneg (rieszKernel_nonneg hb _) (hμ0 y))
    (((measurable_potentialIntegrand (s := s) (bds := bds) hμ).comp
      (measurable_const.prodMk measurable_id)).ennreal_toReal.aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun y => by
        simp only [Function.comp_apply]
        exact ENNReal.toReal_ofReal (mul_nonneg (rieszKernel_nonneg hb _) (hμ0 y))))

theorem potential_nonneg (hb : 0 ≤ bds) (hμ0 : ∀ x, 0 ≤ μ x) (x : OneParticle d) :
    0 ≤ ∫ y, bds * ‖x - y‖ ^ (-s) * μ y :=
  integral_nonneg fun y => mul_nonneg (rieszKernel_nonneg hb _) (hμ0 y)

theorem lintegral_kernel_withDensity (hμ : Measurable μ) (hμ0 : ∀ x, 0 ≤ μ x)
    (x : OneParticle d) :
    ∫⁻ y, ENNReal.ofReal (bds * ‖x - y‖ ^ (-s)) ∂
        (volume.withDensity fun x => ENNReal.ofReal (μ x)) =
      ∫⁻ y, ENNReal.ofReal (bds * ‖x - y‖ ^ (-s) * μ y) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_density hμ)
    (measurable_ofReal_rieszKernel_left s bds x)]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hμ0 y), mul_comm]

/-- `ofReal` of the potential is the Lebesgue integral of the kernel against `μ dx`. -/
theorem ofReal_potential (hb : 0 ≤ bds) (hμ : Measurable μ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hfin : ∀ x, ∫⁻ y, ENNReal.ofReal (bds * ‖x - y‖ ^ (-s) * μ y) < ⊤) (x : OneParticle d) :
    ENNReal.ofReal (∫ y, bds * ‖x - y‖ ^ (-s) * μ y) =
      ∫⁻ y, ENNReal.ofReal (bds * ‖x - y‖ ^ (-s)) ∂
        (volume.withDensity fun x => ENNReal.ofReal (μ x)) := by
  rw [lintegral_kernel_withDensity hμ hμ0, potential_eq_toReal hb hμ hμ0,
    ENNReal.ofReal_toReal (hfin x).ne]

/-- (3.6), cross term: `∬_{x≠y} g dμ_N dμ = N⁻¹ Σ_i (g*μ)(x_i)`. -/
theorem pairing_empirical_density {N : ℕ} (hs : s ≠ 0) (hb : 0 ≤ bds) (hμ : Measurable μ)
    (hμ0 : ∀ x, 0 ≤ μ x)
    (hfin : ∀ x, ∫⁻ y, ENNReal.ofReal (bds * ‖x - y‖ ^ (-s) * μ y) < ⊤)
    (X : ParticleConfig d N) :
    euclidOffDiagPairing s bds (euclidEmpirical X)
        (volume.withDensity fun x => ENNReal.ofReal (μ x)) =
      (N : ℝ)⁻¹ * ∑ i, ∫ y, bds * ‖ParticlePosition X i - y‖ ^ (-s) * μ y := by
  rw [euclidOffDiagPairing_eq_toReal_lintegral hs hb,
    lintegral_prod _ (measurable_ofReal_rieszKernel s bds).aemeasurable,
    lintegral_euclidEmpirical]
  simp only [← ofReal_potential hb hμ hμ0 hfin]
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal (potential_nonneg hb hμ0 _)]

/-- Symmetry of the pairing (the kernel is even). -/
theorem pairing_comm {s bds : ℝ} (hs : s ≠ 0) (hb : 0 ≤ bds) (ρ σ : Measure (OneParticle d))
    [SFinite ρ] [SFinite σ] :
    euclidOffDiagPairing s bds σ ρ = euclidOffDiagPairing s bds ρ σ := by
  rw [euclidOffDiagPairing_eq_toReal_lintegral hs hb, euclidOffDiagPairing_eq_toReal_lintegral hs hb,
    ← lintegral_prod_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]

/-- (3.6), self term: `∬_{x≠y} g dμ dμ = ∫ μ (g*μ)`. -/
theorem pairing_density_density (hs : s ≠ 0) (hb : 0 ≤ bds) (hμ : Measurable μ)
    (hμ0 : ∀ x, 0 ≤ μ x)
    (hfin : ∀ x, ∫⁻ y, ENNReal.ofReal (bds * ‖x - y‖ ^ (-s) * μ y) < ⊤) :
    euclidOffDiagPairing s bds (volume.withDensity fun x => ENNReal.ofReal (μ x))
        (volume.withDensity fun x => ENNReal.ofReal (μ x)) =
      ∫ x, (∫ y, bds * ‖x - y‖ ^ (-s) * μ y) * μ x := by
  have hhm : Measurable fun x => ∫ y, bds * ‖x - y‖ ^ (-s) * μ y := by
    have : Measurable fun x => ∫⁻ y, ENNReal.ofReal (bds * ‖x - y‖ ^ (-s) * μ y) :=
      (measurable_potentialIntegrand hμ).lintegral_prod_right'
    rw [funext fun x => potential_eq_toReal hb hμ hμ0 x]
    exact this.ennreal_toReal
  rw [euclidOffDiagPairing_eq_toReal_lintegral hs hb,
    lintegral_prod _ (measurable_ofReal_rieszKernel s bds).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_density hμ)
      ((measurable_ofReal_rieszKernel s bds).lintegral_prod_right'),
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => mul_nonneg (potential_nonneg hb hμ0 x) (hμ0 x))
      (hhm.mul hμ).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← ofReal_potential hb hμ hμ0 hfin, ← ENNReal.ofReal_mul (hμ0 x), mul_comm]

end Density

section Empirical

/-- (3.6), empirical self term: `∬_{x≠y} g dμ_N dμ_N = N⁻² Σ_{i,j} g(x_i - x_j)`. -/
theorem pairing_empirical_empirical {s bds : ℝ} {N : ℕ} (hN : N ≠ 0) (hs : s ≠ 0)
    (hb : 0 ≤ bds) (X : ParticleConfig d N) :
    euclidOffDiagPairing s bds (euclidEmpirical X) (euclidEmpirical X) =
      (N : ℝ)⁻¹ * ∑ i, ((N : ℝ)⁻¹ * ∑ j,
        bds * ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s)) := by
  rw [euclidOffDiagPairing_eq_toReal_lintegral hs hb,
    lintegral_prod _ (measurable_ofReal_rieszKernel s bds).aemeasurable,
    lintegral_euclidEmpirical]
  simp only [lintegral_euclidEmpirical]
  have hNi : (N : ENNReal)⁻¹ ≠ ⊤ := by simpa using hN
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top hNi
    (ENNReal.sum_ne_top.2 fun j _ => ENNReal.ofReal_ne_top))]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun j _ => ENNReal.ofReal_ne_top)]
    simp [ENNReal.toReal_ofReal (rieszKernel_nonneg hb _)]

end Empirical

end RieszPoincare.Providers.AgreeEuclid
