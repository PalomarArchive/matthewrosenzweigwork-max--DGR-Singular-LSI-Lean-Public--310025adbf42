module

public import RieszPoincare.Providers.Convex.TorusMeasure
public import RieszPoincare.Defs.TorusModulatedEnergy
public import Tablet.BackgroundPairMean
public import Tablet.PairEnergy

@[expose] public section

set_option autoImplicit false

/-!
# The four off-diagonal pairings of (3.5) on the torus

For an even, integrable, measurable kernel `g` on `𝕋^d` with `g 0 = 0` and a continuous
nonnegative density `μ`, the pieces of the literal modulated energy (main L1704–L1745) are
* `∬_{x≠y} g dμ_N dμ_N = N⁻¹ Σ_i N⁻¹ Σ_j g(x_i - x_j)`,
* `∬_{x≠y} g dμ_N dμ = ∬_{x≠y} g dμ dμ_N = N⁻¹ Σ_i (g*μ)(x_i)`,
* `∬_{x≠y} g dμ dμ = ∫ (g*μ) μ`.
The off-diagonal restriction is invisible because `g 0 = 0`; all integrals are finite because
`g ∈ L¹` and `μ` is bounded (continuous on the compact torus).
-/

open MeasureTheory Set
open scoped ENNReal

namespace RieszPoincare.Providers.Convex

open RieszPoincareDraft

variable {d : ℕ}

section Pairing

variable {g μ : UnitAddTorus (Fin d) → ℝ}

theorem torusOffDiagPairing_eq_integral (hg0 : g 0 = 0) (ρ σ : Measure (UnitAddTorus (Fin d))) :
    torusOffDiagPairing g ρ σ = ∫ p, g (p.1 - p.2) ∂(ρ.prod σ) := by
  unfold torusOffDiagPairing
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
  simp only [Set.mem_ofPred_eq, not_not] at hp
  rw [hp, sub_self, hg0]

theorem measurable_kernel_sub (hgm : Measurable g) :
    Measurable fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) => g (p.1 - p.2) :=
  hgm.comp (measurable_fst.sub measurable_snd)

theorem exists_bound (hμc : Continuous μ) : ∃ M, ∀ x, ‖μ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_range hμc).isBounded.exists_norm_le
  exact ⟨M, fun x => hM _ (mem_range_self x)⟩

theorem integral_density (hμc : Continuous μ) (hμ0 : ∀ x, 0 ≤ μ x)
    (F : UnitAddTorus (Fin d) → ℝ) :
    ∫ y, F y ∂((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (μ x))
      = ∫ y, μ y * F y := by
  have hρ : Measurable fun x : UnitAddTorus (Fin d) => ENNReal.ofReal (μ x) :=
    ENNReal.measurable_ofReal.comp hμc.measurable
  rw [integral_withDensity_eq_integral_toReal_smul hρ
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (hμ0 _)]

theorem integrable_density_mul (hμc : Continuous μ) {F : UnitAddTorus (Fin d) → ℝ}
    (hF : Integrable F) : Integrable (fun y => μ y * F y) := by
  obtain ⟨M, hM⟩ := exists_bound hμc
  exact hF.bdd_mul hμc.aestronglyMeasurable (Filter.Eventually.of_forall hM)

theorem integrable_density (hμc : Continuous μ) (hμ0 : ∀ x, 0 ≤ μ x)
    {F : UnitAddTorus (Fin d) → ℝ} (hF : Integrable F) :
    Integrable F
      ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (μ x)) := by
  have hρ : Measurable fun x : UnitAddTorus (Fin d) => ENNReal.ofReal (μ x) :=
    ENNReal.measurable_ofReal.comp hμc.measurable
  rw [integrable_withDensity_iff_integrable_smul' hρ
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hμ0 _), smul_eq_mul]
  exact integrable_density_mul hμc hF

theorem backgroundPotential_eq (x : UnitAddTorus (Fin d)) :
    BackgroundPotential g μ x = ∫ y, μ y * g (x - y) := by
  simp [BackgroundPotential, convolution_def]

/-- Empirical–empirical pairing. -/
theorem pairing_empirical_empirical (hg0 : g 0 = 0) (hgm : Measurable g) {N : ℕ}
    (X : Configuration d N) :
    torusOffDiagPairing g (torusEmpirical X) (torusEmpirical X) =
      (N : ℝ)⁻¹ * ∑ i, ((N : ℝ)⁻¹ * ∑ j, g (X i - X j)) := by
  rw [torusOffDiagPairing_eq_integral hg0, integral_torusEmpirical_prod X _ _
    (measurable_kernel_sub hgm) fun i => integrable_torusEmpirical X _]
  simp_rw [integral_torusEmpirical]

/-- Empirical–density pairing. -/
theorem pairing_empirical_density (hg0 : g 0 = 0) (hgm : Measurable g) (hgi : Integrable g)
    (hμc : Continuous μ) (hμ0 : ∀ x, 0 ≤ μ x) {N : ℕ} (X : Configuration d N) :
    torusOffDiagPairing g (torusEmpirical X)
        ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (μ x)) =
      (N : ℝ)⁻¹ * ∑ i, BackgroundPotential g μ (X i) := by
  rw [torusOffDiagPairing_eq_integral hg0, integral_torusEmpirical_prod X _ _
    (measurable_kernel_sub hgm) fun i => integrable_density hμc hμ0 (hgi.comp_sub_left (X i))]
  simp_rw [integral_density hμc hμ0, backgroundPotential_eq]

/-- Density–empirical pairing (evenness of `g`). -/
theorem pairing_density_empirical (hg0 : g 0 = 0) (hgm : Measurable g) (hgi : Integrable g)
    (hge : ∀ x, g (-x) = g x) (hμc : Continuous μ) (hμ0 : ∀ x, 0 ≤ μ x) {N : ℕ}
    (X : Configuration d N) :
    torusOffDiagPairing g
        ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (μ x))
        (torusEmpirical X) =
      (N : ℝ)⁻¹ * ∑ i, BackgroundPotential g μ (X i) := by
  rw [← pairing_empirical_density hg0 hgm hgi hμc hμ0 X, torusOffDiagPairing_eq_integral hg0,
    torusOffDiagPairing_eq_integral hg0, ← integral_prod_swap]
  congr 1; funext z
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← hge, neg_sub]

/-- Density–density pairing: `∬ g(x-y) μ(x) μ(y) = ∫ (g*μ) μ`. -/
theorem pairing_density_density (hg0 : g 0 = 0) (hgi : Integrable g)
    (hμc : Continuous μ) (hμ0 : ∀ x, 0 ≤ μ x) :
    torusOffDiagPairing g
        ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (μ x))
        ((volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (μ x)) =
      BackgroundPairMean g μ := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have hρ : Measurable fun x : UnitAddTorus (Fin d) => ENNReal.ofReal (μ x) :=
    ENNReal.measurable_ofReal.comp hμc.measurable
  have hμi : Integrable μ := hμc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hρ2 : Measurable fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      ENNReal.ofReal (μ z.1) * ENNReal.ofReal (μ z.2) :=
    (hρ.comp measurable_fst).mul (hρ.comp measurable_snd)
  rw [torusOffDiagPairing_eq_integral hg0, prod_withDensity hρ hρ,
    integral_withDensity_eq_integral_toReal_smul hρ2 (Filter.Eventually.of_forall fun _ =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  have hI : Integrable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      μ p.1 * (μ p.2 * g (p.1 - p.2)))
      ((volume : Measure (UnitAddTorus (Fin d))).prod volume) := by
    obtain ⟨M, hM⟩ := exists_bound hμc
    have h1 := hμi.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hgi (μ := volume)
    simp only [ContinuousLinearMap.mul_apply'] at h1
    exact h1.bdd_mul (hμc.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hM p.1)
  have e : ∀ p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d),
      (ENNReal.ofReal (μ p.1) * ENNReal.ofReal (μ p.2)).toReal • g (p.1 - p.2) =
        μ p.1 * (μ p.2 * g (p.1 - p.2)) := by
    intro p
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hμ0 _), ENNReal.toReal_ofReal (hμ0 _),
      smul_eq_mul, mul_assoc]
  simp_rw [e]
  rw [integral_prod _ hI]
  unfold BackgroundPairMean
  congr 1; funext x
  show ∫ y, μ x * (μ y * g (x - y)) = _
  rw [integral_const_mul, backgroundPotential_eq, mul_comm]

end Pairing

theorem sum_sum_eq_two_mul_sum_lt' {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by
  have h1 : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [hdiag]
    · simp [h, h.not_gt, hsymm i j]
  calc ∑ i, ∑ j, f i j
      = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f j i else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
    _ = (∑ i, ∑ j, if i < j then f i j else 0) + ∑ i, ∑ j, if j < i then f j i else 0 := by
        simp only [Finset.sum_add_distrib]
    _ = (∑ i, ∑ j, if i < j then f i j else 0) + ∑ j, ∑ i, if j < i then f j i else 0 := by
        rw [Finset.sum_comm (f := fun i j => if j < i then f j i else 0)]
    _ = 2 * ∑ i, ∑ j, if i < j then f i j else 0 := by ring

/-- Splitting identity (3.6): `β N F_N(X, μ) = β (H_N(X) - Σ_i (g*μ)(x_i) + N/2 ∫ μ (g*μ))`. -/
theorem neg_mul_energy_eq {g μ : UnitAddTorus (Fin d) → ℝ} {s a : ℝ}
    (hgdef : g = RieszKernel d s a 0) (hg0 : g 0 = 0) (hgm : Measurable g) (hgi : Integrable g)
    (hge : ∀ x, g (-x) = g x) (hμc : Continuous μ) (hμ0 : ∀ x, 0 ≤ μ x) {N : ℕ} (hN : N ≠ 0)
    (β : ℝ) (X : Configuration d N) :
    -β * (N : ℝ) * TorusModulatedEnergy μ s a X =
      -β * (PairEnergy g X - (∑ i : Fin N, BackgroundPotential g μ (X i))
        + (N : ℝ) * (BackgroundPairMean g μ / 2)) := by
  unfold TorusModulatedEnergy
  simp only [← hgdef]
  rw [pairing_empirical_empirical hg0 hgm, pairing_empirical_density hg0 hgm hgi hμc hμ0,
    pairing_density_empirical hg0 hgm hgi hge hμc hμ0, pairing_density_density hg0 hgi hμc hμ0]
  unfold PairEnergy
  have hsym := sum_sum_eq_two_mul_sum_lt' (fun i j => g (X i - X j))
    (fun i j => by show g (X i - X j) = g (X j - X i); rw [← hge, neg_sub]) (fun i => by simp only [sub_self, hg0])
  have hpull : ∑ i, ((N : ℝ)⁻¹ * ∑ j, g (X i - X j)) =
      (N : ℝ)⁻¹ * ∑ i, ∑ j, g (X i - X j) := by rw [Finset.mul_sum]
  rw [hpull, hsym]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  generalize (∑ i : Fin N, ∑ j : Fin N, if i < j then g (X i - X j) else 0) = S
  generalize (∑ i : Fin N, BackgroundPotential g μ (X i)) = H
  generalize BackgroundPairMean g μ = J
  field_simp
  ring

end RieszPoincare.Providers.Convex
