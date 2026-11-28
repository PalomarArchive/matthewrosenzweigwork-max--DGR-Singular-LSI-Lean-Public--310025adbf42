import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.LawVariance
import Tablet.PhysicalEnergy
import RieszPoincare.Defs.EuclidModulatedLaw
import RieszPoincare.Defs.EuclidLiteralModulatedLaw
import RieszPoincare.Providers.AgreeEuclid.Agree
set_option autoImplicit false

/-!
# Agreement of the expanded and literal Euclidean modulated laws: the well case

Provider for the frozen `RieszPoincareDraft.euclidModulatedLaw_agree_well_DRAFT`.
The sealed gap-case argument only uses that the density `μ` is nonnegative, measurable and has
finite Riesz potential at every point.  For `μ = Z_V⁻¹ e^{-V}` with `V` continuous this holds
because `μ` is continuous (hence bounded near each point) and integrable (if `e^{-V}` is not
integrable, the Bochner integral `Z_V` is `0` and `μ ≡ 0`).
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ContDiff

namespace RieszPoincare.Providers.Well

open RieszPoincareDraft RieszPoincare.Providers.AgreeEuclid

/-- Riesz potential of a continuous nonnegative integrable density is finite everywhere. -/
theorem lintegral_potential_lt_top_of_continuous {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (hsd : s < d) (bds : ℝ) {μ : OneParticle d → ℝ} (hμc : Continuous μ)
    (hμ0 : ∀ y, 0 ≤ μ y)
    (hint : ∫⁻ y, ENNReal.ofReal (μ y) < ⊤) (x : OneParticle d) :
    ∫⁻ y, ENNReal.ofReal (bds * ‖x - y‖ ^ (-s) * μ y) < ⊤ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
    hμc.continuousOn
  set g : OneParticle d → ENNReal :=
    (ball (0 : OneParticle d) 1).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-s))) with hg
  have key : ∀ y, ENNReal.ofReal (bds * ‖x - y‖ ^ (-s) * μ y) ≤
      ENNReal.ofReal (|bds| * M) * g (y - x)
        + ENNReal.ofReal |bds| * ENNReal.ofReal (μ y) := by
    intro y
    have hr : 0 ≤ ‖x - y‖ ^ (-s) := Real.rpow_nonneg (norm_nonneg _) _
    have hμy := hμ0 y
    by_cases hy : ‖y - x‖ < 1
    · have hmem : y - x ∈ ball (0 : OneParticle d) 1 := by simpa using hy
      have hyb : y ∈ closedBall x 1 := by
        rw [mem_closedBall, dist_eq_norm]; exact hy.le
      have hMy := hM y hyb
      rw [Real.norm_eq_abs, abs_of_nonneg hμy] at hMy
      have hM0 : 0 ≤ M := le_trans hμy hMy
      rw [hg, Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity)]
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      rw [norm_sub_rev y x]
      calc bds * ‖x - y‖ ^ (-s) * μ y
          ≤ |bds| * ‖x - y‖ ^ (-s) * μ y := by gcongr; exact le_abs_self _
        _ ≤ |bds| * ‖x - y‖ ^ (-s) * M := by gcongr
        _ = |bds| * M * ‖x - y‖ ^ (-s) := by ring
    · have hnot : y - x ∉ ball (0 : OneParticle d) 1 := by simpa using hy
      rw [hg, Set.indicator_of_notMem hnot, mul_zero, zero_add,
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 ≤ ‖x - y‖ := by rw [norm_sub_rev]; linarith
      have h2 : ‖x - y‖ ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
      calc bds * ‖x - y‖ ^ (-s) * μ y
          ≤ |bds| * ‖x - y‖ ^ (-s) * μ y := by gcongr; exact le_abs_self _
        _ ≤ |bds| * 1 * μ y := by gcongr
        _ = |bds| * μ y := by ring
  have hgm : Measurable g :=
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)).indicator
      measurableSet_ball
  refine lt_of_le_of_lt (lintegral_mono key) ?_
  have hgx : Measurable fun y => g (y - x) := hgm.comp (measurable_id.sub_const x)
  rw [lintegral_add_left (hgx.const_mul _), lintegral_const_mul _ hgx,
    lintegral_sub_right_eq_self g x, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_indicator_ball_rpow_lt_top hd hsd), ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint⟩

/-- Agreement for any nonnegative measurable density with finite Riesz potential everywhere
(the sealed gap-case argument, with the density left general). -/
theorem euclidModulatedLaw_agree_of_finite_potential {d : ℕ} {s : ℝ} (hs0 : 0 < s) (bds : ℝ)
    (hb : 0 < bds) {N : ℕ} (hN : 2 ≤ N) (β : ℝ) (μ : OneParticle d → ℝ)
    (hμm : Measurable μ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hfin : ∀ x, ∫⁻ y, ENNReal.ofReal (bds * ‖x - y‖ ^ (-s) * μ y) < ⊤) :
    EuclidModulatedLaw (N := N) μ s bds β = EuclidLiteralModulatedLaw (N := N) μ s bds β := by
  have hsne : s ≠ 0 := hs0.ne'
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : N ≠ 0 := by omega
  unfold EuclidModulatedLaw EuclidLiteralModulatedLaw
  refine withDensity_normalized_congr _ (fun X => ?_)
  beta_reduce
  by_cases hβ0 : β = 0
  · subst hβ0
    simp [InteractionWeight]
  have hcoup : s * bds * β ≠ 0 := mul_ne_zero (mul_ne_zero hsne hb.ne') hβ0
  rw [if_neg hβ0]
  by_cases hX : X ∈ CollisionSet d N
  · simp [InteractionWeight, hcoup, hX]
  rw [if_neg hX]
  simp only [InteractionWeight, hcoup, hX, if_false, and_false]
  rw [← Real.exp_add]
  congr 1
  have hP12 := pairing_empirical_density hsne hb.le hμm hμ0 hfin X
  have hP21 := pairing_comm hsne hb.le (euclidEmpirical X)
    (volume.withDensity fun x => ENNReal.ofReal (μ x))
  have hP11 := pairing_empirical_empirical hN0 hsne hb.le X
  have hP22 := pairing_density_density hsne hb.le hμm hμ0 hfin
  have hsym := sum_sum_eq_two_mul_sum_lt
    (fun i j => bds * ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s))
    (fun i j => by simp only [norm_sub_rev])
    (fun i => by simp only [sub_self, norm_zero, Real.zero_rpow (neg_ne_zero.mpr hsne), mul_zero])
  unfold EuclidModulatedEnergy
  simp only []
  rw [hP21, hP12, hP11, hP22, pairInteraction_eq hsne, ← Finset.mul_sum, hsym]
  have hpull : (∑ i, ∑ j, if i < j then
        bds * ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s) else 0) =
      bds * ∑ i, ∑ j, if i < j then
        ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s) else 0 := by
    simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [hpull]
  generalize (∑ i, ∑ j, if i < j then
    ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s) else 0) = S
  generalize (∑ i, ∫ (y : OneParticle d), bds * ‖ParticlePosition X i - y‖ ^ (-s) *
    μ y) = H
  generalize (∫ (x : OneParticle d), (∫ (y : OneParticle d), bds * ‖x - y‖ ^ (-s) *
    μ y) * μ x) = J
  field_simp
  ring

/-- Provider for `RieszPoincareDraft.euclidModulatedLaw_agree_well_DRAFT` (identical type). -/
theorem euclidModulatedLaw_agree_well (d : ℕ) (hd : 2 ≤ d) (s bds lam Lam C0 : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (hlam : 0 < lam) (hLam : 0 < Lam) (hC0 : 0 ≤ C0) :
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
    ∀ V : OneParticle d → ℝ, LocallyLipschitz V →
    ∀ x₀ : OneParticle d,
      (∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        ∀ ξ : OneParticle d,
        ∫ x, V x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ ≤ Lam * ‖ξ‖ ^ 2 * ∫ x, φ x) →
      (∀ᵐ x, lam * ‖x - x₀‖ ^ 2 - C0 ≤ inner ℝ (x - x₀) (gradient V x)) →
      EuclidModulatedLaw (N := N)
          (fun x => (ReferencePartition V (fun _ => 1))⁻¹ * Real.exp (-V x)) s bds β =
        EuclidLiteralModulatedLaw (N := N)
          (fun x => (ReferencePartition V (fun _ => 1))⁻¹ * Real.exp (-V x)) s bds β := by
  intro N hN β _hβ V hV _x₀ _hHess _hrad
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set Z := ReferencePartition V (fun _ => 1) with hZ
  have hZ0 : 0 ≤ Z := by
    rw [hZ]; unfold ReferencePartition
    exact integral_nonneg fun x => by simp only [one_mul]; exact (Real.exp_pos _).le
  have hcont : Continuous fun x => Z⁻¹ * Real.exp (-V x) :=
    continuous_const.mul (Real.continuous_exp.comp hV.continuous.neg)
  have hμ0 : ∀ x, 0 ≤ Z⁻¹ * Real.exp (-V x) := fun x =>
    mul_nonneg (inv_nonneg.2 hZ0) (Real.exp_pos _).le
  have hint : Integrable fun x => Z⁻¹ * Real.exp (-V x) := by
    by_cases hI : Integrable fun x => Real.exp (-V x)
    · exact hI.const_mul _
    · have : Z = 0 := by
        rw [hZ]; unfold ReferencePartition
        simp only [one_mul]
        exact integral_undef hI
      simp [this]
  refine euclidModulatedLaw_agree_of_finite_potential hs0 bds hb hN β _ hcont.measurable hμ0
    (lintegral_potential_lt_top_of_continuous (by omega) hs0.le hsd bds hcont hμ0 ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hμ0)]
  exact ENNReal.ofReal_lt_top

end RieszPoincare.Providers.Well
