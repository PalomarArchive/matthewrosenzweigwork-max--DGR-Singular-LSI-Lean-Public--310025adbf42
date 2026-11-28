import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.LawVariance
import Tablet.PhysicalEnergy
import RieszPoincare.Defs.EuclidModulatedLaw
import RieszPoincare.Defs.EuclidLiteralModulatedLaw
import RieszPoincare.Providers.AgreeEuclid.Potential
import RieszPoincare.Providers.AgreeEuclid.Pairing
set_option autoImplicit false

/-!
# Agreement of the expanded and literal Euclidean modulated laws

Provider for the frozen `RieszPoincareDraft.euclidModulatedLaw_agree_gap_DRAFT`
(node `eq:modulated-law-definition#agree-gap`).  The unnormalized weights agree pointwise
(splitting identity (3.6) off collisions, `0` at collisions for `β ≠ 0`, `1` at `β = 0`), so the
normalized laws coincide.
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincare.Providers.AgreeEuclid

open RieszPoincareDraft

theorem sum_sum_eq_two_mul_sum_lt {N : ℕ} (f : Fin N → Fin N → ℝ) (hsymm : ∀ i j, f i j = f j i)
    (hdiag : ∀ i, f i i = 0) :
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

theorem pairInteraction_eq {d N : ℕ} {s : ℝ} (hs : s ≠ 0) (bds β : ℝ) (X : ParticleConfig d N) :
    PairInteraction s (s * bds * β) 0 X = bds * β / N * ∑ i, ∑ j,
      if i < j then ‖ParticlePosition X i - ParticlePosition X j‖ ^ (-s) else 0 := by
  unfold PairInteraction RieszKernel
  simp only [if_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · field_simp
  · simp

theorem withDensity_normalized_congr {α : Type*} [MeasurableSpace α] (R : Measure α)
    {w₁ w₂ : α → ℝ} (h : ∀ X, w₁ X = w₂ X) :
    R.withDensity (fun X => ENNReal.ofReal (w₁ X / ∫ Y, w₁ Y ∂R)) =
      R.withDensity (fun X => ENNReal.ofReal (w₂ X / ∫ Y, w₂ Y ∂R)) := by
  rw [funext h]

/-- Provider for `RieszPoincareDraft.euclidModulatedLaw_agree_gap_DRAFT` (identical type). -/
theorem euclidModulatedLaw_agree_gap (d : ℕ) (hd : 2 ≤ d) (s bds : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds) :
    ∀ L κ α : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
    ∀ m : OneParticle d → ℝ, 0 ≤ L → LipschitzWith L.toNNReal m → ∫ x, Real.exp (m x) = 1 →
      ((∀ φ : OneParticle d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
          ∀ ξ : OneParticle d,
          -κ * ‖ξ‖ ^ 2 * ∫ x, φ x ≤ ∫ x, m x * fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ) ∨
       (0 ≤ α ∧ α ≤ 1 ∧ s + 1 - α < (d : ℝ) ∧
          (0 < α → Differentiable ℝ m ∧
            ∀ x y, ‖fderiv ℝ m x - fderiv ℝ m y‖ ≤ L * ‖x - y‖ ^ α))) →
      EuclidModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β =
        EuclidLiteralModulatedLaw (N := N) (fun x => Real.exp (m x)) s bds β := by
  intro L κ α N hN β hβ m hL hm hnorm _hreg
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsne : s ≠ 0 := hs0.ne'
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN0 : N ≠ 0 := by omega
  have hμm : Measurable fun x => Real.exp (m x) :=
    Real.measurable_exp.comp hm.continuous.measurable
  have hμ0 : ∀ x, 0 ≤ Real.exp (m x) := fun x => (Real.exp_pos _).le
  have hint : Integrable (fun x => Real.exp (m x)) :=
    Integrable.of_integral_ne_zero (by rw [hnorm]; exact one_ne_zero)
  have hfin : ∀ x, ∫⁻ y, ENNReal.ofReal (bds * ‖x - y‖ ^ (-s) * Real.exp (m y)) < ⊤ :=
    lintegral_potential_lt_top (by omega) hs0.le hsd bds hm hint.lintegral_lt_top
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
    (volume.withDensity fun x => ENNReal.ofReal (Real.exp (m x)))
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
    Real.exp (m y)) = H
  generalize (∫ (x : OneParticle d), (∫ (y : OneParticle d), bds * ‖x - y‖ ^ (-s) *
    Real.exp (m y)) * Real.exp (m x)) = J
  field_simp
  ring

end RieszPoincare.Providers.AgreeEuclid
