import RieszPoincare.Providers.BPFixed.Steps
import RieszPoincare.Providers.BoundedProfile.FailingTest
import RieszPoincare.Providers.WholeTail.SoftmaxField

set_option autoImplicit false

/-!
# Carrier facts for the fixed-level chain (E-46)

* `tagMeasure X` has mass `≤ 1`, and its pairing with a nonnegative test is
  `N^{-1}∑ⱼ φ(xⱼ − x₁)`, continuous in `X`;
* the test laws `ν_k = g_k² P_k` of a `BPTestSeq` are probability measures.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace RieszPoincare.Providers.BPFixed

open RieszPoincare.Providers.BoundedProfile RieszPoincare.Providers.EuclidBulk
open RieszPoincare.Providers.WholeMain (testMeasure)

variable {d : ℕ}

theorem tagMeasure_univ_le {N : ℕ} (X : ParticleConfig d N) : tagMeasure X Set.univ ≤ 1 := by
  unfold tagMeasure
  split_ifs with h
  · have hN : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast h.ne'
    simp [ENNReal.inv_mul_cancel hN (ENNReal.natCast_ne_top N)]
  · simp

theorem isFiniteMeasure_tagMeasure {N : ℕ} (X : ParticleConfig d N) :
    IsFiniteMeasure (tagMeasure X) :=
  ⟨lt_of_le_of_lt (tagMeasure_univ_le X) ENNReal.one_lt_top⟩

theorem lintegral_tagMeasure {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N)
    (f : OneParticle d → ℝ≥0∞) :
    ∫⁻ x, f x ∂(tagMeasure X) =
      (N : ℝ≥0∞)⁻¹ * ∑ j : Fin N, f (ParticlePosition X j - ParticlePosition X ⟨0, hN⟩) := by
  unfold tagMeasure
  rw [dif_pos hN, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, smul_eq_mul]

theorem tagPairing_tagMeasure {N : ℕ} (hN : 0 < N) (X : ParticleConfig d N)
    {φ : OneParticle d → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    tagPairing (tagMeasure X) φ =
      (N : ℝ)⁻¹ * ∑ j : Fin N, φ (ParticlePosition X j - ParticlePosition X ⟨0, hN⟩) := by
  unfold tagPairing
  rw [lintegral_tagMeasure hN, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun j _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (hφ _)]

theorem continuous_tagPairing {N : ℕ} {φ : OneParticle d → ℝ} (hφc : Continuous φ)
    (hφ : ∀ x, 0 ≤ φ x) :
    Continuous fun X : ParticleConfig d N => tagPairing (tagMeasure X) φ := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    have : (fun X : ParticleConfig d 0 => tagPairing (tagMeasure X) φ) = fun _ => 0 := by
      funext X; simp [tagPairing, tagMeasure]
    rw [this]; exact continuous_const
  · have e : (fun X : ParticleConfig d N => tagPairing (tagMeasure X) φ) = fun X =>
        (N : ℝ)⁻¹ * ∑ j : Fin N, φ (ParticlePosition X j - ParticlePosition X ⟨0, hN⟩) := by
      funext X; exact tagPairing_tagMeasure hN X hφ
    rw [e]
    refine continuous_const.mul (continuous_finsetSum _ fun j _ => hφc.comp ?_)
    exact (RieszPoincare.WholeTail.contDiff_particlePosition j).continuous.sub
      (RieszPoincare.WholeTail.contDiff_particlePosition _).continuous

theorem measurable_tagPairing (φ : OneParticle d → ℝ) (hφ : Measurable φ) :
    Measurable fun μ : Measure (OneParticle d) => tagPairing μ φ :=
  (Measure.measurable_lintegral hφ.ennreal_ofReal).ennreal_toReal

/-- The test laws `ν_k = g_k² P_k` of a `BPTestSeq` are probability measures. -/
theorem bpNu_isProbability {s bds B L C₁ κ α : ℝ} (hP : BPParams d s bds) {N : ℕ → ℕ}
    {βs : ℕ → ℝ} {bs : ℕ → OneParticle d → ℝ} {g : ∀ k, ParticleConfig d (N k) → ℝ}
    (hseq : BPTestSeq d s bds B L C₁ κ α N βs bs g) (k : ℕ) :
    IsProbabilityMeasure (bpNu d s bds N βs bs g k) := by
  obtain ⟨hd, hs1, _, hb⟩ := hP
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < d := by omega
  obtain ⟨-, -, hβ, hbc, hg, -, hg1, -⟩ := hseq
  have := bpLaw_isProbability (N := N k) (bds := bds) (β := βs k) hd0 hs0
    (by have := (hβ k).1; positivity) (hbc k).2.1.2.2.1
  constructor
  rw [RieszPoincare.Providers.WholeFTR.testMeasure_eq_ofReal (hg k).1.continuous (hg k).2
    MeasurableSet.univ, Measure.restrict_univ, hg1 k, ENNReal.ofReal_one]

end RieszPoincare.Providers.BPFixed
