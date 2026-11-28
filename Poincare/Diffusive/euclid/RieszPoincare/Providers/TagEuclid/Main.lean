import Tablet.GibbsLaw
import Tablet.ReferenceLaw
import Tablet.LawVariance
import Tablet.PhysicalEnergy
import RieszPoincare.Providers.TagEuclid.Marginal
import RieszPoincare.Providers.TagEuclid.OneParticleTest

/-!
# Provider for `RieszPoincareDraft.pr_tag_euclid_DRAFT` (`pr:tag#euclid`)
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace RieszPoincare.Providers.TagEuclid

/-- The frozen Euclidean Gibbs law is a probability measure. -/
theorem gibbsLaw_isProbability (d : ℕ) (hd : 2 ≤ d) (s bds K : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds)
    (N : ℕ) (hN : 1 ≤ N) (β : ℝ) (hβ0 : 0 ≤ β)
    (q : OneParticle d → ℝ) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1)
    (hK : ∀ᵐ x, ∫ y, bds * ‖x - y‖ ^ (-s) * q y ≤ K) :
    IsProbabilityMeasure
      (GibbsLaw (N := N) (ReferenceLaw (fun _ => 0) q) s (s * bds * β) 0) := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1 : 1 ≤ d := by omega
  set ν := ReferenceLaw (fun _ => 0) q with hν
  have := referenceLaw_isProbability q hq0 hq1
  have := referenceLaw_nullSingleton hd1 q hq1
  have hK0 := K_nonneg s bds K hb.le q hq0 hK
  have hKae := kernel_bound_ae hd1 hb.le hs0.le hsd q hqm hq0 hq1 hK
  have hθ : 0 ≤ β / (N : ℝ) := by positivity
  have hg0 := rieszG_nonneg (d := d) (s := s) hb.le
  have hZ0 := gasZ_ne_zero ν (rieszG s bds) (measurable_rieszG s bds) (rieszG_symm s bds) hg0
    hθ hK0 hKae N
  have hZtop : gasZ ν (rieszG s bds) (β / N) N ≠ ⊤ :=
    ((gasZ_le_one ν _ hg0 hθ _).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  · constructor
    have hmap := gibbsLaw_map_apply hs0 hb hβ0 ν hZ0 (0 : Fin (n + 1)) MeasurableSet.univ
    rw [Measure.map_apply (measurable_particlePosition 0) MeasurableSet.univ,
      Set.preimage_univ] at hmap
    rw [hmap]
    simp only [Set.indicator_univ, Pi.one_apply, one_mul]
    exact ENNReal.inv_mul_cancel hZ0 hZtop

theorem pr_tag_euclid (d : ℕ) (hd : 2 ≤ d) (s bds B K : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (hb : 0 < bds) :
    ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ B →
    ∀ q : OneParticle d → ℝ, Measurable q → (∀ x, 0 ≤ q x) → ∫ x, q x = 1 →
      (∀ᵐ x, ∫ y, bds * ‖x - y‖ ^ (-s) * q y ≤ K) →
      let ν := ReferenceLaw (fun _ => 0) q
      let P := GibbsLaw (N := N) ν s (s * bds * β) 0
      (∀ i : Fin N,
        ENNReal.ofReal (Real.exp (-B * K * Real.exp (B * K))) • ν ≤
          P.map (fun X => ParticlePosition X i) ∧
        P.map (fun X => ParticlePosition X i) ≤ ENNReal.ofReal (Real.exp (B * K)) • ν) ∧
      (∀ C : ℝ, 0 ≤ C →
        (∀ f : ParticleConfig d N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          LawVariance P f ≤ C * PhysicalEnergy P f) →
        ∀ h : OneParticle d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
          LawVariance ν h ≤ Real.exp (B * K * (1 + Real.exp (B * K))) * C *
            ∫ x, ‖gradient h x‖ ^ 2 ∂ν) := by
  intro N hN β hβ0 hβB q hqm hq0 hq1 hK ν P
  have hmarg := marginal_bounds d hd s bds B K hs hsd hb N hN β hβ0 hβB q hqm hq0 hq1 hK
  refine ⟨hmarg, ?_⟩
  intro C hC hPoinc h hh hhc
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hK0 := K_nonneg s bds K hb.le q hq0 hK
  have hBK : 0 ≤ B * K := mul_nonneg (hβ0.trans hβB) hK0
  have := referenceLaw_isProbability q hq0 hq1
  have hPprob : IsProbabilityMeasure P :=
    gibbsLaw_isProbability d hd s bds K hs hsd hb N (by omega) β hβ0 q hqm hq0 hq1 hK
  let i : Fin N := ⟨0, by omega⟩
  obtain ⟨hlow, hup⟩ := hmarg i
  have hpos := measurable_particlePosition (d := d) i
  set Pi := P.map (fun X => ParticlePosition X i) with hPi
  have : IsProbabilityMeasure Pi := Measure.isProbabilityMeasure_map hpos.aemeasurable
  -- bounds on `h` and its derivative
  obtain ⟨Mh, hMh⟩ := hh.continuous.bounded_above_of_compact_support hhc
  obtain ⟨Md, hMd⟩ := (hh.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hhc.fderiv ℝ)
  have hhd : Differentiable ℝ h := hh.differentiable (by simp)
  -- Poincaré for the one-particle test on the full law
  set f : ParticleConfig d N → ℝ := fun X => h (ParticlePosition X i) with hfdef
  have hfs : ContDiff ℝ ∞ f := hh.comp (posCLM i).contDiff
  have hVP : variance f P ≤ C * ∫ X, ‖gradient f X‖ ^ 2 ∂P :=
    poincare_of_bounded P C (fun g hg1 hg2 => hPoinc g hg1 hg2) f hfs Mh
      (fun X => by rw [← Real.norm_eq_abs]; exact hMh _) Md
      (fun X => by rw [hfdef, norm_fderiv_comp_pos i h hhd X]; exact hMd _)
  have hvarmap : variance h Pi = variance f P :=
    variance_map hh.continuous.aemeasurable hpos.aemeasurable
  -- variance comparison
  set m := ∫ y, h y ∂Pi
  set u : OneParticle d → ℝ := fun y => (h y - m) ^ 2 with hudef
  have hu0 : ∀ y, 0 ≤ u y := fun y => sq_nonneg _
  have hum : AEStronglyMeasurable u ν := ((hh.continuous.sub continuous_const).pow 2).aestronglyMeasurable
  have hubd : ∀ y, ‖u y‖ ≤ (Mh + |m|) ^ 2 := by
    intro y
    rw [Real.norm_eq_abs, hudef, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |h y - m| ≤ |h y| + |m| := abs_sub _ _
      _ ≤ Mh + |m| := by rw [← Real.norm_eq_abs (h y)]; linarith [hMh y]
  have huν : Integrable u ν := Integrable.of_bound hum _ (Filter.Eventually.of_forall hubd)
  have huPi : Integrable u Pi := Integrable.of_bound
    ((hh.continuous.sub continuous_const).pow 2).aestronglyMeasurable _
    (Filter.Eventually.of_forall hubd)
  set G : OneParticle d → ℝ := fun y => ‖gradient h y‖ ^ 2 with hGdef
  have hGcont : Continuous G := by
    simp only [hGdef, norm_gradient_eq]
    exact (hh.continuous_fderiv (by simp)).norm.pow 2
  have hGbd : ∀ y, ‖G y‖ ≤ Md ^ 2 := by
    intro y
    rw [Real.norm_eq_abs, hGdef, abs_pow, abs_norm, norm_gradient_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hMd y) 2
  have hGν : Integrable G ν := Integrable.of_bound hGcont.aestronglyMeasurable _
    (Filter.Eventually.of_forall hGbd)
  have hGPi : Integrable G Pi := Integrable.of_bound hGcont.aestronglyMeasurable _
    (Filter.Eventually.of_forall hGbd)
  have henmap : ∫ X, ‖gradient f X‖ ^ 2 ∂P = ∫ y, G y ∂Pi := by
    rw [hPi, integral_map hpos.aemeasurable hGcont.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp only [norm_gradient_eq, hfdef, hGdef]
    rw [norm_fderiv_comp_pos i h hhd X]
  have hVPi : variance h Pi ≤ C * ∫ y, G y ∂Pi := by
    rw [hvarmap, ← henmap]; exact hVP
  have hVν : LawVariance ν h ≤ ∫ y, u y ∂ν := by
    unfold LawVariance
    rw [← variance_sub_const hh.continuous.aestronglyMeasurable m]
    exact variance_le_expectation_sq (hh.continuous.sub continuous_const).aestronglyMeasurable
  have hVPi_eq : variance h Pi = ∫ y, u y ∂Pi := variance_eq_integral hh.continuous.aemeasurable
  set a := B * K * Real.exp (B * K) with ha
  have hlow' : ENNReal.ofReal (Real.exp (-a)) • ν ≤ ENNReal.ofReal 1 • Pi := by
    rw [ENNReal.ofReal_one, one_smul]
    convert hlow using 3
    rw [ha]; ring_nf
  have hup' : ENNReal.ofReal 1 • Pi ≤ ENNReal.ofReal (Real.exp (B * K)) • ν := by
    rw [ENNReal.ofReal_one, one_smul]; exact hup
  have h1 := integral_mul_le_of_smul_le (Real.exp_pos _).le zero_le_one hlow' hu0 huν huPi
  have h2 := integral_mul_le_of_smul_le zero_le_one (Real.exp_pos _).le hup'
    (fun y => sq_nonneg _) hGPi hGν
  rw [one_mul] at h1 h2
  have hchain : Real.exp (-a) * ∫ y, u y ∂ν ≤ C * (Real.exp (B * K) * ∫ y, G y ∂ν) := by
    calc Real.exp (-a) * ∫ y, u y ∂ν ≤ ∫ y, u y ∂Pi := h1
      _ = variance h Pi := hVPi_eq.symm
      _ ≤ C * ∫ y, G y ∂Pi := hVPi
      _ ≤ C * (Real.exp (B * K) * ∫ y, G y ∂ν) := mul_le_mul_of_nonneg_left h2 hC
  have hexp : Real.exp (B * K * (1 + Real.exp (B * K))) = Real.exp a * Real.exp (B * K) := by
    rw [← Real.exp_add, ha]; ring_nf
  calc LawVariance ν h ≤ ∫ y, u y ∂ν := hVν
    _ = Real.exp a * (Real.exp (-a) * ∫ y, u y ∂ν) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp a * (C * (Real.exp (B * K) * ∫ y, G y ∂ν)) :=
        mul_le_mul_of_nonneg_left hchain (Real.exp_pos _).le
    _ = Real.exp (B * K * (1 + Real.exp (B * K))) * C * ∫ x, ‖gradient h x‖ ^ 2 ∂ν := by
        rw [hexp]; ring

end RieszPoincare.Providers.TagEuclid
