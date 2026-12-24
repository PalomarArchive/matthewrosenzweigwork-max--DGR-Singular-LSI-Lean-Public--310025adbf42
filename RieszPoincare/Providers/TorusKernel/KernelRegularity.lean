module

public import Tablet.RieszL1Foundation
public import Tablet.CanonicalLaw

@[expose] public section

/-!
# Torus kernel well-definedness (graph node `sec:model#kernel-regularity-torus`)

For the frozen periodic Riesz kernel `RieszKernel d s a 0` (heat-kernel representation) on the
range `2 ≤ d`, `d - 2 < s < d`, `0 < a` we prove:

* (i)  `g` is measurable and integrable on `𝕋^d`;
* (ii) `g` is bounded below: `∃ c, ∀ x, 0 ≤ g x + c` (also `g` is even);
* (iii) for a probability density `q` and `β ≥ 0` the Gibbs weight is integrable, its integral is
  positive, and the canonical law is a probability measure.

Proof route: the facts are taken from the predecessor theorem `RieszL1Foundation` (copied
byte-for-byte into `Tablet/`, proved from the heat-kernel definition), NOT from the cited
external expansion `ext:crs#periodic-riesz-local-expansion`.
-/

open MeasureTheory

namespace RieszPoincare.Providers.TorusKernel

/-- Haar (volume) measure on the unit circle is a probability measure. -/
theorem unitAddCircle_volume_isProbability :
    IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp only [ENNReal.ofReal_one, one_smul]
  infer_instance

/-- Volume on the torus `𝕋^d` is a probability measure. -/
theorem torus_volume_isProbability (d : ℕ) :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
  haveI := unitAddCircle_volume_isProbability
  infer_instance

private theorem s_nonneg {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : (d : ℝ) - 2 < s) : 0 ≤ s := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- Kernel facts (measurable, integrable, even, bounded below) on `d - 2 < s < d`. -/
theorem rieszKernel_facts (d : ℕ) (hd : 2 ≤ d) (s a : ℝ) (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) :
    Measurable (RieszKernel d s a 0) ∧
    Integrable (RieszKernel d s a 0) (volume : Measure (UnitAddTorus (Fin d))) ∧
    (∀ x, RieszKernel d s a 0 (-x) = RieszKernel d s a 0 x) ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, 0 ≤ RieszKernel d s a 0 x + c := by
  obtain ⟨c, hc, h⟩ := RieszL1Foundation d hd s a (s_nonneg hd hs) hsd ha
  obtain ⟨hm, hi, -, he, hl, -⟩ := h 0 le_rfl
  exact ⟨hm, hi, he, c, hc, fun x => by linarith [hl x]⟩

/-- (i) The periodic Riesz kernel is integrable (`L¹`) on `𝕋^d`. -/
theorem rieszKernel_integrable (d : ℕ) (hd : 2 ≤ d) (s a : ℝ) (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) :
    Integrable (RieszKernel d s a 0) (volume : Measure (UnitAddTorus (Fin d))) :=
  (rieszKernel_facts d hd s a hs hsd ha).2.1

/-- (ii) The periodic Riesz kernel is bounded below: `g + c ≥ 0` for some constant `c`. -/
theorem rieszKernel_bddBelow (d : ℕ) (hd : 2 ≤ d) (s a : ℝ) (hs : (d : ℝ) - 2 < s)
    (hsd : s < (d : ℝ)) (ha : 0 < a) :
    ∃ c : ℝ, ∀ x, 0 ≤ RieszKernel d s a 0 x + c := by
  obtain ⟨-, -, -, c, -, h⟩ := rieszKernel_facts d hd s a hs hsd ha
  exact ⟨c, h⟩

theorem pairEnergy_measurable {d N : ℕ} (g : UnitAddTorus (Fin d) → ℝ) (hg : Measurable g) :
    Measurable (PairEnergy (N := N) g) := by
  unfold PairEnergy
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => ?_)
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  split_ifs
  · exact hg.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  · exact measurable_const

theorem gibbsWeight_measurable {d N : ℕ} (g q : UnitAddTorus (Fin d) → ℝ)
    (hg : Measurable g) (hq : Measurable q) (β : ℝ) :
    Measurable (GibbsWeight (N := N) g q β) := by
  unfold GibbsWeight ProductDensity
  exact (measurable_const.mul (pairEnergy_measurable g hg)).exp.mul
    (Finset.measurable_fun_prod _ fun i _ => hq.comp (measurable_pi_apply i))

theorem pairEnergy_lower {d N : ℕ} (g : UnitAddTorus (Fin d) → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hg : ∀ x, -c ≤ g x) (X : Configuration d N) :
    -c * N ≤ PairEnergy g X := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [PairEnergy]
  have hsum : -c * (N : ℝ) ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, if i < j then g (X i - X j) else 0 := by
    calc
      _ = ∑ i : Fin N, ∑ j : Fin N, -c := by simp; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        split_ifs
        · exact hg _
        · linarith
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have h := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNr.le)
  unfold PairEnergy
  calc
    -c * N = (N : ℝ)⁻¹ * (-c * (N : ℝ) ^ 2) := by field_simp
    _ ≤ _ := h

theorem productDensity_integrable {d N : ℕ} (q : UnitAddTorus (Fin d) → ℝ)
    (hq : Integrable q (volume : Measure (UnitAddTorus (Fin d)))) :
    Integrable (ProductDensity (N := N) q) (volume : Measure (Configuration d N)) := by
  unfold ProductDensity
  exact Integrable.fintype_prod (f := fun _ : Fin N => q) (fun _ => hq)

theorem productDensity_integral {d N : ℕ} (q : UnitAddTorus (Fin d) → ℝ) :
    ∫ X, ProductDensity (N := N) q X ∂(volume : Measure (Configuration d N)) =
      (∫ x, q x) ^ N := by
  unfold ProductDensity
  rw [show (volume : Measure (Configuration d N)) =
    Measure.pi (fun _ : Fin N => (volume : Measure (UnitAddTorus (Fin d)))) from rfl]
  rw [integral_fintype_prod_eq_prod (f := fun _ : Fin N => q)]
  simp

/-- Generic normalizer facts for a measurable kernel bounded below and a probability density. -/
theorem gibbsWeight_normalizer {d N : ℕ} (g q : UnitAddTorus (Fin d) → ℝ) (hg : Measurable g)
    (c : ℝ) (hc : 0 ≤ c) (hgl : ∀ x, -c ≤ g x)
    (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x = 1) (β : ℝ) (hβ : 0 ≤ β) :
    Integrable (GibbsWeight (N := N) g q β) (volume : Measure (Configuration d N)) ∧
    0 < ∫ X, GibbsWeight (N := N) g q β X ∂(volume : Measure (Configuration d N)) ∧
    IsProbabilityMeasure (CanonicalLaw (N := N) g q β) := by
  have hqi : Integrable q (volume : Measure (UnitAddTorus (Fin d))) := by
    by_contra h
    rw [integral_undef h] at hq1
    exact zero_ne_one hq1
  have hPi := productDensity_integrable (N := N) q hqi
  have hP0 : ∀ X : Configuration d N, 0 ≤ ProductDensity q X := fun X =>
    Finset.prod_nonneg fun i _ => hq0 _
  have hmeas := gibbsWeight_measurable (N := N) g q hg hq β
  have hW0 : ∀ X : Configuration d N, 0 ≤ GibbsWeight g q β X := fun X =>
    mul_nonneg (Real.exp_nonneg _) (hP0 X)
  have hint : Integrable (GibbsWeight (N := N) g q β) (volume : Measure (Configuration d N)) := by
    refine Integrable.mono' (hPi.const_mul (Real.exp (β * c * N))) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (hW0 X)]
    have hA := pairEnergy_lower g c hc hgl X
    have hex : Real.exp (-β * PairEnergy g X) ≤ Real.exp (β * c * N) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hA hβ]
    exact mul_le_mul_of_nonneg_right hex (hP0 X)
  have hpos : 0 < ∫ X, GibbsWeight (N := N) g q β X ∂(volume : Measure (Configuration d N)) := by
    rw [integral_pos_iff_support_of_nonneg hW0 hint]
    have hsupp : Function.support (GibbsWeight (N := N) g q β) =
        Function.support (ProductDensity (N := N) q) := by
      ext X
      simp [GibbsWeight, Function.mem_support, (Real.exp_pos _).ne']
    rw [hsupp, ← integral_pos_iff_support_of_nonneg hP0 hPi, productDensity_integral, hq1]
    simp
  refine ⟨hint, hpos, ⟨?_⟩⟩
  unfold CanonicalLaw NormalizedTilt
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (Filter.Eventually.of_forall fun X => div_nonneg (hW0 X) hpos.le),
    integral_div, div_self hpos.ne', ENNReal.ofReal_one]

/-- (iii) For the periodic Riesz kernel, `q` a probability density and `β ≥ 0`, the Gibbs weight
is integrable with positive (finite) integral and the canonical law is a probability measure. -/
theorem rieszKernel_canonicalLaw_wellDefined (d : ℕ) (hd : 2 ≤ d) (s a : ℝ)
    (hs : (d : ℝ) - 2 < s) (hsd : s < (d : ℝ)) (ha : 0 < a) (N : ℕ)
    (q : UnitAddTorus (Fin d) → ℝ) (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∫ x, q x = 1) (β : ℝ) (hβ : 0 ≤ β) :
    Integrable (GibbsWeight (N := N) (RieszKernel d s a 0) q β)
      (volume : Measure (Configuration d N)) ∧
    0 < ∫ X, GibbsWeight (N := N) (RieszKernel d s a 0) q β X
      ∂(volume : Measure (Configuration d N)) ∧
    IsProbabilityMeasure (CanonicalLaw (N := N) (RieszKernel d s a 0) q β) := by
  obtain ⟨hm, -, -, c, hc, hl⟩ := rieszKernel_facts d hd s a hs hsd ha
  exact gibbsWeight_normalizer _ q hm c hc (fun x => by linarith [hl x]) hq hq0 hq1 β hβ

end RieszPoincare.Providers.TorusKernel
