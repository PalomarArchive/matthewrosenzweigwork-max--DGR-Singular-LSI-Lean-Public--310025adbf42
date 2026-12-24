module

public import RieszPoincare.Providers.TorusKernel.KernelRegularity
public import RieszPoincare.Providers.TorusKernel.Marginal
public import Tablet.SmoothCore
public import Tablet.CoordinateGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import RieszPoincare.Defs.torusProj
public import RieszPoincare.Defs.torusRep

@[expose] public section

/-!
# Torus-level tools for `pr:tag#torus`

* the canonical law is the insertion-tilted law with `θ = β/N` and the shifted kernel `g + c`;
* transfer of the convolution bound `K` to lower-integral form (uses `g ∈ L¹`);
* one-particle smooth periodic tests: core membership and coordinate-gradient identity;
* variance / energy comparison under two-sided measure bounds.
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff ENNReal

namespace RieszPoincare.Providers.TorusKernel

theorem normalizedTilt_const_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → ℝ)
    {k : ℝ} (hk : 0 < k) : NormalizedTilt μ (fun x => k * w x) = NormalizedTilt μ w := by
  unfold NormalizedTilt
  rw [integral_const_mul]
  congr 1
  funext x
  rw [mul_div_mul_left _ _ hk.ne']

/-- The canonical law equals the insertion-tilted law with pair coefficient `β/N` and the
shifted kernel `G = g + c` (adding a constant to `g` leaves the law unchanged). -/
theorem canonicalLaw_eq_tilt {d N : ℕ} (g q : UnitAddTorus (Fin d) → ℝ) (β c : ℝ) :
    CanonicalLaw (N := N) g q β =
      NormalizedTilt (Measure.pi fun _ : Fin N => (volume : Measure (UnitAddTorus (Fin d))))
        (iW (fun x y => g (x - y) + c) q (β / N)) := by
  set P : ℝ := ∑ a : Fin N, ∑ b : Fin N, if a < b then (1 : ℝ) else 0
  have hsplit : ∀ X : Configuration d N,
      ipairSum (fun x y => g (x - y) + c) X =
        (∑ a : Fin N, ∑ b : Fin N, if a < b then g (X a - X b) else 0) + c * P := by
    intro X
    unfold ipairSum
    simp only [P, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  have hW : GibbsWeight (N := N) g q β =
      fun X => Real.exp (β / N * c * P) * iW (fun x y => g (x - y) + c) q (β / N) X := by
    funext X
    unfold GibbsWeight PairEnergy ProductDensity
    rw [iW, hsplit, show ∀ A B C : ℝ, Real.exp A * (Real.exp B * C) = Real.exp (A + B) * C
      from fun A B C => by rw [Real.exp_add]; ring]
    congr 2
    rw [div_eq_mul_inv]
    ring
  rw [CanonicalLaw, hW, normalizedTilt_const_mul _ _ (Real.exp_pos _)]
  rfl

/-- `K`-bound transfer: from the Bochner form a.e. to the lower-integral form a.e. -/
theorem torus_K_lintegral {d : ℕ} (G : UnitAddTorus (Fin d) → ℝ) (hGm : Measurable G)
    (hGi : Integrable G (volume : Measure (UnitAddTorus (Fin d)))) (hG0 : ∀ x, 0 ≤ G x)
    (q : UnitAddTorus (Fin d) → ℝ) (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∫⁻ x, ENNReal.ofReal (q x) = 1) (K : ℝ) (hK : ∀ᵐ x, ∫ y, G (x - y) * q y ≤ K) :
    ∀ᵐ y, ∫⁻ x, ENNReal.ofReal (G (y - x)) * ENNReal.ofReal (q x) ≤ ENNReal.ofReal K := by
  haveI := torus_volume_isProbability d
  have hjm : Measurable (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
      ENNReal.ofReal (G (p.1 - p.2)) * ENNReal.ofReal (q p.2)) :=
    (hGm.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal.mul
      (hqm.comp measurable_snd).ennreal_ofReal
  have hfin : ∫⁻ y, ∫⁻ x, ENNReal.ofReal (G (y - x)) * ENNReal.ofReal (q x) ≠ ⊤ := by
    rw [lintegral_lintegral_swap hjm.aemeasurable]
    have h1 : ∀ x : UnitAddTorus (Fin d),
        ∫⁻ y, ENNReal.ofReal (G (y - x)) * ENNReal.ofReal (q x) =
          (∫⁻ y, ENNReal.ofReal (G y)) * ENNReal.ofReal (q x) := by
      intro x
      have hm : Measurable (fun y : UnitAddTorus (Fin d) => ENNReal.ofReal (G (y - x))) :=
        (hGm.comp (measurable_id.sub_const x)).ennreal_ofReal
      rw [lintegral_mul_const _ hm,
        lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (G y)) x]
    simp_rw [h1]
    rw [lintegral_const_mul _ hqm.ennreal_ofReal, hq1, mul_one]
    exact (hGi.lintegral_lt_top).ne
  have hae := ae_lt_top (hjm.lintegral_prod_right') hfin
  filter_upwards [hae, hK] with y hy hKy
  have hnn : ∀ x, 0 ≤ G (y - x) * q x := fun x => mul_nonneg (hG0 _) (hq0 x)
  have hprod : ∀ x, ENNReal.ofReal (G (y - x)) * ENNReal.ofReal (q x) =
      ENNReal.ofReal (G (y - x) * q x) := fun x => (ENNReal.ofReal_mul (hG0 _)).symm
  have hint : Integrable (fun x => G (y - x) * q x) := by
    refine ⟨((hGm.comp (measurable_const.sub measurable_id)).mul hqm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
    simp_rw [← hprod]
    exact hy
  simp_rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
  exact ENNReal.ofReal_le_ofReal hKy

section Tests

open RieszPoincareDraft

theorem torusProj_torusRep (d : ℕ) (x : UnitAddTorus (Fin d)) :
    torusProj d (torusRep d x) = x := by
  funext j
  simp only [torusProj, torusRep]
  exact AddCircle.coe_equivIco

theorem torusRep_measurable (d : ℕ) : Measurable (torusRep d) := by
  have h : Measurable (fun x : UnitAddTorus (Fin d) => fun j =>
      (AddCircle.equivIco (1 : ℝ) 0 (x j) : ℝ)) :=
    measurable_pi_lambda _ fun j =>
      (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable).comp
        (measurable_pi_apply j)
  exact (PiLp.continuous_toLp 2 _).measurable.comp h

/-- The compact box `[0,1]^d` in Euclidean coordinates. -/
def unitBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 '' Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)

theorem unitBox_compact (d : ℕ) : IsCompact (unitBox d) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

theorem torusRep_mem_unitBox (d : ℕ) (x : UnitAddTorus (Fin d)) : torusRep d x ∈ unitBox d := by
  refine ⟨fun j => (AddCircle.equivIco (1 : ℝ) 0 (x j) : ℝ), fun j _ => ?_, rfl⟩
  have h := (AddCircle.equivIco (1 : ℝ) 0 (x j)).2
  simp only [Set.mem_Ico, zero_add] at h
  exact ⟨h.1, h.2.le⟩

/-- Projection of configuration coordinates onto label `i`. -/
noncomputable def labelProj (d N : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin N × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => EuclideanSpace.proj (i, j))

theorem labelProj_apply (d N : ℕ) (i : Fin N) (y : EuclideanSpace ℝ (Fin N × Fin d))
    (j : Fin d) : labelProj d N i y j = y (i, j) := rfl

theorem lift_comp_eq (d N : ℕ) (i : Fin N) (h : UnitAddTorus (Fin d) → ℝ) :
    (fun y : EuclideanSpace ℝ (Fin N × Fin d) =>
      (fun X : Configuration d N => h (X i)) (ConfigurationLift d N y)) =
      (h ∘ torusProj d) ∘ labelProj d N i := rfl

theorem oneParticle_mem_smoothCore (d N : ℕ) (i : Fin N) (h : UnitAddTorus (Fin d) → ℝ)
    (hh : ContDiff ℝ ∞ (h ∘ torusProj d)) :
    (fun X : Configuration d N => h (X i)) ∈ SmoothCore d N := by
  show ContDiff ℝ ∞ _
  rw [lift_comp_eq]
  exact hh.comp (labelProj d N i).contDiff

theorem gradient_apply_eq {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    gradient H z j = fderiv ℝ H z (EuclideanSpace.single j 1) := by
  have h1 := EuclideanSpace.inner_single_right j (1 : ℝ) (gradient H z)
  unfold gradient at h1 ⊢
  rw [InnerProductSpace.toDual_symm_apply] at h1
  simp only [one_mul, RCLike.conj_to_real] at h1
  exact h1.symm

theorem coordinateGradient_oneParticle (d N : ℕ) (i : Fin N) (h : UnitAddTorus (Fin d) → ℝ)
    (hh : ContDiff ℝ ∞ (h ∘ torusProj d)) (X : Configuration d N) :
    ‖CoordinateGradient (fun X : Configuration d N => h (X i)) X‖ ^ 2 =
      ‖gradient (h ∘ torusProj d) (torusRep d (X i))‖ ^ 2 := by
  have hdiff : Differentiable ℝ (h ∘ torusProj d) := hh.differentiable (by simp)
  unfold CoordinateGradient
  simp only []
  rw [lift_comp_eq, fderiv_comp _ (hdiff _) (labelProj d N i).differentiableAt,
    ContinuousLinearMap.fderiv]
  have hy : labelProj d N i (WithLp.toLp 2
      (fun ij : Fin N × Fin d => (AddCircle.equivIco (1 : ℝ) 0 (X ij.1 ij.2) : ℝ))) =
      torusRep d (X i) := rfl
  rw [hy, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsingle : ∀ (i' : Fin N) (j : Fin d),
      labelProj d N i (EuclideanSpace.single (i', j) 1) =
        if i' = i then EuclideanSpace.single j 1 else 0 := by
    intro i' j
    ext j'
    rw [labelProj_apply]
    by_cases hi : i' = i
    · subst hi; simp [EuclideanSpace.single_apply, Prod.ext_iff]
    · simp [hi, EuclideanSpace.single_apply, Prod.ext_iff, Ne.symm hi]
  simp only [ContinuousLinearMap.comp_apply, PiLp.toLp_apply, hsingle, Real.norm_eq_abs, sq_abs,
    gradient_apply_eq]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

end Tests

section Comparison

theorem variance_le_of_smul_le {Ω : Type*} [MeasurableSpace Ω] (ν ρ : Measure Ω)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {h : Ω → ℝ} (hm : Measurable h)
    (C : ℝ) (hb : ∀ x, |h x| ≤ C) {a : ℝ}
    (hle : ENNReal.ofReal (Real.exp (-a)) • ν ≤ ρ) :
    variance h ν ≤ Real.exp a * variance h ρ := by
  set m := ∫ x, h x ∂ρ
  have h1 : variance h ν ≤ ∫ x, (h x - m) ^ 2 ∂ν := by
    rw [← variance_sub_const hm.aestronglyMeasurable m]
    exact variance_le_expectation_sq (hm.sub_const m).aestronglyMeasurable
  have hint : Integrable (fun x => (h x - m) ^ 2) ρ := by
    refine Integrable.of_bound ((hm.sub_const m).pow_const 2).aestronglyMeasurable
      ((C + |m|) ^ 2) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have : |h x - m| ≤ C + |m| := (abs_sub _ _).trans (by linarith [hb x])
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have h2 : Real.exp (-a) * ∫ x, (h x - m) ^ 2 ∂ν ≤ ∫ x, (h x - m) ^ 2 ∂ρ := by
    have := integral_mono_measure hle (Filter.Eventually.of_forall fun x => sq_nonneg _) hint
    rwa [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] at this
  have h3 : ∫ x, (h x - m) ^ 2 ∂ρ = variance h ρ := (variance_eq_integral hm.aemeasurable).symm
  calc variance h ν ≤ ∫ x, (h x - m) ^ 2 ∂ν := h1
    _ = Real.exp a * (Real.exp (-a) * ∫ x, (h x - m) ^ 2 ∂ν) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp a * variance h ρ := by
        rw [← h3]
        exact mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)

theorem integral_le_of_le_smul {Ω : Type*} [MeasurableSpace Ω] (ν ρ : Measure Ω)
    [IsProbabilityMeasure ν] {φ : Ω → ℝ} (hm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (C : ℝ) (hb : ∀ x, φ x ≤ C) {b : ℝ}
    (hle : ρ ≤ ENNReal.ofReal (Real.exp b) • ν) :
    ∫ x, φ x ∂ρ ≤ Real.exp b * ∫ x, φ x ∂ν := by
  have hint : Integrable φ ν :=
    Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hφ0 x)]; exact hb x)
  have := integral_mono_measure hle (Filter.Eventually.of_forall hφ0)
    (hint.smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] at this

end Comparison

end RieszPoincare.Providers.TorusKernel
