module

public import RieszPoincare.Providers.TorusKernel.KernelRegularity
public import RieszPoincare.Defs.torusEmpirical
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

set_option autoImplicit false

/-!
# Measure-theoretic tools on `𝕋^d` and `(𝕋^d)^N`

Support for the provider of `RieszPoincareDraft.torusModulatedLaw_agree_DRAFT`:
* singletons of `𝕋^d` are Haar-null, hence the collision set of `(𝕋^d)^N` is null;
* the product of a density measure is the density measure of the product density;
* integrals against the empirical measure `μ_N` and against `μ_N ⊗ σ`, `σ ⊗ μ_N`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RieszPoincare.Providers.Convex

open RieszPoincareDraft

theorem addCircle_volume_singleton (x : AddCircle (1 : ℝ)) :
    volume ({x} : Set (AddCircle (1 : ℝ))) = 0 := by
  have h := AddCircle.volume_closedBall (T := (1 : ℝ)) (x := x) 0
  rw [Metric.closedBall_zero] at h
  simpa using h

instance addCircle_nullSingletonClass : NullSingletonClass (volume : Measure (AddCircle (1 : ℝ))) :=
  ⟨addCircle_volume_singleton⟩

variable {d : ℕ}

/-- Two distinct labels coincide only on a null set. -/
theorem volume_eq_pair_null (hd : 1 ≤ d) {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (volume : Measure (Configuration d N)) {X | X i = X j} = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i.pos; omega⟩
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
  have hmp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => (volume : Measure (UnitAddTorus (Fin d)))) i
  set S' : Set (UnitAddTorus (Fin d) × (Fin n → UnitAddTorus (Fin d))) := {p | p.1 = p.2 k}
  have hS' : MeasurableSet S' := measurableSet_eq_fun measurable_fst
    ((measurable_pi_apply k).comp measurable_snd)
  have hpre : {X : Configuration d (n + 1) | X i = X (i.succAbove k)} =
      (MeasurableEquiv.piFinSuccAbove (fun _ => UnitAddTorus (Fin d)) i) ⁻¹' S' := by
    ext X
    simp [S', MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth]
  rw [hpre]
  change (Measure.pi fun _ => volume) _ = 0
  rw [hmp.measure_preimage hS'.nullMeasurableSet, Measure.measure_prod_null hS']
  refine Filter.Eventually.of_forall fun x => ?_
  have : Prod.mk x ⁻¹' S' = Function.eval k ⁻¹' ({x} : Set (UnitAddTorus (Fin d))) := by
    ext Y; simp [S', eq_comm]
  simp only [Pi.zero_apply, this]
  exact Measure.pi_eval_preimage_null _ (measure_singleton x)

/-- The collision set `{X | ∃ i ≠ j, X i = X j}` of `(𝕋^d)^N` is Haar-null (`d ≥ 1`). -/
theorem volume_collision_null (hd : 1 ≤ d) (N : ℕ) :
    (volume : Measure (Configuration d N)) {X | ∃ i j : Fin N, i ≠ j ∧ X i = X j} = 0 := by
  have : {X : Configuration d N | ∃ i j : Fin N, i ≠ j ∧ X i = X j} ⊆
      ⋃ i : Fin N, ⋃ j : Fin N, {X | i ≠ j ∧ X i = X j} := by
    intro X ⟨i, j, h⟩; simp only [mem_iUnion]; exact ⟨i, j, h⟩
  refine measure_mono_null this (measure_iUnion_null fun i => measure_iUnion_null fun j => ?_)
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using volume_eq_pair_null hd hij

/-- Product of density measures: `⊗_i (ρ dx) = (∏_i ρ(x_i)) d^N x`. -/
theorem pi_withDensity_ofReal {N : ℕ} {μ : UnitAddTorus (Fin d) → ℝ} (hμc : Continuous μ)
    (hμ0 : ∀ x, 0 ≤ μ x) :
    Measure.pi (fun _ : Fin N =>
        (volume : Measure (UnitAddTorus (Fin d))).withDensity fun x => ENNReal.ofReal (μ x)) =
      (volume : Measure (Configuration d N)).withDensity
        (fun X => ENNReal.ofReal (∏ i, μ (X i))) := by
  have := RieszPoincare.Providers.TorusKernel.torus_volume_isProbability d
  have hint : ∀ s : Set (UnitAddTorus (Fin d)), Integrable μ (volume.restrict s) := fun s =>
    (hμc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict
  have : IsFiniteMeasure ((volume : Measure (UnitAddTorus (Fin d))).withDensity
      fun x => ENNReal.ofReal (μ x)) :=
    isFiniteMeasure_withDensity_ofReal
      (hμc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change ∫⁻ X in univ.pi s, ENNReal.ofReal (∏ i, μ (X i)) ∂(Measure.pi fun _ => volume) = _
  rw [Measure.restrict_pi_pi, ← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun _ => μ) fun i => hint (s i))
    (Filter.Eventually.of_forall fun X => Finset.prod_nonneg fun i _ => hμ0 _),
    integral_fintype_prod_eq_prod (f := fun _ => μ),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun x => hμ0 x)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hint (s i))
    (Filter.Eventually.of_forall hμ0)]

/-! ### Integrals against the empirical measure -/

theorem integral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ρ : ι → Measure α) (F : α → ℝ) (hF : ∀ i, Integrable F (ρ i)) :
    Integrable F (∑ i ∈ s, ρ i) ∧ ∫ x, F x ∂(∑ i ∈ s, ρ i) = ∑ i ∈ s, ∫ x, F x ∂(ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨(hF a).add_measure ih.1, by rw [integral_add_measure (hF a) ih.1, ih.2]⟩

instance sFinite_torusEmpirical {N : ℕ} (X : Configuration d N) :
    SFinite (torusEmpirical X) := by
  unfold torusEmpirical; infer_instance

theorem integrable_torusEmpirical {N : ℕ} (X : Configuration d N)
    (F : UnitAddTorus (Fin d) → ℝ) : Integrable F (torusEmpirical X) := by
  unfold torusEmpirical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  refine Integrable.smul_measure ?_ (by simp; omega)
  exact (integral_finset_sum_measure' _ _ F fun i => integrable_dirac enorm_lt_top).1

theorem integral_torusEmpirical {N : ℕ} (X : Configuration d N)
    (F : UnitAddTorus (Fin d) → ℝ) :
    ∫ x, F x ∂(torusEmpirical X) = (N : ℝ)⁻¹ * ∑ i, F (X i) := by
  unfold torusEmpirical
  rw [integral_smul_measure, (integral_finset_sum_measure' _ _ F
    fun i => integrable_dirac enorm_lt_top).2]
  simp [integral_dirac]

theorem sFinite_finset_sum {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ρ : ι → Measure α) [∀ i, SFinite (ρ i)] : SFinite (∑ i ∈ s, ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | insert a s ha ih => rw [Finset.sum_insert ha]; infer_instance

theorem prod_finset_sum_left {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (ρ : ι → Measure α) [∀ i, SFinite (ρ i)] (σ : Measure β) [SFinite σ] :
    (∑ i ∈ s, ρ i).prod σ = ∑ i ∈ s, (ρ i).prod σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have := sFinite_finset_sum s ρ
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_prod, ih]

theorem prod_finset_sum_right {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (σ : Measure α) [SFinite σ] (ρ : ι → Measure β) [∀ i, SFinite (ρ i)] :
    σ.prod (∑ i ∈ s, ρ i) = ∑ i ∈ s, σ.prod (ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have := sFinite_finset_sum s ρ
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.prod_add, ih]

/-- `∫ F d(μ_N ⊗ σ) = N⁻¹ Σ_i ∫ F(x_i, y) dσ(y)`. -/
theorem integral_torusEmpirical_prod {N : ℕ} (X : Configuration d N)
    (σ : Measure (UnitAddTorus (Fin d))) [SFinite σ]
    (F : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) → ℝ) (hFm : Measurable F)
    (hF : ∀ i, Integrable (fun y => F (X i, y)) σ) :
    ∫ p, F p ∂((torusEmpirical X).prod σ) = (N : ℝ)⁻¹ * ∑ i, ∫ y, F (X i, y) ∂σ := by
  unfold torusEmpirical
  rw [Measure.prod_smul_left, integral_smul_measure, prod_finset_sum_left]
  simp_rw [Measure.dirac_prod]
  rw [(integral_finset_sum_measure' _ _ F fun i => (integrable_map_measure
    hFm.aestronglyMeasurable measurable_prodMk_left.aemeasurable).2 (hF i)).2]
  simp_rw [integral_map measurable_prodMk_left.aemeasurable hFm.aestronglyMeasurable]
  simp

/-- `∫ F d(σ ⊗ μ_N) = N⁻¹ Σ_i ∫ F(x, x_i) dσ(x)`. -/
theorem integral_prod_torusEmpirical {N : ℕ} (X : Configuration d N)
    (σ : Measure (UnitAddTorus (Fin d))) [SFinite σ]
    (F : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) → ℝ) (hFm : Measurable F)
    (hF : ∀ i, Integrable (fun x => F (x, X i)) σ) :
    ∫ p, F p ∂(σ.prod (torusEmpirical X)) = (N : ℝ)⁻¹ * ∑ i, ∫ x, F (x, X i) ∂σ := by
  unfold torusEmpirical
  rw [Measure.prod_smul_right, integral_smul_measure, prod_finset_sum_right]
  simp_rw [Measure.prod_dirac]
  rw [(integral_finset_sum_measure' _ _ F fun i => (integrable_map_measure
    hFm.aestronglyMeasurable measurable_prodMk_right.aemeasurable).2 (hF i)).2]
  simp_rw [integral_map measurable_prodMk_right.aemeasurable hFm.aestronglyMeasurable]
  simp

end RieszPoincare.Providers.Convex
