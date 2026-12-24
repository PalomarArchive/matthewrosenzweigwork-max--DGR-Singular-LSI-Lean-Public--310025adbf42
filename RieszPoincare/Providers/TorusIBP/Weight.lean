module

public import RieszPoincare.Providers.TorusIBP.Flat
public import RieszPoincare.Providers.TorusIBP.Periodic
public import RieszPoincare.Providers.TorusKernel.TorusTools
public import Tablet.CanonicalLaw
public import Tablet.CollisionSet

@[expose] public section

/-!
# The flat Gibbs weight on the torus configuration space

`flatWeight g q β X = ∏_{i<j} pairFactorT g (β/N) (X i - X j) · ∏_i q (X i)` agrees with the
frozen `GibbsWeight g q β` off the collision set (which is Haar-null for `d ≥ 1`), vanishes on
collisions when `β/N ≠ 0`, and for the periodic Riesz kernel its lift is `C^n` whenever
`q ∘ lift` is.  Off collisions `GibbsWeight = exp(-U)` with
`U = -Σ log q(x_i) + β PairEnergy`, so `D W̃ = -W̃ D Ũ` and `D σ̃ = -(σ̃/2) D Ũ` there.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace RieszPoincare.Providers.TorusIBP

variable {d N : ℕ}

/-- Flat Gibbs weight (pair factors vanish at collisions). -/
noncomputable def flatWeight (g q : UnitAddTorus (Fin d) → ℝ) (β : ℝ)
    (X : Configuration d N) : ℝ :=
  (∏ i : Fin N, ∏ j : Fin N, if i < j then pairFactorT g (β / N) (X i - X j) else 1) *
    ProductDensity q X

/-- The torus potential `U = -Σ log q(x_i) + β PairEnergy` (junk `g 0` at collisions). -/
noncomputable def torusPotential (g q : UnitAddTorus (Fin d) → ℝ) (β : ℝ)
    (X : Configuration d N) : ℝ :=
  -∑ i, Real.log (q (X i)) + β * PairEnergy g X

lemma flatWeight_nonneg (g q : UnitAddTorus (Fin d) → ℝ) (hq0 : ∀ x, 0 ≤ q x) (β : ℝ)
    (X : Configuration d N) : 0 ≤ flatWeight g q β X := by
  unfold flatWeight ProductDensity
  refine mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_)
    (Finset.prod_nonneg fun i _ => hq0 _)
  split_ifs
  · exact pairFactorT_nonneg _ _ _
  · exact zero_le_one

lemma flatWeight_eq_gibbsWeight (g q : UnitAddTorus (Fin d) → ℝ) (β : ℝ)
    {X : Configuration d N} (hX : X ∉ CollisionSet d N) :
    flatWeight g q β X = GibbsWeight g q β X := by
  unfold flatWeight GibbsWeight PairEnergy
  congr 1
  have hs : -β * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      if i < j then g (X i - X j) else 0) = ∑ i : Fin N, ∑ j : Fin N,
      -β * ((N : ℝ)⁻¹ * if i < j then g (X i - X j) else 0) := by
    simp only [Finset.mul_sum]
  rw [hs, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · have hne : X i - X j ≠ 0 := fun h => hX ⟨i, j, hij, sub_eq_zero.mp h⟩
    simp only [hij, if_true, pairFactorT_of_ne _ _ hne]
    congr 1; ring
  · simp [hij]

lemma gibbsWeight_eq_exp (g q : UnitAddTorus (Fin d) → ℝ) (hq0 : ∀ x, 0 < q x) (β : ℝ)
    (X : Configuration d N) :
    GibbsWeight g q β X = Real.exp (-torusPotential g q β X) := by
  unfold GibbsWeight torusPotential ProductDensity
  rw [neg_add, neg_neg, Real.exp_add, Real.exp_sum, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => (Real.exp_log (hq0 _)).symm
  · ring_nf

lemma flatWeight_half_sq (g q : UnitAddTorus (Fin d) → ℝ) (hq0 : ∀ x, 0 ≤ q x) (β : ℝ)
    (X : Configuration d N) :
    flatWeight g (fun x => √(q x)) (β / 2) X ^ 2 = flatWeight g q β X := by
  unfold flatWeight ProductDensity
  rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · rw [show β / 2 / (N : ℝ) = β / N / 2 by ring, pairFactorT_half_sq]
    · simp
  · exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hq0 _)

lemma configLift_apply_eq (y : LiftSpace d N) (i : Fin N) :
    ConfigurationLift d N y i =
      TorusLift d (RieszPoincare.Providers.TorusKernel.labelProj d N i y) := rfl

/-- The lifted flat weight is `C^n` for the periodic Riesz kernel. -/
theorem contDiff_flatWeight_lift (hd : 2 ≤ d) {s a β : ℝ} (hs : 0 < s) (hsd : s < (d : ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) {q : UnitAddTorus (Fin d) → ℝ} {n : ℕ}
    (hq : ContDiff ℝ n (fun z => q (TorusLift d z))) :
    ContDiff ℝ n (fun y : LiftSpace d N =>
      flatWeight (RieszKernel d s a 0) q β (ConfigurationLift d N y)) := by
  have hθ : 0 ≤ β / N := div_nonneg hβ (Nat.cast_nonneg N)
  unfold flatWeight ProductDensity
  refine ContDiff.mul (contDiff_prod fun i _ => contDiff_prod fun j _ => ?_)
    (contDiff_prod fun i _ => ?_)
  · by_cases hij : i < j
    · simp only [hij, if_true, configLift_apply_eq, ← torusLift_sub]
      exact (contDiff_pairFactorT_lift hd hs hsd ha hθ n).comp
        ((RieszPoincare.Providers.TorusKernel.labelProj d N i).contDiff.sub
          (RieszPoincare.Providers.TorusKernel.labelProj d N j).contDiff)
    · simp only [hij, if_false]
      exact contDiff_const
  · simp only [configLift_apply_eq]
    exact hq.comp (RieszPoincare.Providers.TorusKernel.labelProj d N i).contDiff

lemma isClosed_collisionSet : IsClosed (CollisionSet d N) := by
  have : CollisionSet d N = ⋃ i : Fin N, ⋃ j : Fin N, {X | i < j ∧ X i = X j} := by
    ext X; simp [CollisionSet]
  rw [this]
  refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
  by_cases h : i < j
  · simp only [h, true_and]
    exact isClosed_eq (continuous_apply i) (continuous_apply j)
  · simp [h]

instance nullSingleton_circle :
    NullSingletonClass (volume : Measure (AddCircle (1 : ℝ))) :=
  ⟨fun x => by simpa using (AddCircle.volume_closedBall (T := 1) (x := x) 0)⟩

lemma nullSingleton_torus (hd : 1 ≤ d) :
    NullSingletonClass (volume : Measure (UnitAddTorus (Fin d))) := by
  rw [volume_pi]
  exact Measure.pi_nullSingletonClass (⟨0, hd⟩ : Fin d)

lemma volume_diag_eq_zero (hd : 1 ≤ d) {n : ℕ} (i j : Fin (n + 1)) (hij : i ≠ j) :
    (volume : Measure (Configuration d (n + 1))) {X | X i = X j} = 0 := by
  have := nullSingleton_torus hd
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  set ν := (volume : Measure (UnitAddTorus (Fin d)))
  have e := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) i
  have hS : MeasurableSet {X : Configuration d (n + 1) | X i = X (i.succAbove j')} :=
    measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  rw [volume_pi, ← e.symm.measure_preimage hS.nullMeasurableSet]
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => UnitAddTorus (Fin d)) i).symm
      ⁻¹' {X | X i = X (i.succAbove j')} = {p | p.1 = p.2 j'} := by
    ext p
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  rw [hpre, Measure.prod_apply]
  swap
  · exact measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
  have h0 : ∀ x : UnitAddTorus (Fin d),
      (Measure.pi fun _ : Fin n => ν) {a | x = a j'} = 0 := fun x => by
    have : {a : Fin n → UnitAddTorus (Fin d) | x = a j'} = {a | a j' = x} := by
      ext a; exact eq_comm
    rw [this]; exact Measure.pi_hyperplane (fun _ : Fin n => ν) j' x
  simp [h0]

/-- The collision set is Haar-null (`d ≥ 1`). -/
theorem volume_collisionSet (hd : 1 ≤ d) :
    (volume : Measure (Configuration d N)) (CollisionSet d N) = 0 := by
  rcases N with _ | n
  · have : CollisionSet d 0 = ∅ := by
      ext X; simp only [CollisionSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨i, _⟩; exact i.elim0
    rw [this, measure_empty]
  have : CollisionSet d (n + 1) ⊆ ⋃ i : Fin (n + 1), ⋃ j : Fin (n + 1),
      if i = j then ∅ else {X | X i = X j} := by
    rintro X ⟨i, j, hij, h⟩
    simp only [mem_iUnion]
    exact ⟨i, j, by simp [hij.ne, h]⟩
  refine measure_mono_null this (measure_iUnion_null fun i => measure_iUnion_null fun j => ?_)
  split_ifs with h
  · exact measure_empty
  · exact volume_diag_eq_zero hd i j h

lemma ae_not_collision (hd : 1 ≤ d) :
    ∀ᵐ X ∂(volume : Measure (Configuration d N)), X ∉ CollisionSet d N :=
  measure_eq_zero_iff_ae_notMem.mp (volume_collisionSet hd)

end RieszPoincare.Providers.TorusIBP
